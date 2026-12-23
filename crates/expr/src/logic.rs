//! Typed formulas. Bound variable #0 refers to the nearest binder.
//! Free variable names cannot start with #. Only open outer binders.
use crate::{Expr, ExpressionPool, Relation};
use num_traits::Signed;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub enum Sort {
    Nat,
    Int,
    Rat,
    Real,
    Complex,
    Vector(usize),
    Matrix(usize, usize),
    Function,
}
impl Sort {
    fn rank(self) -> Option<u8> {
        Some(match self {
            Self::Nat => 0,
            Self::Int => 1,
            Self::Rat => 2,
            Self::Real => 3,
            _ => return None,
        })
    }
    pub fn accepts(self, actual: Self) -> bool {
        matches!((self.rank(),actual.rank()),(Some(a),Some(b)) if b<=a)
    }
    fn join(self, b: Self) -> Option<Self> {
        Some(if self.rank()? >= b.rank()? { self } else { b })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub enum Formula {
    True,
    False,
    Atom(#[serde(with = "crate::pool::wire")] Relation),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Implies(Box<Self>, Box<Self>),
    Forall(Sort, Box<Self>),
    Exists(Sort, Box<Self>),
}
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct Statement {
    pub variables: Vec<(String, Sort)>,
    pub assumptions: Vec<Formula>,
    pub goal: Formula,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Context(Option<Arc<Frame>>);
#[derive(Debug, Eq, PartialEq)]
struct Frame {
    len: usize,
    fingerprint: u64,
    parent: Context,
    entry: Entry,
}
#[derive(Debug, Eq, PartialEq, Hash)]
enum Entry {
    Name(String, Sort),
    Fact(Formula),
}

// Hashing a goal must not traverse every ancestor. Equality still compares
// the entire ordered scope, even when two fingerprints match.
impl Hash for Frame {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.fingerprint.hash(state);
    }
}

impl Context {
    fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |f| f.len)
    }

    fn extend(&self, entry: Entry) -> Self {
        let mut hasher = DefaultHasher::new();
        self.hash(&mut hasher);
        entry.hash(&mut hasher);
        Self(Some(Arc::new(Frame {
            len: self.len() + 1,
            fingerprint: hasher.finish(),
            parent: self.clone(),
            entry,
        })))
    }
    fn entries(&self) -> impl Iterator<Item = &Entry> {
        std::iter::successors(self.0.as_deref(), |f| f.parent.0.as_deref()).map(|f| &f.entry)
    }
    pub fn lookup(&self, x: &str) -> Option<Sort> {
        self.entries().find_map(|e| match e {
            Entry::Name(y, s) if x == y => Some(*s),
            _ => None,
        })
    }
    pub fn declare(&self, x: &str, s: Sort) -> Option<Self> {
        s.rank()?;
        if self.len() >= 512 || x.is_empty() || x.starts_with('#') || self.lookup(x).is_some() {
            return None;
        }
        Some(self.extend(Entry::Name(x.into(), s)))
    }
    pub fn assume(&self, f: Formula) -> Option<Self> {
        if self.len() >= 512 {
            return None;
        }
        self.check(&f)?;
        Some(self.extend(Entry::Fact(f)))
    }
    /// Check bounded depth before cloning a formula from untrusted input.
    pub fn assume_ref(&self, f: &Formula) -> Option<Self> {
        if self.len() >= 512 {
            return None;
        }
        self.check(f)?;
        Some(self.extend(Entry::Fact(f.clone())))
    }
    /// Check a borrowed atom before allocating its copy in the context.
    pub fn assume_atom(&self, r: &Relation) -> Option<Self> {
        if self.len() >= 512 {
            return None;
        }
        self.infer(&r.lhs)?;
        self.infer(&r.rhs)?;
        Some(self.extend(Entry::Fact(Formula::Atom(r.clone()))))
    }
    pub fn facts(&self) -> Vec<&Formula> {
        let mut a: Vec<_> = self
            .entries()
            .filter_map(|e| {
                if let Entry::Fact(f) = e {
                    Some(f)
                } else {
                    None
                }
            })
            .collect();
        a.reverse();
        a
    }
    pub fn variables(&self) -> Vec<(String, Sort)> {
        let mut v: Vec<_> = self
            .entries()
            .filter_map(|e| {
                if let Entry::Name(x, s) = e {
                    Some((x.clone(), *s))
                } else {
                    None
                }
            })
            .collect();
        v.reverse();
        v
    }
    pub fn infer(&self, e: &Expr) -> Option<Sort> {
        self.term(e, &[], 0)
    }
    fn term(&self, e: &Expr, bound: &[Sort], depth: usize) -> Option<Sort> {
        use Expr::*;
        use Sort::*;
        if depth > 128 {
            return None;
        }
        let t = |x| self.term(x, bound, depth + 1);
        match e {
            Num(q) => Some(if !q.is_integer() {
                Rat
            } else if q.is_negative() {
                Int
            } else {
                Nat
            }),
            Var(x) => {
                if let Some(i) = x.strip_prefix('#') {
                    let j = i.parse::<usize>().ok()?;
                    if j.to_string() != i {
                        return None;
                    }
                    bound.iter().rev().nth(j).copied()
                } else {
                    self.lookup(x)
                }
            }
            Neg(a) => Int.join(t(a)?),
            Add(a, b) | Mul(a, b) => t(a)?.join(t(b)?),
            Sub(a, b) => Int.join(t(a)?.join(t(b)?)?),
            Div(a, b) => Rat.join(t(a)?.join(t(b)?)?),
            Pow(a, b) => {
                let s = t(a)?;
                t(b)?;
                let Ok(q) = b.eval_rational(&BTreeMap::new()) else {
                    return Some(Real);
                };
                if !q.is_integer() {
                    Some(Real)
                } else if q.is_negative() {
                    Rat.join(s)
                } else {
                    Some(s)
                }
            }
            Call(f, args) => match (f.as_str(), args.as_slice()) {
                ("sqrt", [a]) => {
                    t(a)?;
                    Some(Real)
                }
                ("abs", [a]) => t(a),
                _ => None,
            },
        }
    }
    pub fn check(&self, f: &Formula) -> Option<()> {
        fn visit(c: &Context, f: &Formula, b: &mut Vec<Sort>, d: usize) -> Option<()> {
            use Formula::*;
            if d > 96 {
                return None;
            }
            match f {
                True | False => (),
                Atom(r) => {
                    c.term(&r.lhs, b, 0)?;
                    c.term(&r.rhs, b, 0)?;
                }
                Not(a) => visit(c, a, b, d + 1)?,
                And(a, z) | Or(a, z) | Implies(a, z) => {
                    visit(c, a, b, d + 1)?;
                    visit(c, z, b, d + 1)?;
                }
                Forall(s, a) | Exists(s, a) => {
                    s.rank()?;
                    b.push(*s);
                    visit(c, a, b, d + 1)?;
                    b.pop();
                }
            }
            Some(())
        }
        visit(self, f, &mut Vec::new(), 0)
    }
}
impl Statement {
    pub fn context(&self) -> Option<Context> {
        if self.variables.len() + self.assumptions.len() > 512 {
            return None;
        }
        let mut c = Context::default();
        for (x, s) in &self.variables {
            c = c.declare(x, *s)?
        }
        for f in &self.assumptions {
            c = c.assume_ref(f)?
        }
        c.check(&self.goal)?;
        Some(c)
    }
}
impl Formula {
    /// Collect free symbols. The context checker validates bound indices.
    pub fn free_vars(&self) -> BTreeSet<String> {
        use Formula::*;
        let mut out = BTreeSet::new();
        let mut todo = vec![self];
        while let Some(f) = todo.pop() {
            match f {
                True | False => (),
                Atom(r) => {
                    for e in [&r.lhs, &r.rhs] {
                        out.extend(e.free_vars().into_iter().filter(|x| !x.starts_with('#')))
                    }
                }
                Not(a) | Forall(_, a) | Exists(_, a) => todo.push(a),
                And(a, b) | Or(a, b) | Implies(a, b) => todo.extend([a.as_ref(), b.as_ref()]),
            }
        }
        out
    }
    /// Replace a free term under binders. A missing source opens the next binder.
    fn replace_scoped(&self, source: Option<&Expr>, value: &Expr) -> Option<Self> {
        let mut size = crate::Forms::default();
        size.include(value);
        fn visit(
            f: &Formula,
            src: Option<&Expr>,
            v: &Expr,
            d: usize,
            size: usize,
            fuel: &mut usize,
        ) -> Option<Formula> {
            use Formula::*;
            *fuel = fuel.checked_sub(1)?;
            let child = |x, b: &mut usize| visit(x, src, v, d, size, b).map(Box::new);
            Some(match f {
                True | False => f.clone(),
                Atom(r) => {
                    let index = Expr::var(format!("#{d}"));
                    let needle = src.unwrap_or(&index);
                    let mut terms = crate::Forms::default();
                    terms.include(&r.lhs);
                    terms.include(&r.rhs);
                    *fuel = fuel.checked_sub(terms.nodes.checked_mul(size)?)?;
                    Atom(Relation {
                        lhs: r.lhs.replace_subtree(needle, v),
                        rhs: r.rhs.replace_subtree(needle, v),
                        op: r.op,
                    })
                }
                Not(a) => Not(child(a, fuel)?),
                And(a, b) => And(child(a, fuel)?, child(b, fuel)?),
                Or(a, b) => Or(child(a, fuel)?, child(b, fuel)?),
                Implies(a, b) => Implies(child(a, fuel)?, child(b, fuel)?),
                Forall(s, a) => Forall(*s, Box::new(visit(a, src, v, d + 1, size, fuel)?)),
                Exists(s, a) => Exists(*s, Box::new(visit(a, src, v, d + 1, size, fuel)?)),
            })
        }
        visit(self, source, value, 0, size.nodes, &mut 65536)
    }
    pub fn rewrite(&self, c: &Context, from: &Expr, to: &Expr) -> Option<Self> {
        c.check(self)?;
        c.infer(from)?;
        c.infer(to)?;
        let out = self.replace_scoped(Some(from), to)?;
        c.check(&out)?;
        Some(out)
    }
    /// Instantiate a closed outer binder. Inner binders keep their indices.
    pub fn open(&self, c: &Context, w: &Expr) -> Option<Self> {
        let (Self::Forall(s, body) | Self::Exists(s, body)) = self else {
            return None;
        };
        c.check(self)?;
        if !s.accepts(c.infer(w)?) || !supported_witness(w) {
            return None;
        }
        let out = body.replace_scoped(None, w)?;
        c.check(&out)?;
        Some(out)
    }
}
/// Pool-local handle. Serialize syntax, never arena offsets.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct TermId {
    index: usize,
    pub sort: Sort,
}
impl ExpressionPool {
    pub fn typed(&mut self, c: &Context, e: &Expr) -> Option<TermId> {
        Some(TermId {
            sort: c.infer(e)?,
            index: self.intern(e),
        })
    }
}

/// Symbolic powers can occur in statements. They have no general domain rule.
pub fn supported_witness(e: &Expr) -> bool {
    let mut forms = crate::Forms::default();
    forms.include(e);
    !forms.variable_power
}

/// A typed specification that defines its semantics as a scoped formula.
/// Callers select this lowering when they supply the expected claim.
pub trait Lower {
    fn statement(&self) -> Option<Statement>;
}
impl Lower for Statement {
    fn statement(&self) -> Option<Statement> {
        self.context()?;
        Some(self.clone())
    }
}
impl Formula {
    /// Keep the same domain obligations for terms, witnesses and applications.
    pub fn requirements(e: &Expr) -> Option<Vec<Self>> {
        use crate::{RelOp, Requirement};
        if !supported_witness(e) {
            return None;
        }
        Some(
            e.requirements()
                .into_iter()
                .map(|r| {
                    let (term, op) = match r {
                        Requirement::Nonzero(a) => (a, RelOp::Ne),
                        Requirement::Nonnegative(a) => (a, RelOp::Ge),
                    };
                    Self::atom(term, op, Expr::int(0))
                })
                .collect(),
        )
    }
    pub fn atom(lhs: Expr, op: crate::RelOp, rhs: Expr) -> Self {
        Self::Atom(Relation { lhs, op, rhs })
    }
    pub fn conjunction(mut children: Vec<Self>) -> Self {
        if children.is_empty() {
            return Self::True;
        }
        if children.len() == 1 {
            return children.remove(0);
        }
        let right = children.split_off(children.len() / 2);
        Self::And(
            Box::new(Self::conjunction(children)),
            Box::new(Self::conjunction(right)),
        )
    }
    pub fn implies(self, b: Self) -> Self {
        Self::Implies(Box::new(self), Box::new(b))
    }
}
