//! Backward natural deduction. The checker reconstructs every child scope.
//! An atom asserts definedness and the stated relation. No classical complement
//! of a partial relation is inferred from its negation.
use crate::{
    Problem, ProofCert,
    partition::{Partition, Verdict},
};
use expr::{
    Expr, PolyLimits, RelOp, Relation,
    logic::{Context, Formula as F, Sort, Statement},
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Goal {
    pub context: Context,
    pub target: F,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Rule {
    Truth,
    Assume(usize),
    Abort(usize),
    Intro,
    Pair,
    Choose(bool),
    Fresh(String),
    Induct(String),
    Witness(Expr),
    Split(usize),
    Cases(usize),
    Apply(usize),
    Specialize(usize, Expr),
    Unpack(usize, String),
    Cut(F),
    Bridge {
        middle: Expr,
        strict_left: bool,
    },
    SplitSign(Expr),
    Have(Vec<F>),
    Restrict(Vec<String>),
    Rewrite {
        equality: usize,
        reverse: bool,
    },
    L0(Box<ProofCert>),
    Cells(Partition),
    /// Recompute the real decision from the expected goal. No tree is trusted.
    Real,
}
/// The strongest checker used by a successful replay. The input cannot set it.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelProfile {
    /// A single L0 leaf over a real arithmetic problem.
    MinimalL0,
    /// Scoped natural deduction, including induction or a restricted sort.
    ScopedLogic,
    /// At least one Sturm partition or real elimination step.
    RealClosedField,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Node {
    pub rule: Rule,
    pub children: Vec<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Certificate {
    pub version: u8,
    pub nodes: Vec<Node>,
}

impl From<&Problem> for Statement {
    fn from(p: &Problem) -> Self {
        Self {
            variables: p
                .variables
                .iter()
                .map(|x| (x.clone(), Sort::Real))
                .collect(),
            assumptions: p.assumptions.iter().cloned().map(F::Atom).collect(),
            goal: F::Atom(p.goal.clone()),
        }
    }
}
impl Goal {
    /// Check the original terms before copying them into the proof scope.
    pub fn from_problem(p: &Problem) -> Option<Self> {
        let mut context = Context::default();
        for name in &p.variables {
            context = context.declare(name, Sort::Real)?;
        }
        for assumption in &p.assumptions {
            context = context.assume_atom(assumption)?;
        }
        context.infer(&p.goal.lhs)?;
        context.infer(&p.goal.rhs)?;
        Some(Self {
            context,
            target: F::Atom(p.goal.clone()),
        })
    }
    pub fn new(s: &Statement) -> Option<Self> {
        Some(Self {
            context: s.context()?,
            target: s.goal.clone(),
        })
    }
    pub fn arithmetic(&self) -> Option<Problem> {
        let goal = match &self.target {
            F::Atom(r) => r.clone(),
            F::False => Relation {
                lhs: Expr::int(0),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
            _ => return None,
        };
        let declarations = self.context.variables();
        let mut assumptions: Vec<_> = self
            .context
            .facts()
            .into_iter()
            .filter_map(|f| match f {
                F::Atom(r) => Some(r.clone()),
                _ => None,
            })
            .collect();
        // Embed Nat in the nonnegative reals. Keep explicit assumption indices stable.
        for (x, s) in &declarations {
            if *s == Sort::Nat {
                assumptions.push(Relation {
                    lhs: Expr::var(x),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                })
            }
        }
        Some(Problem {
            variables: declarations.into_iter().map(|(x, _)| x).collect(),
            assumptions,
            goal,
        })
    }
    fn with(&self, f: &F) -> Self {
        Self {
            target: f.clone(),
            context: self.context.clone(),
        }
    }
    fn under(&self, f: &F) -> Option<Self> {
        Some(Self {
            target: self.target.clone(),
            context: self.context.assume_ref(f)?,
        })
    }
    fn instantiate(&self, binder: &F, w: &Expr, elim: bool) -> Option<Vec<Self>> {
        let f = binder.open(&self.context, w)?;
        let mut goals: Vec<_> = F::requirements(w)?
            .into_iter()
            .map(|target| Self {
                context: self.context.clone(),
                target,
            })
            .collect();
        goals.push(if elim { self.under(&f)? } else { self.with(&f) });
        Some(goals)
    }
    /// An empty list is a checked leaf. Invalid rules have no expansion.
    pub fn expand(&self, rule: &Rule) -> Option<Vec<Self>> {
        use Rule::*;
        let facts = self.context.facts();
        let fact = |i: &usize| facts.get(*i).copied();
        let t = &self.target;
        Some(match rule {
            Truth if *t == F::True => vec![],
            Assume(i) if fact(i)? == t => vec![],
            Abort(i) if *fact(i)? == F::False => vec![],
            Pair => {
                let F::And(a, b) = t else { return None };
                vec![self.with(a), self.with(b)]
            }
            Choose(left) => {
                let F::Or(a, b) = t else { return None };
                vec![self.with(if *left { a } else { b })]
            }
            Intro => match t {
                F::Implies(a, b) => vec![self.with(b).under(a)?],
                F::Not(a) => vec![self.with(&F::False).under(a)?],
                _ => return None,
            },
            Induct(x) => {
                let F::Forall(Sort::Nat, _) = t else {
                    return None;
                };
                let base = t.open(&self.context, &Expr::int(0))?;
                let ctx = self.context.declare(x, Sort::Nat)?;
                let n = Expr::var(x);
                let hypothesis = t.open(&ctx, &n)?;
                let step = t.open(&ctx, &Expr::mk_add(n, Expr::int(1)))?;
                vec![
                    self.with(&base),
                    Self {
                        context: ctx.assume(hypothesis)?,
                        target: step,
                    },
                ]
            }
            Fresh(x) => {
                let F::Forall(s, _) = t else { return None };
                let c = self.context.declare(x, *s)?;
                vec![Self {
                    target: t.open(&c, &Expr::var(x))?,
                    context: c,
                }]
            }
            Witness(w) if matches!(t, F::Exists(..)) => return self.instantiate(t, w, false),
            Split(i) => {
                let F::And(a, b) = fact(i)? else { return None };
                vec![self.under(a)?.under(b)?]
            }
            Cases(i) => {
                let F::Or(a, b) = fact(i)? else { return None };
                vec![self.under(a)?, self.under(b)?]
            }
            Apply(i) => match fact(i)? {
                F::Implies(a, b) => vec![self.with(a), self.under(b)?],
                F::Not(a) => vec![self.with(a)],
                _ => return None,
            },
            Specialize(i, w) if matches!(fact(i)?, F::Forall(..)) => {
                return self.instantiate(fact(i)?, w, true);
            }
            Unpack(i, x) => {
                let f = fact(i)?;
                let F::Exists(s, _) = f else { return None };
                let c = self.context.declare(x, *s)?;
                vec![Self {
                    context: c.assume(f.open(&c, &Expr::var(x))?)?,
                    target: t.clone(),
                }]
            }
            Rewrite { equality, reverse } => {
                let F::Atom(r) = fact(equality)? else {
                    return None;
                };
                if r.op != RelOp::Eq {
                    return None;
                }
                let (a, b) = if *reverse {
                    (&r.rhs, &r.lhs)
                } else {
                    (&r.lhs, &r.rhs)
                };
                let target = t.rewrite(&self.context, a, b)?;
                if target == *t {
                    return None;
                }
                vec![Self {
                    context: self.context.clone(),
                    target,
                }]
            }
            Bridge {
                middle: m,
                strict_left,
            } => {
                self.context.infer(m)?;
                let F::Atom(r) = t else { return None };
                let weak = match r.op {
                    RelOp::Ge | RelOp::Gt => RelOp::Ge,
                    RelOp::Le | RelOp::Lt => RelOp::Le,
                    RelOp::Eq => RelOp::Eq,
                    RelOp::Ne => return None,
                };
                let (first, second) = if *strict_left {
                    (r.op, weak)
                } else {
                    (weak, r.op)
                };
                vec![
                    self.with(&F::atom(r.lhs.clone(), first, m.clone())),
                    self.with(&F::atom(m.clone(), second, r.rhs.clone())),
                ]
            }
            SplitSign(x) => {
                self.context.infer(x)?;
                // Totality is valid only after all partial operations are excluded.
                if !x.requirements().is_empty() || !expr::logic::supported_witness(x) {
                    return None;
                }
                expr::Poly::from_expr(x, PolyLimits::default()).ok()?;
                vec![
                    self.under(&F::atom(x.clone(), RelOp::Ge, Expr::int(0)))?,
                    self.under(&F::atom(x.clone(), RelOp::Le, Expr::int(0)))?,
                ]
            }
            Have(lemmas) => {
                if lemmas.is_empty() || lemmas.len() > 256 {
                    return None;
                }
                let mut sub = Vec::new();
                let mut last = self.clone();
                for f in lemmas {
                    self.context.check(f)?;
                    sub.push(self.with(f));
                    last = last.under(f)?;
                }
                sub.push(last);
                sub
            }
            Restrict(vars) => {
                let mut context = Context::default();
                for x in vars {
                    context = context.declare(x, self.context.lookup(x)?)?
                }
                context.check(t)?;
                for f in facts {
                    if context.check(f).is_some() {
                        context = context.assume(f.clone())?
                    }
                }
                if context == self.context {
                    return None;
                }
                vec![Self {
                    context,
                    target: t.clone(),
                }]
            }
            Cut(f) => {
                let child = self.under(f)?;
                vec![self.with(f), child]
            }
            L0(cert) => {
                self.arithmetic()?
                    .check_proof(cert, PolyLimits::default())
                    .ok()?;
                vec![]
            }
            Real if crate::real::evaluate(self)?.1 => vec![],
            Cells(c) if c.check(&self.arithmetic()?)? == Verdict::Valid => vec![],
            _ => return None,
        })
    }
}
impl Certificate {
    pub const VERSION: u8 = 2;

    pub fn check(&self, s: &Statement) -> Option<()> {
        self.check_profile(s).map(|_| ())
    }

    pub fn check_profile(&self, s: &Statement) -> Option<KernelProfile> {
        let n = self.nodes.len();
        if self.version != Self::VERSION || n == 0 || n > 4096 {
            return None;
        }
        let mut profile = if s.variables.iter().all(|(_, sort)| *sort == Sort::Real)
            && s.assumptions.iter().all(|f| matches!(f, F::Atom(_)))
            && matches!(s.goal, F::Atom(_))
        {
            KernelProfile::MinimalL0
        } else {
            KernelProfile::ScopedLogic
        };
        let mut goals = vec![None; n];
        goals[n - 1] = Some(Goal::new(s)?);
        for (i, node) in self.nodes.iter().enumerate().rev() {
            let goal = goals[i].take()?;
            let children = goal.expand(&node.rule)?;
            profile = profile.max(match node.rule {
                Rule::L0(_) => KernelProfile::MinimalL0,
                Rule::Real | Rule::Cells(_) => KernelProfile::RealClosedField,
                _ => KernelProfile::ScopedLogic,
            });
            if node.children.len() != children.len() {
                return None;
            }
            for (&j, g) in node.children.iter().zip(children) {
                if j >= i || goals[j].as_ref().is_some_and(|other| other != &g) {
                    return None;
                }
                goals[j] = Some(g);
            }
        }
        Some(profile)
    }
}

impl From<ProofCert> for Certificate {
    fn from(c: ProofCert) -> Self {
        Self {
            version: Self::VERSION,
            nodes: vec![Node {
                rule: Rule::L0(Box::new(c)),
                children: vec![],
            }],
        }
    }
}

impl Certificate {
    /// Lower the caller's expected objects again at the replay boundary.
    pub fn check_source(&self, source: &impl expr::logic::Lower) -> Option<()> {
        self.check(&source.statement()?)
    }
}
