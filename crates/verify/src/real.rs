//! Real quantifier elimination by exact cylindrical sign decomposition.
//! All variables in distinct quantifier branches receive fresh names.
use crate::logic::Goal;
use expr::{
    Expr, Poly, PolyLimits, RelOp, Requirement,
    cad::{Cells, decompose},
    logic::{Context, Formula as F, Sort, supported_witness},
};

enum Matrix {
    Bool(bool),
    Test(Vec<usize>, RelOp),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}
impl Matrix {
    fn eval(&self, signs: &[i8]) -> Option<bool> {
        Some(match self {
            Self::Bool(b) => *b,
            Self::And(a, b) => a.eval(signs)? && b.eval(signs)?,
            Self::Or(a, b) => a.eval(signs)? || b.eval(signs)?,
            Self::Not(a) => !a.eval(signs)?,
            Self::Test(i, op) => {
                let s = i.iter().try_fold(1i8, |s, j| Some(s * signs.get(*j)?))?;
                match op {
                    RelOp::Eq => s == 0,
                    RelOp::Ne => s != 0,
                    RelOp::Gt => s > 0,
                    RelOp::Ge => s >= 0,
                    RelOp::Lt => s < 0,
                    RelOp::Le => s <= 0,
                }
            }
        })
    }
    fn fold(&self, cells: &Cells, prefix: &[bool]) -> Option<bool> {
        match (cells, prefix.split_first()) {
            (Cells::Point(s), None) => self.eval(s),
            (Cells::Stack(cs), Some((&all, rest))) if !cs.is_empty() => {
                for c in cs {
                    if self.fold(c, rest)? != all {
                        return Some(!all);
                    }
                }
                Some(all)
            }
            _ => None,
        }
    }
}
struct Prenex {
    vars: Vec<String>,
    all: Vec<bool>,
    polys: Vec<Poly>,
    context: Context,
    fuel: usize,
}
impl Prenex {
    fn column(&mut self, p: Poly) -> usize {
        self.polys.iter().position(|q| *q == p).unwrap_or_else(|| {
            self.polys.push(p);
            self.polys.len() - 1
        })
    }
    fn bind(&mut self, universal: bool) -> Option<Expr> {
        if self.vars.len() >= 12 {
            return None;
        }
        let x = (0usize..)
            .map(|i| format!("qe{i}"))
            .find(|x| self.context.lookup(x).is_none())?;
        self.context = self.context.declare(&x, Sort::Real)?;
        self.vars.push(x.clone());
        self.all.push(universal);
        Some(Expr::var(x))
    }

    fn compare_zero(&mut self, d: &Expr, op: RelOp) -> Option<Matrix> {
        use Matrix::And;
        let lim = PolyLimits {
            max_degree: 24,
            max_monomials: 512,
        };
        // Preserve explicit products. Signs multiply even at a repeated root.
        // Always collect guards from the original syntax before cancellation.
        let mut pending = vec![d];
        let mut columns = vec![];
        let mut guards = Vec::new();
        while let Some(e) = pending.pop() {
            if let Expr::Mul(a, b) = e {
                pending.extend([a.as_ref(), b.as_ref()]);
                continue;
            }
            self.fuel = self.fuel.checked_sub(1)?;
            let (n, b) = Poly::rational_from_expr(e, lim).ok()?;
            columns.push(self.column(n.mul(&b, lim).ok()?));
            guards.push(b);
        }
        let mut m = Matrix::Test(columns, op);
        for req in d.requirements() {
            self.fuel = self.fuel.checked_sub(1)?;
            let Requirement::Nonzero(g) = req else {
                return None;
            };
            guards.push(Poly::rational_from_expr(&g, lim).ok()?.0);
        }
        for g in guards {
            if g.as_constant().is_none() {
                self.fuel = self.fuel.checked_sub(1)?;
                m = And(
                    Box::new(Matrix::Test(vec![self.column(g)], RelOp::Ne)),
                    Box::new(m),
                )
            } else if g.is_zero() {
                return None;
            }
        }
        Some(m)
    }

    /// Lift each square root in this atom only. In a negative position the
    /// existential becomes universal as it moves across the negation.
    fn atom(&mut self, mut d: Expr, op: RelOp, positive: bool) -> Option<Matrix> {
        if !supported_witness(&d) {
            return None;
        }
        let mut guards = Vec::new();
        // The traversal visits the parent first. The last radicand is innermost.
        while let Some(a) = d.sqrt_radicands().pop() {
            let root = self.bind(!positive)?;
            let square = Expr::mk_mul(root.clone(), root.clone());
            guards.push(self.compare_zero(&root, RelOp::Ge)?);
            guards.push(self.compare_zero(&a, RelOp::Ge)?);
            guards.push(self.compare_zero(&Expr::mk_sub(square, a.clone()), RelOp::Eq)?);
            d = d.replace_subtree(&Expr::Call("sqrt".into(), vec![a]), &root);
        }
        let test = self.compare_zero(&d, op)?;
        Some(guards.into_iter().fold(test, |tail, guard| {
            Matrix::And(Box::new(guard), Box::new(tail))
        }))
    }
    fn lower(&mut self, f: &F, positive: bool) -> Option<Matrix> {
        use Matrix::*;
        self.fuel = self.fuel.checked_sub(1)?;
        Some(match f {
            F::True => Bool(true),
            F::False => Bool(false),
            F::Atom(r) => {
                let d = if r.rhs == Expr::int(0) {
                    r.lhs.clone()
                } else {
                    Expr::mk_sub(r.lhs.clone(), r.rhs.clone())
                };
                self.atom(d, r.op, positive)?
            }
            F::And(a, b) => And(
                Box::new(self.lower(a, positive)?),
                Box::new(self.lower(b, positive)?),
            ),
            F::Or(a, b) => Or(
                Box::new(self.lower(a, positive)?),
                Box::new(self.lower(b, positive)?),
            ),
            F::Not(a) => Not(Box::new(self.lower(a, !positive)?)),
            F::Implies(a, b) => Or(
                Box::new(Not(Box::new(self.lower(a, !positive)?))),
                Box::new(self.lower(b, positive)?),
            ),
            F::Exists(Sort::Real, _) | F::Forall(Sort::Real, _) => {
                let x = self.bind(matches!(f, F::Forall(..)) == positive)?;
                self.lower(&f.open(&self.context, &x)?, positive)?
            }
            _ => return None,
        })
    }
}
fn prenex(goal: &Goal) -> Option<(Prenex, Matrix)> {
    goal.context.check(&goal.target)?;
    let decl = goal.context.variables();
    if decl.iter().any(|(_, s)| *s != Sort::Real) {
        return None;
    }
    let mut env = Prenex {
        all: vec![true; decl.len()],
        vars: decl.into_iter().map(|(x, _)| x).collect(),
        context: goal.context.clone(),
        polys: vec![],
        fuel: 512,
    };
    let mut m = env.lower(&goal.target, true)?;
    for f in goal.context.facts() {
        m = Matrix::Or(
            Box::new(Matrix::Not(Box::new(env.lower(f, false)?))),
            Box::new(m),
        );
    }
    Some((env, m))
}
/// Return the complete sign tree and the truth value of the closed sequent.
pub fn evaluate(goal: &Goal) -> Option<(Cells, bool)> {
    let (env, m) = prenex(goal)?;
    let cells = decompose(&env.vars, &env.polys)?;
    let valid = m.fold(&cells, &env.all)?;
    Some((cells, valid))
}

/// Eliminate the bound variables. The output describes precisely the free
/// assignments on which the implication from assumptions to target is true.
pub fn eliminate(goal: &Goal) -> Option<F> {
    use std::collections::BTreeMap;
    let (env, m) = prenex(goal)?;
    let free = goal.context.variables().len();
    let projection = expr::cad::project(&env.vars, &env.polys, free)?;
    fn collect(
        base: &Cells,
        lift: &Cells,
        m: &Matrix,
        quantifiers: &[bool],
        out: &mut BTreeMap<Vec<i8>, bool>,
    ) -> Option<()> {
        match (base, lift) {
            (Cells::Point(signs), _) => {
                let valid = m.fold(lift, quantifiers)?;
                if out
                    .insert(signs.clone(), valid)
                    .is_some_and(|old| old != valid)
                {
                    return None;
                }
            }
            (Cells::Stack(bs), Cells::Stack(ls)) if bs.len() == ls.len() => {
                for (b, l) in bs.iter().zip(ls) {
                    collect(b, l, m, quantifiers, out)?
                }
            }
            _ => return None,
        }
        Some(())
    }
    let mut rows = BTreeMap::new();
    collect(
        &projection.base,
        &projection.lifted,
        &m,
        &env.all[free..],
        &mut rows,
    )?;
    if rows.values().all(|s| *s) {
        return Some(F::True);
    }
    if rows.values().all(|s| !*s) {
        return Some(F::False);
    }
    let mut cases = vec![];
    let mut fuel = 32768usize;
    for (signs, valid) in rows {
        if !valid {
            continue;
        }
        let mut atoms = vec![];
        for (p, s) in projection.polynomials.iter().zip(signs) {
            fuel = fuel.checked_sub(p.num_terms() + 1)?;
            let op = match s {
                -1 => RelOp::Lt,
                0 => RelOp::Eq,
                1 => RelOp::Gt,
                _ => return None,
            };
            atoms.push(F::atom(p.to_expr(), op, Expr::int(0)));
        }
        cases.push(F::conjunction(atoms));
    }
    while cases.len() > 1 {
        cases = cases
            .chunks(2)
            .map(|v| match v {
                [a, b] => F::Or(Box::new(a.clone()), Box::new(b.clone())),
                _ => v[0].clone(),
            })
            .collect()
    }
    let out = cases.pop()?;
    goal.context.check(&out)?;
    Some(out)
}
