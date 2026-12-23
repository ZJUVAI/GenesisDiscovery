//! Replay sign tables on the real line. Only the isolating intervals are supplied.
use crate::Problem;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, Requirement, Sturm};
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Partition(pub Vec<(Q, Q)>);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    Valid,
    Refuted(usize),
    Undefined(usize),
}

struct Test {
    op: RelOp,
    numerator: usize,
    denominator: usize,
    guards: Vec<usize>,
}
struct Table {
    polynomials: Vec<Vec<Q>>,
    tests: Vec<Test>,
    product: Poly,
}
impl Table {
    fn add(&mut self, p: Poly) -> Option<usize> {
        let mut v = vec![Q::zero(); p.degree() as usize + 1];
        for (m, q) in p.terms() {
            v[m.degree() as usize] = q.clone()
        }
        if let Some(i) = self.polynomials.iter().position(|q| q == &v) {
            return Some(i);
        }
        if p.degree() > 0 {
            self.product = self.product.mul(&p, PolyLimits::default()).ok()?
        }
        self.polynomials.push(v);
        Some(self.polynomials.len() - 1)
    }
    fn relation(&mut self, r: &Relation) -> Option<()> {
        let l = PolyLimits::default();
        let d = Expr::mk_sub(r.lhs.clone(), r.rhs.clone());
        let (n, b) = Poly::rational_from_expr(&d, l).ok()?;
        let mut guards = Vec::new();
        for req in d.requirements() {
            let Requirement::Nonzero(g) = req else {
                return None;
            };
            let (a, _) = Poly::rational_from_expr(&g, l).ok()?;
            guards.push(self.add(a)?);
        }
        let numerator = self.add(n)?;
        let denominator = self.add(b)?;
        self.tests.push(Test {
            op: r.op,
            numerator,
            denominator,
            guards,
        });
        Some(())
    }
    fn build(p: &Problem) -> Option<Self> {
        let [x] = p.variables.as_slice() else {
            return None;
        };
        if p.assumptions.len() > 128 {
            return None;
        }
        let mut t = Self {
            polynomials: vec![],
            tests: vec![],
            product: Poly::one(),
        };
        for r in p.assumptions.iter().chain([&p.goal]) {
            for e in [&r.lhs, &r.rhs] {
                if !expr::logic::supported_witness(e)
                    || !e.free_vars().is_subset(&BTreeSet::from([x.clone()]))
                {
                    return None;
                }
            }
            t.relation(r)?;
        }
        Some(t)
    }
    fn roots(&self) -> Option<Sturm> {
        let mut v = vec![Q::zero(); self.product.degree() as usize + 1];
        for (m, q) in self.product.terms() {
            v[m.degree() as usize] = q.clone()
        }
        Sturm::new(v)
    }
    fn cell(&self, a: &Q, b: Option<&Q>, cell: usize) -> Option<Verdict> {
        let signs = self
            .polynomials
            .iter()
            .map(|v| {
                if let Some(b) = b
                    && v.len() > 1
                    && Sturm::new(v.clone())?.count(a, b)? == 1
                {
                    return Some(0i8);
                }
                let q = v.iter().rev().fold(Q::zero(), |s, c| s * a + c);
                Some(if q.is_zero() {
                    0
                } else if q.is_positive() {
                    1
                } else {
                    -1
                })
            })
            .collect::<Option<Vec<_>>>()?;
        for (i, t) in self.tests.iter().enumerate() {
            let goal = i + 1 == self.tests.len();
            if signs[t.denominator] == 0 || t.guards.iter().any(|j| signs[*j] == 0) {
                return Some(if goal {
                    Verdict::Undefined(cell)
                } else {
                    Verdict::Valid
                });
            }
            let s = signs[t.numerator] * signs[t.denominator];
            let holds = match t.op {
                RelOp::Eq => s == 0,
                RelOp::Ne => s != 0,
                RelOp::Ge => s >= 0,
                RelOp::Gt => s > 0,
                RelOp::Le => s <= 0,
                RelOp::Lt => s < 0,
            };
            if !holds {
                return Some(if goal {
                    Verdict::Refuted(cell)
                } else {
                    Verdict::Valid
                });
            }
        }
        Some(Verdict::Valid)
    }
}

/// Return the union polynomial's root counter. None inside Some means constant.
pub fn boundary(p: &Problem) -> Option<Option<Sturm>> {
    let t = Table::build(p)?;
    if t.product.degree() == 0 {
        Some(None)
    } else {
        Some(Some(t.roots()?))
    }
}
impl Partition {
    pub fn check(&self, p: &Problem) -> Option<Verdict> {
        let t = Table::build(p)?;
        if t.product.degree() == 0 {
            return self.0.is_empty().then(|| t.cell(&Q::one(), None, 0))?;
        }
        let roots = t.roots()?;
        if roots.total()? != self.0.len() {
            return None;
        }
        for (i, (a, b)) in self.0.iter().enumerate() {
            if (i > 0 && self.0[i - 1].1 > *a) || roots.count(a, b)? != 1 {
                return None;
            }
        }
        let first = self.0.first().map(|p| p.0.clone()).unwrap_or_default();
        let mut result = t.cell(&first, None, 0)?;
        for (i, (a, b)) in self.0.iter().enumerate() {
            for v in [t.cell(a, Some(b), 2 * i + 1)?, t.cell(b, None, 2 * i + 2)?] {
                if result == Verdict::Valid {
                    result = v
                }
            }
        }
        Some(result)
    }
}
