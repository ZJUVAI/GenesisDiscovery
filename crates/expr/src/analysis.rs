//! Scalar maps, real limits, one-sided limits and convergence of sequences.
//! Bound indices in limit formulas are assigned only after validation.
use crate::{
    Expr, RelOp,
    logic::{Context, Formula as F, Lower, Sort, Statement},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Map {
    pub parameter: String,
    pub domain: Sort,
    pub body: Expr,
}
/// Keep the domain of an argument even when the map ignores it.
#[must_use]
pub struct Application {
    pub value: Expr,
    pub obligations: Vec<F>,
}
impl Map {
    pub fn check(&self, c: &Context) -> Option<Sort> {
        c.declare(&self.parameter, self.domain)?.infer(&self.body)
    }
    pub fn apply(&self, c: &Context, x: &Expr) -> Option<Application> {
        self.check(c)?;
        if !self.domain.accepts(c.infer(x)?) {
            return None;
        }
        let result = self.at(x);
        c.infer(&result)?;
        let obligations = F::requirements(x)?;
        Some(Application {
            value: result,
            obligations,
        })
    }
    pub(crate) fn at(&self, x: &Expr) -> Expr {
        self.body
            .substitute(&BTreeMap::from([(self.parameter.clone(), x.clone())]))
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Approach {
    Both(Expr),
    Left(Expr),
    Right(Expr),
    PositiveInfinity,
    NegativeInfinity,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Target {
    Finite(Expr),
    PositiveInfinity,
    NegativeInfinity,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Limit {
    pub map: Map,
    pub at: Approach,
    pub target: Target,
}
fn positive(x: Expr) -> F {
    F::atom(x, RelOp::Gt, Expr::int(0))
}
fn close(x: Expr, r: Expr) -> F {
    F::conjunction(vec![
        F::atom(x.clone(), RelOp::Lt, r.clone()),
        F::atom(x, RelOp::Gt, Expr::mk_neg(r)),
    ])
}
impl Lower for Limit {
    fn statement(&self) -> Option<Statement> {
        use Approach::*;
        let c = Context::default();
        self.map.check(&c)?;
        let domain = self.map.domain;
        if !(domain == Sort::Real || domain == Sort::Nat && self.at == PositiveInfinity) {
            return None;
        }
        let x = Expr::var("#0");
        let delta = Expr::var("#1");
        let eps = Expr::var("#2");
        let near = match &self.at {
            PositiveInfinity => F::atom(x.clone(), RelOp::Gt, delta),
            NegativeInfinity => F::atom(x.clone(), RelOp::Lt, Expr::mk_neg(delta)),
            Both(a) | Left(a) | Right(a) => {
                // An undefined center must not make a deleted neighborhood vacuous.
                c.infer(a)?;
                crate::Algebraic::from_constant_expr(a)?;
                let diff = Expr::mk_sub(x.clone(), a.clone());
                let op = match self.at {
                    Left(_) => RelOp::Lt,
                    Right(_) => RelOp::Gt,
                    _ => RelOp::Ne,
                };
                F::conjunction(vec![
                    F::atom(diff.clone(), op, Expr::int(0)),
                    close(diff, delta),
                ])
            }
        };
        let y = self.map.at(&x);
        let bound = match &self.target {
            Target::Finite(a) => {
                c.infer(a)?;
                close(Expr::mk_sub(y, a.clone()), eps)
            }
            Target::PositiveInfinity => F::atom(y, RelOp::Gt, eps),
            Target::NegativeInfinity => F::atom(y, RelOp::Lt, Expr::mk_neg(eps)),
        };
        let tail = F::Forall(domain, Box::new(near.implies(bound)));
        let exists = F::Exists(
            Sort::Real,
            Box::new(F::conjunction(vec![positive(Expr::var("#0")), tail])),
        );
        let goal = F::Forall(
            Sort::Real,
            Box::new(positive(Expr::var("#0")).implies(exists)),
        );
        let s = Statement {
            variables: vec![],
            assumptions: vec![],
            goal,
        };
        s.context()?;
        Some(s)
    }
}

/// A real tail implies convergence along the natural indices.
impl Limit {
    pub fn real_tail(&self) -> Option<Limit> {
        self.statement()?;
        if self.map.domain != Sort::Nat {
            return None;
        }
        let mut tail = self.clone();
        tail.map.domain = Sort::Real;
        tail.statement()?;
        Some(tail)
    }
}
