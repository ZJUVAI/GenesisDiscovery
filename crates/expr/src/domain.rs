//! Conditions on the original syntax. Never cancel a factor before collecting these.
use crate::Expr;
use num_traits::Signed;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Requirement {
    Nonzero(Expr),
    Nonnegative(Expr),
}

impl Expr {
    pub fn requirements(&self) -> BTreeSet<Requirement> {
        use Expr::*;
        let mut out = BTreeSet::new();
        let mut stack = vec![self];
        while let Some(e) = stack.pop() {
            match e {
                Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) | Pow(a, b) => {
                    stack.extend([&**a, &**b]);
                    if matches!(e, Div(..)) {
                        out.insert(Requirement::Nonzero(*b.clone()));
                    }
                    if matches!(e, Pow(..))
                        && let Ok(r) = b.eval_rational(&BTreeMap::new())
                    {
                        if r.is_negative() {
                            out.insert(Requirement::Nonzero(*a.clone()));
                        }
                        if !r.denom().bit(0) {
                            out.insert(Requirement::Nonnegative(*a.clone()));
                        }
                    }
                }
                Call(name, args) => {
                    if name == "sqrt"
                        && let [a] = args.as_slice()
                    {
                        out.insert(Requirement::Nonnegative(a.clone()));
                    }
                    stack.extend(args);
                }
                Neg(a) => stack.push(a),
                _ => {}
            }
        }
        out
    }
}
