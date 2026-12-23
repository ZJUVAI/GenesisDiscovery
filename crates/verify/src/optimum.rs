//! Sharp bounds for a real objective and a constant endpoint.
//! A strict global bound and an arbitrary positive tolerance prove nonattainment.
use crate::{
    Problem,
    logic::{Certificate, KernelProfile},
};
use expr::{
    Expr, RelOp, Relation,
    logic::{Formula as F, Sort, Statement},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Witness {
    Point(BTreeMap<String, Expr>),
    /// The certificate selects cells for the existential variables.
    Eliminate(Status),
    Approach {
        epsilon: String,
        values: BTreeMap<String, Expr>,
        strict: bool,
    },
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Optimum {
    pub witness: Witness,
    pub global: Certificate,
    pub local: Certificate,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Status {
    Attained,
    Sharp,
    Unattained,
}

fn atom(lhs: Expr, op: RelOp, rhs: Expr) -> F {
    F::Atom(Relation { lhs, op, rhs })
}
impl Witness {
    pub fn obligations(&self, p: &Problem) -> Option<(Statement, Statement)> {
        let mut global = Statement::from(p);
        global.context()?;
        if !matches!(p.goal.op, RelOp::Le | RelOp::Ge) || !p.goal.rhs.free_vars().is_empty() {
            return None;
        }
        let mut local = Statement {
            variables: vec![],
            assumptions: vec![],
            goal: F::True,
        };
        let (values, tolerance) = match self {
            Self::Eliminate(status) => {
                let n = p.variables.len();
                let bindings = p
                    .variables
                    .iter()
                    .enumerate()
                    .map(|(i, x)| (x.clone(), Expr::var(format!("#{}", n - 1 - i))))
                    .collect();
                let mut conjuncts = p
                    .assumptions
                    .iter()
                    .map(|r| {
                        atom(
                            r.lhs.substitute(&bindings),
                            r.op,
                            r.rhs.substitute(&bindings),
                        )
                    })
                    .collect::<Vec<_>>();
                let a = p.goal.lhs.substitute(&bindings);
                let b = p.goal.rhs.clone();
                if *status == Status::Attained {
                    conjuncts.push(atom(a, RelOp::Eq, b))
                } else {
                    if *status == Status::Unattained {
                        global.goal = F::Atom(Relation {
                            op: if p.goal.op == RelOp::Ge {
                                RelOp::Gt
                            } else {
                                RelOp::Lt
                            },
                            ..p.goal.clone()
                        });
                    }
                    let gap = if p.goal.op == RelOp::Ge {
                        Expr::mk_sub(a, b)
                    } else {
                        Expr::mk_sub(b, a)
                    };
                    conjuncts.push(atom(gap, RelOp::Lt, Expr::var(format!("#{n}"))));
                }
                let mut f = F::conjunction(conjuncts);
                for _ in 0..n {
                    f = F::Exists(Sort::Real, Box::new(f))
                }
                if *status != Status::Attained {
                    f = F::Forall(
                        Sort::Real,
                        Box::new(atom(Expr::var("#0"), RelOp::Gt, Expr::int(0)).implies(f)),
                    );
                }
                local.goal = f;
                local.context()?;
                return Some((global, local));
            }
            Self::Point(v) => (v, None),
            Self::Approach {
                epsilon,
                values,
                strict,
            } => {
                if p.variables.contains(epsilon) {
                    return None;
                }
                if *strict {
                    global.goal = F::Atom(Relation {
                        op: if p.goal.op == RelOp::Ge {
                            RelOp::Gt
                        } else {
                            RelOp::Lt
                        },
                        ..p.goal.clone()
                    })
                }
                let e = Expr::var(epsilon);
                local.variables.push((epsilon.clone(), Sort::Real));
                local
                    .assumptions
                    .push(atom(e.clone(), RelOp::Gt, Expr::int(0)));
                (values, Some(e))
            }
        };
        if values.len() != p.variables.len() {
            return None;
        }
        let context = local.context()?;
        let mut atoms = Vec::new();
        for x in &p.variables {
            let w = values.get(x)?;
            context.infer(w)?;
            atoms.extend(F::requirements(w)?);
        }
        for r in &p.assumptions {
            atoms.push(atom(
                r.lhs.substitute(values),
                r.op,
                r.rhs.substitute(values),
            ))
        }
        let a = p.goal.lhs.substitute(values);
        let b = p.goal.rhs.clone();
        local.goal = if let Some(e) = tolerance {
            let gap = if p.goal.op == RelOp::Ge {
                Expr::mk_sub(a, b)
            } else {
                Expr::mk_sub(b, a)
            };
            atom(gap, RelOp::Lt, e)
        } else {
            atom(a, RelOp::Eq, b)
        };
        for a in atoms.into_iter().rev() {
            local.goal = F::And(Box::new(a), Box::new(local.goal))
        }
        local.context()?;
        Some((global, local))
    }
}
impl Optimum {
    pub fn check(&self, p: &Problem) -> Option<Status> {
        self.check_profile(p).map(|(status, _)| status)
    }

    pub fn check_profile(&self, p: &Problem) -> Option<(Status, KernelProfile)> {
        let (global, local) = self.witness.obligations(p)?;
        let profile = self
            .global
            .check_profile(&global)?
            .max(self.local.check_profile(&local)?);
        let status = match self.witness {
            Witness::Eliminate(s) => s,
            Witness::Point(_) => Status::Attained,
            Witness::Approach { strict: true, .. } => Status::Unattained,
            Witness::Approach { strict: false, .. } => Status::Sharp,
        };
        Some((status, profile))
    }
}
