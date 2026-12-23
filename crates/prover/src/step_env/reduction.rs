//! Build the subgoals and retain their exact reconstruction in the same plan.
use super::{
    StepAction, canonical_diff,
    composition::{compose_bridge_certs, compose_cut_certs},
    homogenize::{build_homogenize_plan, compose_homogenize_plan_cert},
    substitution,
    terms::prove_cyclic_terms_bridge_cert,
};
use crate::Strategy;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, logic::Formula, parse, parse_relation};
use proof::CertBuilder;
use verify::{
    CaseSplitCert, Problem, ProofCert,
    logic::{Goal, Rule},
};

fn polynomial_sign_cert(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let (diff, op) = canonical_diff(&problem.goal);
    let normal = Poly::from_expr(&diff, limits).ok()?.to_expr();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let step = match op {
        RelOp::Ge => builder.prove_nonneg(&normal)?,
        RelOp::Gt => builder.prove_pos(&normal)?,
        _ => return None,
    };
    let proof = builder.finish(step);
    problem.check_proof(&proof, limits).ok()?;
    Some(proof)
}

/// Compose child certificates for `action` into a single pure-L0 `ProofCert` for `problem`,
/// and verify it independently with `verify::verify_proof`.
pub fn compose_action_certs(
    problem: &Problem,
    action: &StepAction,
    child_certs: &[ProofCert],
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    Reduction::plan(problem, action)?.compose(child_certs, limits)
}

impl StepAction {
    /// Each direct step selects a fixed order of registered arithmetic actions.
    pub(super) fn bound_actions(&self) -> Option<&'static [&'static str]> {
        Some(match self {
            StepAction::SumBound { kind, .. } => match kind.as_str() {
                "tangent" => &[
                    "tangent::prove_via_tangent_line",
                    "tangent::prove_via_constrained_pairwise_tangent",
                    "tangent::prove_via_abcd_pairwise_collapse",
                ],
                "cyclic_linear" => &["tangent::prove_via_cyclic_telescoping"],
                "denom_amgm" => &["cauchy::prove_via_denom_pow_amgm"],
                "radical_linear" => &[
                    "l1_apply::prove_radical_sum_via_l1",
                    "l1_apply::prove_recip_radical_sum_via_l1",
                    "l1_apply::prove_kth_root_sum_via_l1",
                    "l1_apply::prove_cuberoot_sum_via_power_mean",
                    "rad_lower::prove_sqrt_sum_via_linear_lower",
                    "rad_lower::prove_radical_sum_via_amgm",
                ],
                _ => return None,
            },
            StepAction::ProdBound { kind } => match kind.as_str() {
                "factor_amgm" => &["amgm::prove_via_factor_amgm"],
                "univar_factor" => &["amgm::prove_via_univar_factor_bound"],
                _ => return None,
            },
            _ => return None,
        })
    }

    pub(crate) fn logic_rule(&self) -> Option<Rule> {
        match self {
            Self::InsertBridge { expr } => Some(Rule::Bridge {
                middle: parse(expr).ok()?,
                strict_left: true,
            }),
            Self::AddLemma { lemma } => Some(Rule::Cut(Formula::Atom(parse_relation(lemma).ok()?))),
            _ => None,
        }
    }
}

type Transport<'a> = dyn Fn(&ProofCert, PolyLimits) -> Option<ProofCert> + Send + Sync + 'a;

enum Reconstruction<'a> {
    Leaf,
    Unary(Box<Transport<'a>>),
    Bridge,
    Cut(Relation),
    Split(Expr),
}

/// A reduction owns the subgoals and the data needed for reconstruction.
/// Composition never calls a solver to recover an intermediate proof.
pub struct Reduction<'a> {
    parent: &'a Problem,
    children: Vec<Problem>,
    reconstruction: Reconstruction<'a>,
}

pub fn generate_subgoals(problem: &Problem, action: &StepAction) -> Result<Vec<Problem>, String> {
    Ok(Reduction::plan(problem, action)?.children)
}

impl<'a> Reduction<'a> {
    pub(super) fn unary(
        parent: &'a Problem,
        child: Problem,
        transport: impl Fn(&ProofCert, PolyLimits) -> Option<ProofCert> + Send + Sync + 'a,
    ) -> Self {
        Self {
            parent,
            children: vec![child],
            reconstruction: Reconstruction::Unary(Box::new(transport)),
        }
    }
    pub fn plan(parent: &'a Problem, action: &'a StepAction) -> Result<Self, String> {
        Self::prepare(parent, action, None)
    }
    pub(crate) fn plan_with_strategy(
        parent: &'a Problem,
        action: &'a StepAction,
        strategy: &dyn Strategy,
    ) -> Result<Self, String> {
        Self::prepare(parent, action, Some(strategy))
    }

    fn prepare(
        p: &'a Problem,
        action: &'a StepAction,
        strategy: Option<&dyn Strategy>,
    ) -> Result<Self, String> {
        let limits = PolyLimits::default();
        let leaf = || Self {
            parent: p,
            children: vec![],
            reconstruction: Reconstruction::Leaf,
        };
        Ok(match action {
            StepAction::InsertBridge { .. } | StepAction::AddLemma { .. } => {
                let rule = action
                    .logic_rule()
                    .ok_or("invalid bridge or lemma syntax")?;
                let children = Goal::from_problem(p)
                    .and_then(|g| g.expand(&rule))
                    .and_then(|s| s.iter().map(Goal::arithmetic).collect::<Option<Vec<_>>>())
                    .ok_or("invalid bridge or lemma scope")?;
                let reconstruction = match rule {
                    Rule::Bridge { .. } => Reconstruction::Bridge,
                    Rule::Cut(Formula::Atom(lemma)) => Reconstruction::Cut(lemma),
                    _ => return Err("unrecognized step rule".into()),
                };
                Self {
                    parent: p,
                    children,
                    reconstruction,
                }
            }
            StepAction::CaseSplit { expr } => {
                let split = parse(expr).map_err(|e| format!("split `{expr}`: {e}"))?;
                if !split.requirements().is_empty()
                    || !expr::logic::supported_witness(&split)
                    || !split.denominators().is_empty()
                    || Poly::from_expr(&split, limits).is_err()
                    || !split.free_vars().iter().all(|v| p.variables.contains(v))
                {
                    return Err("invalid split expression".into());
                }
                let (a, b) = crate::casesplit::make_split_branches(p, &split);
                Self {
                    parent: p,
                    children: vec![a, b],
                    reconstruction: Reconstruction::Split(split),
                }
            }
            StepAction::Substitute {
                kind,
                order,
                scales,
            } => substitution::plan(p, kind, order.as_deref(), scales.as_ref(), limits)?,
            StepAction::Homogenize { expr } => {
                let Some(plan) = build_homogenize_plan(p, expr.as_deref(), limits) else {
                    return Ok(leaf());
                };
                Self::unary(p, plan.subgoal.clone(), move |c, l| {
                    compose_homogenize_plan_cert(p, &plan, c, &[], l)
                })
            }
            StepAction::CauchyHolder { kind, weights } => {
                let w = weights.as_deref();
                let err = || format!("{kind} not applicable");
                match kind.as_str() {
                    "titu" | "complement_titu" => {
                        let complement = kind == "complement_titu";
                        let child = crate::cauchy::step_build_titu(p, w, complement, limits)
                            .ok_or_else(err)?
                            .0;
                        Self::unary(p, child, move |c, l| {
                            crate::cauchy::step_compose_titu(p, w, complement, c, l)
                        })
                    }
                    "radical_cauchy" => {
                        let child = crate::cauchy::step_build_radical_cauchy(p, w, limits)
                            .ok_or_else(err)?
                            .0;
                        Self::unary(p, child, move |c, l| {
                            crate::cauchy::step_compose_radical_cauchy(p, w, c, l)
                        })
                    }
                    "recip_radical_holder" => {
                        let child = crate::holder::step_build_recip_radical_holder(p, w, limits)
                            .ok_or_else(err)?
                            .0;
                        Self::unary(p, child, move |c, l| {
                            crate::holder::step_compose_recip_radical_holder(p, w, c, l)
                        })
                    }
                    "recip_radical_cauchy" => {
                        let child = crate::holder::step_build_recip_radical_cauchy(p, w, limits)
                            .ok_or_else(err)?
                            .0;
                        Self::unary(p, child, move |c, l| {
                            crate::holder::step_compose_recip_radical_cauchy(p, w, c, l)
                        })
                    }
                    _ => return Err(format!("unsupported cauchy_holder kind `{kind}`")),
                }
            }
            StepAction::PowerLift { degree } => match degree {
                2 => Self::unary(
                    p,
                    crate::holder::step_build_square_lift(p).ok_or("square lift not applicable")?,
                    move |c, l| crate::holder::step_compose_square_lift(p, c, l),
                ),
                6 => Self::unary(
                    p,
                    crate::holder::step_build_sixth_power_lift(p)
                        .ok_or("sixth power lift not applicable")?
                        .0,
                    move |c, l| crate::holder::step_compose_sixth_power_lift(p, c, l),
                ),
                _ => {
                    return Err(format!(
                        "unsupported PowerLift degree `{degree}` (expected 2 or 6)"
                    ));
                }
            },
            StepAction::SumBound { kind, bound } => match kind.as_str() {
                "reverse_amgm" => Self::unary(
                    p,
                    crate::cauchy::step_build_reverse_amgm(p, limits)
                        .ok_or("reverse AM-GM not applicable")?
                        .0,
                    move |c, l| crate::cauchy::step_compose_reverse_amgm(p, c, l),
                ),
                "term_bound" => {
                    let b = bound.as_deref().ok_or("term_bound requires a bound")?;
                    let prove = |strategy: &dyn Strategy| {
                        prove_cyclic_terms_bridge_cert(p, b, strategy, limits)
                    };
                    let (child, cert, left) = match strategy {
                        Some(strategy) => prove(strategy),
                        None => crate::engine::with_step_strategy(true, prove),
                    }?;
                    let middle = if left {
                        child.goal.lhs.clone()
                    } else {
                        child.goal.rhs.clone()
                    };
                    Self::unary(p, child, move |c, l| {
                        if left {
                            compose_bridge_certs(p, &middle, &cert, c, l)
                        } else {
                            compose_bridge_certs(p, &middle, c, &cert, l)
                        }
                        .ok()
                    })
                }
                _ if action.bound_actions().is_some() => leaf(),
                _ => return Err(format!("unsupported sum_bound kind `{kind}`")),
            },
            StepAction::ProdBound { kind } if action.bound_actions().is_none() => {
                return Err(format!("unsupported prod_bound kind `{kind}`"));
            }
            StepAction::ProdBound { .. } | StepAction::CallLeafSolver { .. } => leaf(),
        })
    }

    pub fn subgoals(&self) -> &[Problem] {
        &self.children
    }

    pub fn compose(&self, certs: &[ProofCert], limits: PolyLimits) -> Result<ProofCert, String> {
        let parent = self.parent;
        if self.children.is_empty() {
            let [cert] = certs else {
                return Err("expected one leaf certificate".into());
            };
            parent
                .check_proof(cert, limits)
                .map_err(|e| e.to_string())?;
            return Ok(cert.clone());
        }
        if certs.len() != self.children.len() {
            return Err(format!(
                "expected {} child certificates",
                self.children.len()
            ));
        }
        for (i, (child, cert)) in self.children.iter().zip(certs).enumerate() {
            child
                .check_proof(cert, limits)
                .map_err(|e| format!("child {i}: {e}"))?;
        }
        let cert = match (&self.reconstruction, certs) {
            (Reconstruction::Unary(transport), [c]) => {
                transport(c, limits).ok_or("could not transport the child certificate")?
            }
            (Reconstruction::Split(split), [a, b]) => ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(CaseSplitCert {
                    split_expr: split.clone(),
                    nonneg_branch: Box::new(a.clone()),
                    nonpos_branch: Box::new(b.clone()),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            },
            (Reconstruction::Cut(lemma), [a, b]) => compose_cut_certs(parent, lemma, a, b)?,
            (Reconstruction::Bridge, [a, b]) => {
                // A local normalization cannot become an assumption of the parent.
                let flatten = |i: usize, c: &ProofCert| {
                    (a.homogenization != b.homogenization && c.homogenization.is_some())
                        .then(|| polynomial_sign_cert(&self.children[i], limits))
                        .flatten()
                };
                compose_bridge_certs(
                    parent,
                    &self.children[0].goal.rhs,
                    flatten(0, a).as_ref().unwrap_or(a),
                    flatten(1, b).as_ref().unwrap_or(b),
                    limits,
                )?
            }
            _ => return Err("invalid reduction arity".into()),
        };
        parent
            .check_proof(&cert, limits)
            .map_err(|e| format!("L0 replay failed: {e}"))?;
        Ok(cert)
    }
}
