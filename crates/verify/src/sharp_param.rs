//! Trusted verifier for sharp parametric inequalities and piecewise sharp theorems.
//!
//! This module checks universal bounds and formal sharpness certificates on top of the
//! minimal L0 proof verifier (`verify_proof`). It has zero C dependencies and never uses
//! floating-point arithmetic for accept or reject decisions.

use crate::{EvidenceLevel, Problem, ProofCert, VerifyError, verify_proof};
use expr::{Expr, Poly, PolyError, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

/// A parametric inequality theorem with universal bound and sharpness certificates.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SharpParametricTheorem {
    /// Symbolic parameter variable names (for example, `["a", "b"]`).
    pub params: Vec<String>,
    /// Domain constraints that refer to `params` only.
    pub param_assumptions: Vec<Relation>,
    /// State variable names, disjoint from `params` (for example, `["x", "y"]`).
    pub vars: Vec<String>,
    /// Domain constraints that refer to `params` and `vars`.
    pub state_assumptions: Vec<Relation>,
    /// Universal inequality goal (`>=`, `<=`, `>`, or `<`) over `params` and `vars`.
    pub goal: Relation,
    /// Minimal L0 proof certificate for `param_assumptions, state_assumptions |- goal`.
    pub bound_cert: ProofCert,
    /// Sharpness certificate showing that the bound is tight across `param_assumptions`.
    pub sharpness: SharpnessCert,
}

/// Formal certificate showing that a parametric bound is sharp.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[allow(clippy::large_enum_variant)]
pub enum SharpnessCert {
    /// Equality holds at a feasible symbolic witness for every valid parameter tuple.
    ///
    /// Prefer `RadicalLift` inside `witness_map` over `aux_assumptions` so the kernel
    /// verifies radicand non-negativity directly in L0. When `aux_assumptions` is non-empty,
    /// `aux_witness_map` and `aux_feasibility_certs` must prove that `aux_assumptions` is
    /// satisfiable under `param_assumptions` alone.
    ///
    /// Assumption order for `feasibility_certs` and `equality_cert`:
    /// `param_assumptions[0..m]`, then `aux_assumptions[0..k]`.
    Attained {
        /// Symbolic witness expression for each variable in `vars`.
        witness_map: BTreeMap<String, Expr>,
        /// Optional auxiliary witness variables, disjoint from `params` and `vars`.
        #[serde(default)]
        aux_vars: Vec<String>,
        /// Optional constraints on `aux_vars` (and `params`).
        #[serde(default)]
        aux_assumptions: Vec<Relation>,
        /// Symbolic witness for each auxiliary variable, required when `aux_assumptions` is non-empty.
        #[serde(default)]
        aux_witness_map: BTreeMap<String, Expr>,
        /// One L0 certificate per entry in `aux_assumptions` after substituting `aux_witness_map`,
        /// proved under `param_assumptions` alone.
        #[serde(default)]
        aux_feasibility_certs: Vec<ProofCert>,
        /// One L0 certificate per state assumption after substituting `witness_map`.
        feasibility_certs: Vec<ProofCert>,
        /// L0 certificate for `lhs - rhs = 0` after substituting `witness_map`.
        equality_cert: ProofCert,
    },
    /// The bound gap approaches zero along a feasible symbolic curve as `t_var -> 0+`.
    ///
    /// Assumption order for `feasibility_certs` and `squeeze_cert`:
    /// `param_assumptions[0..m]`, then `t_var > 0` at index `m`, then `t_var <= t_upper`
    /// at index `m + 1`.
    BoundaryLimit {
        /// Symbolic curve expression for each variable in `vars`.
        curve_map: BTreeMap<String, Expr>,
        /// Positive approach parameter name, disjoint from `params` and `vars`.
        t_var: String,
        /// Strict positive upper bound `t_upper > 0` for the interval `0 < t_var <= t_upper`.
        t_upper: BigRational,
        /// One L0 certificate per state assumption after substituting `curve_map`.
        feasibility_certs: Vec<ProofCert>,
        /// Positive rate expression in `params` only, independent of `t_var` and `vars`.
        rate_k_expr: Expr,
        /// Positive integer exponent `q >= 1` in `gap <= rate_k_expr * t_var^q`.
        rate_power_q: u32,
        /// L0 certificate proving `rate_k_expr > 0` under `param_assumptions`.
        k_pos_cert: ProofCert,
        /// L0 certificate proving `gap <= rate_k_expr * t_var^q` under `param_assumptions`,
        /// `t_var > 0`, and `t_var <= t_upper`.
        squeeze_cert: ProofCert,
    },
}

/// A piecewise sharp parametric theorem covering a global parameter domain across regimes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PiecewiseSharpTheorem {
    /// Global symbolic parameter names shared by all regimes.
    pub params: Vec<String>,
    /// Global domain constraints on `params`.
    pub global_param_assumptions: Vec<Relation>,
    /// Regime-specific sharp parametric theorems.
    pub regimes: Vec<SharpParametricTheorem>,
    /// Human-readable description of the regime partition.
    pub coverage_note: String,
    /// Optional split expression for an exhaustive two-regime partition.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub split_expr: Option<Expr>,
    /// Optional threshold expression paired with `split_expr`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub split_threshold: Option<Expr>,
}

/// Formal certificate describing how regimes partition a global parameter domain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PartitionCert {
    /// A single regime covers the entire global parameter domain without extra parameter constraints.
    SingleRegime,
    /// Two regimes form an exhaustive partition at `split_expr` versus `split_threshold`.
    ExhaustiveBinarySplit {
        /// Split expression in `params` only (total polynomial).
        split_expr: Expr,
        /// Threshold expression in `params` only (total polynomial).
        split_threshold: Expr,
    },
    /// Three or more (`K >= 3`) regimes form an exhaustive ordered threshold chain
    /// `(-inf, tau_1]`, `[tau_1, tau_2]`, ..., `[tau_{K-1}, +inf)` (allowing strict or non-strict
    /// exhaustive boundary pairs) for `phase_expr` across ordered `thresholds`.
    ExhaustiveChainSplit {
        /// Common phase expression `g(p)` in `params` only (total polynomial).
        phase_expr: Expr,
        /// Ordered threshold expressions `[tau_1(p), ..., tau_{K-1}(p)]` in `params` only
        /// (length `K - 1 >= 2`, each a total polynomial).
        thresholds: Vec<Expr>,
        /// Pure-L0 proofs that `thresholds[i] <= thresholds[i + 1]` (or `<`) under
        /// `global_param_assumptions` alone (length `K - 2 >= 1`).
        ordering_certs: Vec<ProofCert>,
    },
}

/// A piecewise sharp parametric theorem paired with an explicit `PartitionCert`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PartitionedPiecewiseSharpTheorem {
    /// Global symbolic parameter names shared by all regimes.
    pub params: Vec<String>,
    /// Global domain constraints on `params`.
    pub global_param_assumptions: Vec<Relation>,
    /// Regime-specific sharp parametric theorems.
    pub regimes: Vec<SharpParametricTheorem>,
    /// Human-readable description of the regime partition.
    pub coverage_note: String,
    /// Formal partition certificate (`SingleRegime`, `ExhaustiveBinarySplit`, or `ExhaustiveChainSplit`).
    pub partition: PartitionCert,
}

/// Classification of a verified sharpness certificate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SharpnessKind {
    /// Equality is attained at a feasible symbolic witness.
    Attained,
    /// The bound gap approaches zero along a feasible symbolic boundary curve.
    BoundaryLimit,
}

/// Verified verdict returned by `verify_sharp_parametric`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SharpParametricVerdict {
    /// Formal evidence level (always `EvidenceLevel::Proved` on success).
    pub evidence: EvidenceLevel,
    /// Sharpness certificate classification.
    pub sharpness_kind: SharpnessKind,
    /// Number of verified state feasibility obligations.
    pub feasibility_checks: usize,
    /// Total L0 certificate steps replayed across all proof obligations.
    pub total_steps: usize,
}

/// Verified parameter-domain coverage classification for a piecewise theorem.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PiecewiseCoverage {
    /// A single regime covers the entire global parameter domain.
    SingleRegime,
    /// Two regimes form an exhaustive partition at `split_expr` versus `split_threshold`.
    ExhaustiveBinarySplit,
    /// Three or more regimes form an exhaustive ordered threshold chain partition.
    ExhaustiveChainSplit,
}

/// Verified verdict returned by `verify_piecewise_sharp` and `verify_partitioned_piecewise_sharp`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PiecewiseVerdict {
    /// Formal evidence level (always `EvidenceLevel::Proved` on success).
    pub evidence: EvidenceLevel,
    /// Verified regime coverage classification.
    pub coverage: PiecewiseCoverage,
    /// Verified verdicts for each regime in order.
    pub regime_verdicts: Vec<SharpParametricVerdict>,
    /// Total L0 certificate steps replayed across all regimes and partition ordering proofs.
    pub total_steps: usize,
}

/// Errors returned during sharp parametric theorem verification.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum SharpParamError {
    #[error("invalid or duplicate parameter name '{0}'")]
    InvalidParam(String),
    #[error("invalid or duplicate state variable name '{0}'")]
    InvalidStateVar(String),
    #[error("state variables must not be empty")]
    EmptyStateVars,
    #[error("variable '{0}' appears in more than one disjoint variable set")]
    OverlappingVariable(String),
    #[error("variable '{0}' is outside the allowed scope for {1}")]
    OutOfScopeVariable(String, &'static str),
    #[error("goal operator '{0}' is not valid for this sharpness certificate")]
    InvalidGoalOp(RelOp),
    #[error("transcendental expression is not supported in {0}")]
    UnsupportedTranscendental(&'static str),
    #[error("witness or curve map keys do not match state variables: {0}")]
    WitnessKeyMismatch(String),
    #[error("unused state variable '{0}' has a non-total witness expression")]
    NonTotalUnusedWitness(String),
    #[error("auxiliary assumption {0} must reference at least one auxiliary variable")]
    AuxAssumptionWithoutAuxVar(usize),
    #[error("auxiliary witness map keys do not match auxiliary variables: {0}")]
    AuxWitnessKeyMismatch(String),
    #[error("auxiliary variable '{0}' has a non-total witness expression")]
    NonTotalAuxWitness(String),
    #[error(
        "auxiliary feasibility certificate count {actual} does not match auxiliary assumption count {expected}"
    )]
    AuxFeasibilityCertCountMismatch { expected: usize, actual: usize },
    #[error("auxiliary feasibility proof failed for auxiliary assumption {index}: {source}")]
    AuxFeasibilityProofFailed {
        index: usize,
        #[source]
        source: VerifyError,
    },
    #[error(
        "feasibility certificate count {actual} does not match state assumption count {expected}"
    )]
    FeasibilityCertCountMismatch { expected: usize, actual: usize },
    #[error("invalid approach parameter name '{0}'")]
    InvalidApproachVar(String),
    #[error("boundary curve upper bound t_upper must be strictly positive, got {0}")]
    NonPositiveTUpper(String),
    #[error("boundary squeeze exponent rate_power_q must be at least 1")]
    NonPositiveRatePower,
    #[error("universal bound proof failed: {0}")]
    BoundProofFailed(#[source] VerifyError),
    #[error("feasibility proof failed for state assumption {index}: {source}")]
    FeasibilityProofFailed {
        index: usize,
        #[source]
        source: VerifyError,
    },
    #[error("equality attainment proof failed: {0}")]
    EqualityProofFailed(#[source] VerifyError),
    #[error("rate positivity proof failed: {0}")]
    RatePosProofFailed(#[source] VerifyError),
    #[error("boundary squeeze proof failed: {0}")]
    SqueezeProofFailed(#[source] VerifyError),
    #[error("piecewise theorem must contain at least one regime")]
    EmptyRegimes,
    #[error("regime {0} parameter list does not match global parameters")]
    RegimeParamMismatch(usize),
    #[error("regime {index} does not share the same optimization problem as regime 0: {reason}")]
    RegimeProblemMismatch { index: usize, reason: String },
    #[error("split specification is incomplete: provide both split_expr and split_threshold")]
    IncompleteSplitSpecification,
    #[error("multi-regime theorem requires split_expr and split_threshold for exhaustive coverage")]
    MissingSplitSpecification,
    #[error("invalid split expression or threshold: {0}")]
    InvalidSplitExpr(String),
    #[error("piecewise regime coverage gap: {0}")]
    RegimeCoverageGap(String),
    #[error(
        "threshold ordering certificate count {actual} does not match expected count {expected}"
    )]
    OrderingCertCountMismatch { expected: usize, actual: usize },
    #[error("threshold ordering proof failed at boundary {index}: {source}")]
    ThresholdOrderingProofFailed {
        index: usize,
        #[source]
        source: VerifyError,
    },
    #[error("polynomial check failed in piecewise verification: {0}")]
    Poly(#[from] PolyError),
    #[error("regime {index} verification failed: {source}")]
    RegimeFailed {
        index: usize,
        #[source]
        source: Box<SharpParamError>,
    },
}

fn collect_unique_names(
    names: &[String],
    make_err: impl Fn(String) -> SharpParamError,
) -> Result<BTreeSet<String>, SharpParamError> {
    let mut set = BTreeSet::new();
    for name in names {
        if name.is_empty() || !set.insert(name.clone()) {
            return Err(make_err(name.clone()));
        }
    }
    Ok(set)
}

fn check_expr_scope(
    expr: &Expr,
    allowed: &BTreeSet<String>,
    context: &'static str,
) -> Result<(), SharpParamError> {
    if expr.has_transcendental() {
        return Err(SharpParamError::UnsupportedTranscendental(context));
    }
    for v in expr.free_vars() {
        if !allowed.contains(&v) {
            return Err(SharpParamError::OutOfScopeVariable(v, context));
        }
    }
    Ok(())
}

fn check_relation_scope(
    rel: &Relation,
    allowed: &BTreeSet<String>,
    context: &'static str,
) -> Result<(), SharpParamError> {
    check_expr_scope(&rel.lhs, allowed, context)?;
    check_expr_scope(&rel.rhs, allowed, context)
}

fn substitute_relation(rel: &Relation, map: &BTreeMap<String, Expr>) -> Relation {
    Relation {
        lhs: rel.lhs.substitute(map),
        op: rel.op,
        rhs: rel.rhs.substitute(map),
    }
}

/// Return `true` when `expr` is guaranteed to be total and finite on all real inputs.
///
/// Rejects variable or zero denominators, radicals, transcendental functions,
/// negative or fractional exponents, and symbolic exponents (for example, `0^a`).
fn is_total_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Num(_) | Expr::Var(_) => true,
        Expr::Neg(a) => is_total_expr(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => is_total_expr(a) && is_total_expr(b),
        Expr::Div(a, b) => {
            is_total_expr(a)
                && b.free_vars().is_empty()
                && b.eval_rational(&BTreeMap::new())
                    .is_ok_and(|r| !r.is_zero())
        }
        Expr::Pow(base, exp) => {
            is_total_expr(base)
                && exp.free_vars().is_empty()
                && exp
                    .eval_rational(&BTreeMap::new())
                    .is_ok_and(|r| r.is_integer() && !r.is_negative())
        }
        Expr::Call(name, args) => name == "abs" && args.len() == 1 && is_total_expr(&args[0]),
    }
}

fn check_exact_map_keys(
    map: &BTreeMap<String, Expr>,
    expected_vars: &BTreeSet<String>,
    allowed_rhs_vars: &BTreeSet<String>,
    used_state_vars: &BTreeSet<String>,
    context: &'static str,
) -> Result<(), SharpParamError> {
    for v in expected_vars {
        if !map.contains_key(v) {
            return Err(SharpParamError::WitnessKeyMismatch(format!(
                "missing state variable '{v}'"
            )));
        }
    }
    for (k, expr) in map {
        if !expected_vars.contains(k) {
            return Err(SharpParamError::WitnessKeyMismatch(format!(
                "unexpected variable '{k}'"
            )));
        }
        check_expr_scope(expr, allowed_rhs_vars, context)?;
        if !used_state_vars.contains(k) && !is_total_expr(expr) {
            return Err(SharpParamError::NonTotalUnusedWitness(k.clone()));
        }
    }
    Ok(())
}

/// Replay and verify a sharp parametric inequality theorem in the minimal L0 kernel.
///
/// Returns `Ok(SharpParametricVerdict)` only when variable hygiene, the universal bound
/// certificate, all substituted feasibility certificates, and the sharpness certificate
/// (equality attainment or boundary squeeze) succeed under `verify_proof`.
pub fn verify_sharp_parametric(
    thm: &SharpParametricTheorem,
    limits: PolyLimits,
) -> Result<SharpParametricVerdict, SharpParamError> {
    let param_set = collect_unique_names(&thm.params, SharpParamError::InvalidParam)?;
    if thm.vars.is_empty() {
        return Err(SharpParamError::EmptyStateVars);
    }
    let var_set = collect_unique_names(&thm.vars, SharpParamError::InvalidStateVar)?;

    for v in &var_set {
        if param_set.contains(v) {
            return Err(SharpParamError::OverlappingVariable(v.clone()));
        }
    }

    let mut all_vars_set = param_set.clone();
    all_vars_set.extend(var_set.iter().cloned());

    for rel in &thm.param_assumptions {
        check_relation_scope(rel, &param_set, "param_assumptions")?;
    }
    let mut used_state_vars = BTreeSet::new();
    for rel in &thm.state_assumptions {
        check_relation_scope(rel, &all_vars_set, "state_assumptions")?;
        for v in rel.lhs.free_vars().into_iter().chain(rel.rhs.free_vars()) {
            if var_set.contains(&v) {
                used_state_vars.insert(v);
            }
        }
    }
    check_relation_scope(&thm.goal, &all_vars_set, "goal")?;
    for v in thm
        .goal
        .lhs
        .free_vars()
        .into_iter()
        .chain(thm.goal.rhs.free_vars())
    {
        if var_set.contains(&v) {
            used_state_vars.insert(v);
        }
    }

    match (&thm.sharpness, thm.goal.op) {
        (SharpnessCert::Attained { .. }, RelOp::Ge | RelOp::Le)
        | (SharpnessCert::BoundaryLimit { .. }, RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt) => {}
        _ => return Err(SharpParamError::InvalidGoalOp(thm.goal.op)),
    }

    // 1. Verify the universal bound over all parameters and state variables.
    let mut bound_variables = thm.params.clone();
    bound_variables.extend(thm.vars.iter().cloned());
    let mut bound_assumptions = thm.param_assumptions.clone();
    bound_assumptions.extend(thm.state_assumptions.iter().cloned());
    let bound_problem = Problem {
        variables: bound_variables,
        assumptions: bound_assumptions,
        goal: thm.goal.clone(),
    };
    verify_proof(&bound_problem, &thm.bound_cert, limits)
        .map_err(SharpParamError::BoundProofFailed)?;
    let mut total_steps = thm.bound_cert.step_count();

    // 2. Verify sharpness according to the certificate variant.
    match &thm.sharpness {
        SharpnessCert::Attained {
            witness_map,
            aux_vars,
            aux_assumptions,
            aux_witness_map,
            aux_feasibility_certs,
            feasibility_certs,
            equality_cert,
        } => {
            let aux_set = collect_unique_names(aux_vars, SharpParamError::InvalidStateVar)?;
            for a in &aux_set {
                if all_vars_set.contains(a) {
                    return Err(SharpParamError::OverlappingVariable(a.clone()));
                }
            }
            let mut witness_scope = param_set.clone();
            witness_scope.extend(aux_set.iter().cloned());

            for (idx, rel) in aux_assumptions.iter().enumerate() {
                check_relation_scope(rel, &witness_scope, "aux_assumptions")?;
                let mentions_aux = rel
                    .lhs
                    .free_vars()
                    .into_iter()
                    .chain(rel.rhs.free_vars())
                    .any(|v| aux_set.contains(&v));
                if !mentions_aux {
                    return Err(SharpParamError::AuxAssumptionWithoutAuxVar(idx));
                }
            }

            if aux_feasibility_certs.len() != aux_assumptions.len() {
                return Err(SharpParamError::AuxFeasibilityCertCountMismatch {
                    expected: aux_assumptions.len(),
                    actual: aux_feasibility_certs.len(),
                });
            }

            if !aux_assumptions.is_empty() {
                for a in &aux_set {
                    if !aux_witness_map.contains_key(a) {
                        return Err(SharpParamError::AuxWitnessKeyMismatch(format!(
                            "missing auxiliary variable '{a}'"
                        )));
                    }
                }
                for (k, expr) in aux_witness_map {
                    if !aux_set.contains(k) {
                        return Err(SharpParamError::AuxWitnessKeyMismatch(format!(
                            "unexpected auxiliary variable '{k}'"
                        )));
                    }
                    check_expr_scope(expr, &param_set, "aux_witness_map")?;
                    if !is_total_expr(expr) {
                        return Err(SharpParamError::NonTotalAuxWitness(k.clone()));
                    }
                }

                for (index, (aux_rel, cert)) in aux_assumptions
                    .iter()
                    .zip(aux_feasibility_certs.iter())
                    .enumerate()
                {
                    let aux_problem = Problem {
                        variables: thm.params.clone(),
                        assumptions: thm.param_assumptions.clone(),
                        goal: substitute_relation(aux_rel, aux_witness_map),
                    };
                    verify_proof(&aux_problem, cert, limits).map_err(|source| {
                        SharpParamError::AuxFeasibilityProofFailed { index, source }
                    })?;
                    total_steps = total_steps.saturating_add(cert.step_count());
                }
            }

            check_exact_map_keys(
                witness_map,
                &var_set,
                &witness_scope,
                &used_state_vars,
                "witness_map",
            )?;

            if feasibility_certs.len() != thm.state_assumptions.len() {
                return Err(SharpParamError::FeasibilityCertCountMismatch {
                    expected: thm.state_assumptions.len(),
                    actual: feasibility_certs.len(),
                });
            }

            let mut local_variables = thm.params.clone();
            local_variables.extend(aux_vars.iter().cloned());
            let mut local_assumptions = thm.param_assumptions.clone();
            local_assumptions.extend(aux_assumptions.iter().cloned());

            for (index, (state_rel, cert)) in thm
                .state_assumptions
                .iter()
                .zip(feasibility_certs.iter())
                .enumerate()
            {
                let feas_problem = Problem {
                    variables: local_variables.clone(),
                    assumptions: local_assumptions.clone(),
                    goal: substitute_relation(state_rel, witness_map),
                };
                verify_proof(&feas_problem, cert, limits)
                    .map_err(|source| SharpParamError::FeasibilityProofFailed { index, source })?;
                total_steps = total_steps.saturating_add(cert.step_count());
            }

            let eq_goal = Relation {
                lhs: Expr::mk_sub(
                    thm.goal.lhs.substitute(witness_map),
                    thm.goal.rhs.substitute(witness_map),
                ),
                op: RelOp::Eq,
                rhs: Expr::int(0),
            };
            let eq_problem = Problem {
                variables: local_variables,
                assumptions: local_assumptions,
                goal: eq_goal,
            };
            verify_proof(&eq_problem, equality_cert, limits)
                .map_err(SharpParamError::EqualityProofFailed)?;
            total_steps = total_steps.saturating_add(equality_cert.step_count());

            Ok(SharpParametricVerdict {
                evidence: EvidenceLevel::Proved,
                sharpness_kind: SharpnessKind::Attained,
                feasibility_checks: feasibility_certs.len(),
                total_steps,
            })
        }
        SharpnessCert::BoundaryLimit {
            curve_map,
            t_var,
            t_upper,
            feasibility_certs,
            rate_k_expr,
            rate_power_q,
            k_pos_cert,
            squeeze_cert,
        } => {
            if *rate_power_q < 1 {
                return Err(SharpParamError::NonPositiveRatePower);
            }
            if !t_upper.is_positive() {
                return Err(SharpParamError::NonPositiveTUpper(t_upper.to_string()));
            }
            if t_var.is_empty() {
                return Err(SharpParamError::InvalidApproachVar(t_var.clone()));
            }
            if all_vars_set.contains(t_var) {
                return Err(SharpParamError::OverlappingVariable(t_var.clone()));
            }

            let mut curve_scope = param_set.clone();
            curve_scope.insert(t_var.clone());

            check_exact_map_keys(
                curve_map,
                &var_set,
                &curve_scope,
                &used_state_vars,
                "curve_map",
            )?;
            check_expr_scope(rate_k_expr, &param_set, "rate_k_expr")?;

            if feasibility_certs.len() != thm.state_assumptions.len() {
                return Err(SharpParamError::FeasibilityCertCountMismatch {
                    expected: thm.state_assumptions.len(),
                    actual: feasibility_certs.len(),
                });
            }

            // Verify rate_k_expr > 0 under param_assumptions only.
            let k_problem = Problem {
                variables: thm.params.clone(),
                assumptions: thm.param_assumptions.clone(),
                goal: Relation {
                    lhs: rate_k_expr.clone(),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            };
            verify_proof(&k_problem, k_pos_cert, limits)
                .map_err(SharpParamError::RatePosProofFailed)?;
            total_steps = total_steps.saturating_add(k_pos_cert.step_count());

            // Build curve verification context: param_assumptions + (t_var > 0) + (t_var <= t_upper).
            let mut curve_variables = thm.params.clone();
            curve_variables.push(t_var.clone());
            let mut curve_assumptions = thm.param_assumptions.clone();
            curve_assumptions.push(Relation {
                lhs: Expr::var(t_var),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            });
            curve_assumptions.push(Relation {
                lhs: Expr::var(t_var),
                op: RelOp::Le,
                rhs: Expr::Num(t_upper.clone()),
            });

            for (index, (state_rel, cert)) in thm
                .state_assumptions
                .iter()
                .zip(feasibility_certs.iter())
                .enumerate()
            {
                let feas_problem = Problem {
                    variables: curve_variables.clone(),
                    assumptions: curve_assumptions.clone(),
                    goal: substitute_relation(state_rel, curve_map),
                };
                verify_proof(&feas_problem, cert, limits)
                    .map_err(|source| SharpParamError::FeasibilityProofFailed { index, source })?;
                total_steps = total_steps.saturating_add(cert.step_count());
            }

            // Construct non-negative gap along curve and verify gap <= rate_k_expr * t_var^q.
            let lhs_sub = thm.goal.lhs.substitute(curve_map);
            let rhs_sub = thm.goal.rhs.substitute(curve_map);
            let gap = match thm.goal.op {
                RelOp::Ge | RelOp::Gt => Expr::mk_sub(lhs_sub, rhs_sub),
                RelOp::Le | RelOp::Lt => Expr::mk_sub(rhs_sub, lhs_sub),
                RelOp::Eq | RelOp::Ne => return Err(SharpParamError::InvalidGoalOp(thm.goal.op)),
            };
            let t_power = if *rate_power_q == 1 {
                Expr::var(t_var)
            } else {
                Expr::mk_pow(Expr::var(t_var), Expr::int(i64::from(*rate_power_q)))
            };
            let squeeze_goal = Relation {
                lhs: gap,
                op: RelOp::Le,
                rhs: Expr::mk_mul(rate_k_expr.clone(), t_power),
            };
            let squeeze_problem = Problem {
                variables: curve_variables,
                assumptions: curve_assumptions,
                goal: squeeze_goal,
            };
            verify_proof(&squeeze_problem, squeeze_cert, limits)
                .map_err(SharpParamError::SqueezeProofFailed)?;
            total_steps = total_steps.saturating_add(squeeze_cert.step_count());

            Ok(SharpParametricVerdict {
                evidence: EvidenceLevel::Proved,
                sharpness_kind: SharpnessKind::BoundaryLimit,
                feasibility_checks: feasibility_certs.len(),
                total_steps,
            })
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HalfLine {
    Lt,
    Le,
    Gt,
    Ge,
}

fn check_total_poly(
    expr: &Expr,
    param_set: &BTreeSet<String>,
    limits: PolyLimits,
    label: &'static str,
) -> Result<Poly, SharpParamError> {
    if expr.has_transcendental()
        || expr.has_abs()
        || expr.has_radicals()
        || !expr.denominators().is_empty()
    {
        return Err(SharpParamError::InvalidSplitExpr(format!(
            "{label} must be a total polynomial"
        )));
    }
    check_expr_scope(expr, param_set, label)?;
    Ok(Poly::from_expr(expr, limits)?)
}

fn is_positive_multiple(a: &Poly, b: &Poly) -> bool {
    if a.is_zero() || b.is_zero() || a.terms().len() != b.terms().len() {
        return false;
    }
    let Some((m0, c0)) = a.terms().iter().next() else {
        return false;
    };
    let Some(d0) = b.terms().get(m0) else {
        return false;
    };
    if d0.is_zero() {
        return false;
    }
    let ratio = c0 / d0;
    if !ratio.is_positive() {
        return false;
    }
    for (m, c) in a.terms() {
        let Some(d) = b.terms().get(m) else {
            return false;
        };
        if *c != &ratio * d {
            return false;
        }
    }
    true
}

fn poly_diff_of_relation(rel: &Relation, limits: PolyLimits) -> Option<Poly> {
    if rel.lhs.has_transcendental()
        || rel.rhs.has_transcendental()
        || rel.lhs.has_abs()
        || rel.rhs.has_abs()
        || rel.lhs.has_radicals()
        || rel.rhs.has_radicals()
        || !rel.lhs.denominators().is_empty()
        || !rel.rhs.denominators().is_empty()
    {
        return None;
    }
    let l = Poly::from_expr(&rel.lhs, limits).ok()?;
    let r = Poly::from_expr(&rel.rhs, limits).ok()?;
    l.sub(&r, limits).ok()
}

fn normalized_poly_rel(rel: &Relation, limits: PolyLimits) -> Option<(RelOp, Poly)> {
    let diff = poly_diff_of_relation(rel, limits)?;
    Some(match rel.op {
        RelOp::Eq => (RelOp::Eq, diff),
        RelOp::Ne => (RelOp::Ne, diff),
        RelOp::Ge => (RelOp::Ge, diff),
        RelOp::Gt => (RelOp::Gt, diff),
        RelOp::Le => (RelOp::Ge, diff.neg()),
        RelOp::Lt => (RelOp::Gt, diff.neg()),
    })
}

fn relations_equivalent(a: &Relation, b: &Relation, limits: PolyLimits) -> bool {
    if a == b {
        return true;
    }
    let (Some((op_a, poly_a)), Some((op_b, poly_b))) = (
        normalized_poly_rel(a, limits),
        normalized_poly_rel(b, limits),
    ) else {
        return false;
    };
    if op_a != op_b {
        return false;
    }
    match op_a {
        RelOp::Eq | RelOp::Ne => {
            (poly_a.is_zero() && poly_b.is_zero())
                || is_positive_multiple(&poly_a, &poly_b)
                || is_positive_multiple(&poly_a, &poly_b.neg())
        }
        RelOp::Ge | RelOp::Gt => is_positive_multiple(&poly_a, &poly_b),
        RelOp::Le | RelOp::Lt => false,
    }
}

fn classify_split_relation(
    rel: &Relation,
    diff_poly: &Poly,
    limits: PolyLimits,
) -> Option<HalfLine> {
    let rel_diff = poly_diff_of_relation(rel, limits)?;
    if is_positive_multiple(&rel_diff, diff_poly) {
        match rel.op {
            RelOp::Lt => Some(HalfLine::Lt),
            RelOp::Le => Some(HalfLine::Le),
            RelOp::Gt => Some(HalfLine::Gt),
            RelOp::Ge => Some(HalfLine::Ge),
            RelOp::Eq | RelOp::Ne => None,
        }
    } else if is_positive_multiple(&rel_diff, &diff_poly.neg()) {
        match rel.op {
            RelOp::Gt => Some(HalfLine::Lt),
            RelOp::Ge => Some(HalfLine::Le),
            RelOp::Lt => Some(HalfLine::Gt),
            RelOp::Le => Some(HalfLine::Ge),
            RelOp::Eq | RelOp::Ne => None,
        }
    } else {
        None
    }
}

fn is_exhaustive_pair(a: HalfLine, b: HalfLine) -> bool {
    matches!(
        (a, b),
        (HalfLine::Lt, HalfLine::Ge)
            | (HalfLine::Ge, HalfLine::Lt)
            | (HalfLine::Le, HalfLine::Gt)
            | (HalfLine::Gt, HalfLine::Le)
            | (HalfLine::Le, HalfLine::Ge)
            | (HalfLine::Ge, HalfLine::Le)
    )
}

fn match_interior_chain_pair(
    first: &Relation,
    second: &Relation,
    lower_diff: &Poly,
    upper_diff: &Poly,
    limits: PolyLimits,
) -> Option<(HalfLine, HalfLine)> {
    let lo = classify_split_relation(first, lower_diff, limits)?;
    let hi = classify_split_relation(second, upper_diff, limits)?;
    if matches!(lo, HalfLine::Gt | HalfLine::Ge) && matches!(hi, HalfLine::Lt | HalfLine::Le) {
        Some((lo, hi))
    } else {
        None
    }
}

fn verify_piecewise_core(
    params: &[String],
    global_param_assumptions: &[Relation],
    regimes: &[SharpParametricTheorem],
    partition: &PartitionCert,
    limits: PolyLimits,
) -> Result<PiecewiseVerdict, SharpParamError> {
    let global_param_set = collect_unique_names(params, SharpParamError::InvalidParam)?;
    for rel in global_param_assumptions {
        check_relation_scope(rel, &global_param_set, "global_param_assumptions")?;
    }
    if regimes.is_empty() {
        return Err(SharpParamError::EmptyRegimes);
    }

    for (idx, regime) in regimes.iter().enumerate() {
        let regime_param_set = collect_unique_names(&regime.params, SharpParamError::InvalidParam)?;
        if regime_param_set != global_param_set {
            return Err(SharpParamError::RegimeParamMismatch(idx));
        }
    }

    // Verify all regimes partition the same underlying optimization problem
    // (same state variables, state assumptions, goal operator, and objective side).
    let ref_regime = &regimes[0];
    let ref_var_set = collect_unique_names(&ref_regime.vars, SharpParamError::InvalidStateVar)?;
    for (idx, regime) in regimes.iter().enumerate().skip(1) {
        let var_set = collect_unique_names(&regime.vars, SharpParamError::InvalidStateVar)?;
        if var_set != ref_var_set {
            return Err(SharpParamError::RegimeProblemMismatch {
                index: idx,
                reason: "state variables differ from regime 0".to_string(),
            });
        }
        let same_state_assumptions = regime.state_assumptions.len()
            == ref_regime.state_assumptions.len()
            && regime.state_assumptions.iter().all(|rel| {
                ref_regime
                    .state_assumptions
                    .iter()
                    .any(|r0| relations_equivalent(rel, r0, limits))
            })
            && ref_regime.state_assumptions.iter().all(|r0| {
                regime
                    .state_assumptions
                    .iter()
                    .any(|rel| relations_equivalent(r0, rel, limits))
            });
        if !same_state_assumptions {
            return Err(SharpParamError::RegimeProblemMismatch {
                index: idx,
                reason: "state assumptions differ from regime 0".to_string(),
            });
        }
        if regime.goal.op != ref_regime.goal.op {
            return Err(SharpParamError::RegimeProblemMismatch {
                index: idx,
                reason: format!(
                    "goal operator '{}' differs from regime 0 operator '{}'",
                    regime.goal.op, ref_regime.goal.op
                ),
            });
        }
        match ref_regime.goal.op {
            RelOp::Ge | RelOp::Gt => {
                check_expr_scope(&ref_regime.goal.rhs, &global_param_set, "goal.rhs")?;
                check_expr_scope(&regime.goal.rhs, &global_param_set, "goal.rhs")?;
                if regime.goal.lhs != ref_regime.goal.lhs {
                    return Err(SharpParamError::RegimeProblemMismatch {
                        index: idx,
                        reason: "goal left-hand side differs from regime 0".to_string(),
                    });
                }
            }
            RelOp::Le | RelOp::Lt => {
                let ref_rhs_param_only = ref_regime
                    .goal
                    .rhs
                    .free_vars()
                    .iter()
                    .all(|v| global_param_set.contains(v));
                let cur_rhs_param_only = regime
                    .goal
                    .rhs
                    .free_vars()
                    .iter()
                    .all(|v| global_param_set.contains(v));
                let ref_lhs_param_only = ref_regime
                    .goal
                    .lhs
                    .free_vars()
                    .iter()
                    .all(|v| global_param_set.contains(v));
                let cur_lhs_param_only = regime
                    .goal
                    .lhs
                    .free_vars()
                    .iter()
                    .all(|v| global_param_set.contains(v));
                if ref_rhs_param_only && cur_rhs_param_only {
                    if regime.goal.lhs != ref_regime.goal.lhs {
                        return Err(SharpParamError::RegimeProblemMismatch {
                            index: idx,
                            reason: "goal left-hand side differs from regime 0".to_string(),
                        });
                    }
                } else if ref_lhs_param_only && cur_lhs_param_only {
                    if regime.goal.rhs != ref_regime.goal.rhs {
                        return Err(SharpParamError::RegimeProblemMismatch {
                            index: idx,
                            reason: "goal right-hand side differs from regime 0".to_string(),
                        });
                    }
                } else {
                    return Err(SharpParamError::RegimeProblemMismatch {
                        index: idx,
                        reason: "upper-bound goal must share the same parameter-only bound side across regimes".to_string(),
                    });
                }
            }
            RelOp::Eq | RelOp::Ne => {
                return Err(SharpParamError::InvalidGoalOp(ref_regime.goal.op));
            }
        }
    }

    let (coverage, partition_steps) = match partition {
        PartitionCert::SingleRegime => {
            if regimes.len() != 1 {
                return Err(SharpParamError::MissingSplitSpecification);
            }
            let extra_count = regimes[0]
                .param_assumptions
                .iter()
                .filter(|rel| {
                    !global_param_assumptions
                        .iter()
                        .any(|g| relations_equivalent(rel, g, limits))
                })
                .count();
            if extra_count > 0 {
                return Err(SharpParamError::RegimeCoverageGap(
                    "single regime introduces extra parameter assumptions not in global domain"
                        .to_string(),
                ));
            }
            (PiecewiseCoverage::SingleRegime, 0usize)
        }
        PartitionCert::ExhaustiveBinarySplit {
            split_expr,
            split_threshold,
        } => {
            if regimes.len() != 2 {
                return Err(SharpParamError::RegimeCoverageGap(format!(
                    "binary split requires exactly 2 regimes, found {}",
                    regimes.len()
                )));
            }
            let lhs_poly = check_total_poly(split_expr, &global_param_set, limits, "split_expr")?;
            let rhs_poly = check_total_poly(
                split_threshold,
                &global_param_set,
                limits,
                "split_threshold",
            )?;
            let diff_poly = lhs_poly.sub(&rhs_poly, limits)?;
            if diff_poly.is_zero() {
                return Err(SharpParamError::InvalidSplitExpr(
                    "split_expr and split_threshold are identically equal".to_string(),
                ));
            }

            let mut sides = Vec::with_capacity(2);
            for (idx, regime) in regimes.iter().enumerate() {
                let extra: Vec<&Relation> = regime
                    .param_assumptions
                    .iter()
                    .filter(|rel| {
                        !global_param_assumptions
                            .iter()
                            .any(|g| relations_equivalent(rel, g, limits))
                    })
                    .collect();
                if extra.len() != 1 {
                    return Err(SharpParamError::RegimeCoverageGap(format!(
                        "regime {idx} must add exactly 1 split assumption beyond global assumptions, found {}",
                        extra.len()
                    )));
                }
                let side =
                    classify_split_relation(extra[0], &diff_poly, limits).ok_or_else(|| {
                        SharpParamError::RegimeCoverageGap(format!(
                            "regime {idx} split assumption '{}' does not match {} vs {}",
                            extra[0], split_expr, split_threshold
                        ))
                    })?;
                sides.push(side);
            }

            if !is_exhaustive_pair(sides[0], sides[1]) {
                return Err(SharpParamError::RegimeCoverageGap(format!(
                    "regime split pair ({:?}, {:?}) does not exhaust the parameter domain",
                    sides[0], sides[1]
                )));
            }
            (PiecewiseCoverage::ExhaustiveBinarySplit, 0usize)
        }
        PartitionCert::ExhaustiveChainSplit {
            phase_expr,
            thresholds,
            ordering_certs,
        } => {
            let k = regimes.len();
            if k < 3 {
                return Err(SharpParamError::RegimeCoverageGap(format!(
                    "chain split requires at least 3 regimes, found {k}"
                )));
            }
            if thresholds.len() != k - 1 {
                return Err(SharpParamError::RegimeCoverageGap(format!(
                    "chain split with {k} regimes requires {} thresholds, found {}",
                    k - 1,
                    thresholds.len()
                )));
            }
            if ordering_certs.len() != k - 2 {
                return Err(SharpParamError::OrderingCertCountMismatch {
                    expected: k - 2,
                    actual: ordering_certs.len(),
                });
            }

            let phase_poly = check_total_poly(phase_expr, &global_param_set, limits, "phase_expr")?;
            let mut threshold_polys = Vec::with_capacity(thresholds.len());
            let mut diff_polys = Vec::with_capacity(thresholds.len());
            for (t_idx, tau) in thresholds.iter().enumerate() {
                let tau_poly = check_total_poly(tau, &global_param_set, limits, "thresholds")?;
                let diff_poly = phase_poly.sub(&tau_poly, limits)?;
                if diff_poly.is_zero() {
                    return Err(SharpParamError::InvalidSplitExpr(format!(
                        "phase_expr and thresholds[{t_idx}] are identically equal"
                    )));
                }
                threshold_polys.push(tau_poly);
                diff_polys.push(diff_poly);
            }
            for i in 0..(k - 2) {
                if threshold_polys[i] == threshold_polys[i + 1] {
                    return Err(SharpParamError::InvalidSplitExpr(format!(
                        "adjacent thresholds {i} and {} are identically equal",
                        i + 1
                    )));
                }
            }

            // Independently replay every L0 ordering proof `thresholds[i] <= thresholds[i + 1]`
            // under `global_param_assumptions` alone.
            let mut ordering_steps = 0usize;
            for (idx, cert) in ordering_certs.iter().enumerate() {
                let order_problem = Problem {
                    variables: params.to_vec(),
                    assumptions: global_param_assumptions.to_vec(),
                    goal: Relation {
                        lhs: thresholds[idx].clone(),
                        op: RelOp::Le,
                        rhs: thresholds[idx + 1].clone(),
                    },
                };
                verify_proof(&order_problem, cert, limits).map_err(|source| {
                    SharpParamError::ThresholdOrderingProofFailed { index: idx, source }
                })?;
                ordering_steps = ordering_steps.saturating_add(cert.step_count());
            }

            // Verify exact regime boundary assumptions and exhaustive boundary pairs.
            let mut upper_bounds = Vec::with_capacity(k - 1);
            let mut lower_bounds = Vec::with_capacity(k - 1);
            for (idx, regime) in regimes.iter().enumerate() {
                let extra: Vec<&Relation> = regime
                    .param_assumptions
                    .iter()
                    .filter(|rel| {
                        !global_param_assumptions
                            .iter()
                            .any(|g| relations_equivalent(rel, g, limits))
                    })
                    .collect();
                if idx == 0 {
                    if extra.len() != 1 {
                        return Err(SharpParamError::RegimeCoverageGap(format!(
                            "chain regime 0 must add exactly 1 upper-bound assumption beyond global assumptions, found {}",
                            extra.len()
                        )));
                    }
                    let side = classify_split_relation(extra[0], &diff_polys[0], limits)
                        .filter(|s| matches!(s, HalfLine::Lt | HalfLine::Le))
                        .ok_or_else(|| {
                            SharpParamError::RegimeCoverageGap(format!(
                                "chain regime 0 assumption '{}' must bound {} <= {}",
                                extra[0], phase_expr, thresholds[0]
                            ))
                        })?;
                    upper_bounds.push(side);
                } else if idx == k - 1 {
                    if extra.len() != 1 {
                        return Err(SharpParamError::RegimeCoverageGap(format!(
                            "chain regime {idx} must add exactly 1 lower-bound assumption beyond global assumptions, found {}",
                            extra.len()
                        )));
                    }
                    let side = classify_split_relation(extra[0], &diff_polys[k - 2], limits)
                        .filter(|s| matches!(s, HalfLine::Gt | HalfLine::Ge))
                        .ok_or_else(|| {
                            SharpParamError::RegimeCoverageGap(format!(
                                "chain regime {idx} assumption '{}' must bound {} >= {}",
                                extra[0],
                                phase_expr,
                                thresholds[k - 2]
                            ))
                        })?;
                    lower_bounds.push(side);
                } else {
                    if extra.len() != 2 {
                        return Err(SharpParamError::RegimeCoverageGap(format!(
                            "interior chain regime {idx} must add exactly 2 boundary assumptions beyond global assumptions, found {}",
                            extra.len()
                        )));
                    }
                    let (lo, hi) = match_interior_chain_pair(
                        extra[0],
                        extra[1],
                        &diff_polys[idx - 1],
                        &diff_polys[idx],
                        limits,
                    )
                    .or_else(|| {
                        match_interior_chain_pair(
                            extra[1],
                            extra[0],
                            &diff_polys[idx - 1],
                            &diff_polys[idx],
                            limits,
                        )
                    })
                    .ok_or_else(|| {
                        SharpParamError::RegimeCoverageGap(format!(
                            "interior chain regime {idx} assumptions ('{}', '{}') do not match {} in [{}, {}]",
                            extra[0],
                            extra[1],
                            phase_expr,
                            thresholds[idx - 1],
                            thresholds[idx]
                        ))
                    })?;
                    lower_bounds.push(lo);
                    upper_bounds.push(hi);
                }
            }

            for j in 0..(k - 1) {
                if !is_exhaustive_pair(upper_bounds[j], lower_bounds[j]) {
                    return Err(SharpParamError::RegimeCoverageGap(format!(
                        "chain boundary {j} pair ({:?}, {:?}) at threshold {} does not exhaust the parameter domain",
                        upper_bounds[j], lower_bounds[j], thresholds[j]
                    )));
                }
            }
            (PiecewiseCoverage::ExhaustiveChainSplit, ordering_steps)
        }
    };

    let mut regime_verdicts = Vec::with_capacity(regimes.len());
    let mut total_steps = partition_steps;
    for (index, regime) in regimes.iter().enumerate() {
        let verdict = verify_sharp_parametric(regime, limits).map_err(|source| {
            SharpParamError::RegimeFailed {
                index,
                source: Box::new(source),
            }
        })?;
        total_steps = total_steps.saturating_add(verdict.total_steps);
        regime_verdicts.push(verdict);
    }

    Ok(PiecewiseVerdict {
        evidence: EvidenceLevel::Proved,
        coverage,
        regime_verdicts,
        total_steps,
    })
}

/// Replay and verify a piecewise sharp parametric theorem and its regime coverage.
///
/// For a single regime with no split specification, verifies that the regime adds no
/// extra parameter constraints beyond `global_param_assumptions`.
///
/// For two regimes with `split_expr` and `split_threshold`, verifies that both expressions
/// are total polynomials in `params` and that the two regimes add an exact exhaustive
/// half-line partition (`<` vs `>=`, `<=` vs `>`, or `<=` vs `>=`).
pub fn verify_piecewise_sharp(
    thm: &PiecewiseSharpTheorem,
    limits: PolyLimits,
) -> Result<PiecewiseVerdict, SharpParamError> {
    let partition = match (&thm.split_expr, &thm.split_threshold) {
        (Some(_), None) | (None, Some(_)) => {
            return Err(SharpParamError::IncompleteSplitSpecification);
        }
        (None, None) => PartitionCert::SingleRegime,
        (Some(split_expr), Some(split_threshold)) => PartitionCert::ExhaustiveBinarySplit {
            split_expr: split_expr.clone(),
            split_threshold: split_threshold.clone(),
        },
    };
    verify_piecewise_core(
        &thm.params,
        &thm.global_param_assumptions,
        &thm.regimes,
        &partition,
        limits,
    )
}

/// Replay and verify a `PiecewiseSharpTheorem` using an explicit `PartitionCert`.
///
/// Supports `SingleRegime`, `ExhaustiveBinarySplit`, and multi-phase (`K >= 3`)
/// `ExhaustiveChainSplit` partitions. Rejects conflicting `split_expr` or
/// `split_threshold` fields on `thm`.
pub fn verify_piecewise_sharp_with_partition(
    thm: &PiecewiseSharpTheorem,
    partition: &PartitionCert,
    limits: PolyLimits,
) -> Result<PiecewiseVerdict, SharpParamError> {
    match partition {
        PartitionCert::SingleRegime | PartitionCert::ExhaustiveChainSplit { .. } => {
            if thm.split_expr.is_some() || thm.split_threshold.is_some() {
                return Err(SharpParamError::InvalidSplitExpr(
                    "split_expr and split_threshold must be None for SingleRegime or ExhaustiveChainSplit"
                        .to_string(),
                ));
            }
        }
        PartitionCert::ExhaustiveBinarySplit {
            split_expr,
            split_threshold,
        } => {
            if let Some(se) = &thm.split_expr
                && se != split_expr
            {
                return Err(SharpParamError::InvalidSplitExpr(
                    "split_expr conflicts with PartitionCert::ExhaustiveBinarySplit".to_string(),
                ));
            }
            if let Some(st) = &thm.split_threshold
                && st != split_threshold
            {
                return Err(SharpParamError::InvalidSplitExpr(
                    "split_threshold conflicts with PartitionCert::ExhaustiveBinarySplit"
                        .to_string(),
                ));
            }
        }
    }
    verify_piecewise_core(
        &thm.params,
        &thm.global_param_assumptions,
        &thm.regimes,
        partition,
        limits,
    )
}

/// Replay and verify a self-contained `PartitionedPiecewiseSharpTheorem`.
pub fn verify_partitioned_piecewise_sharp(
    thm: &PartitionedPiecewiseSharpTheorem,
    limits: PolyLimits,
) -> Result<PiecewiseVerdict, SharpParamError> {
    verify_piecewise_core(
        &thm.params,
        &thm.global_param_assumptions,
        &thm.regimes,
        &thm.partition,
        limits,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{L0Rule, RadicalLift};
    use expr::{parse, parse_relation};
    use num_bigint::BigInt;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    /// Build Regime 1 of Astra's curved envelope:
    /// `a > 0, b > 0, a < 2*b + 1, u >= 0, u < 1 |- (u^2 + a)/(u + b) >= 2*(sqrt(b^2 + a) - b)`,
    /// attained at `u = sqrt(b^2 + a) - b`.
    fn build_astra_regime_1() -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
        let bound_cert = ProofCert {
            radical_lifts: vec![RadicalLift {
                var: "s".into(),
                radicand: parse("b^2 + a")?,
                nonneg_step: 4,
                degree: 2,
            }],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),                         // 0: a > 0
                L0Rule::Assume(1),                         // 1: b > 0
                L0Rule::Assume(3),                         // 2: u >= 0
                L0Rule::MulPos(1, 1),                      // 3: b^2 > 0
                L0Rule::AddNonNeg(3, 0),                   // 4: b^2 + a > 0
                L0Rule::AddNonNeg(2, 1),                   // 5: u + b > 0 (denom guard)
                L0Rule::RadicalEq(0),                      // 6: s^2 - b^2 - a = 0
                L0Rule::SquareNonNeg(parse("u + b - s")?), // 7: (u + b - s)^2 >= 0
                L0Rule::PolyIdentity {
                    // 8: (u^2 + a) - 2*(s - b)*(u + b) = (u + b - s)^2 - (s^2 - b^2 - a)
                    target: parse("(u^2 + a) - 2*(s - b)*(u + b)")?,
                    base: Some(7),
                    ideal_terms: vec![(parse("-1")?, 6)],
                },
            ],
            denom_guards: vec![(parse("u + b")?, 5)],
            conclusion: 8,
        };

        // Feasibility 0: sqrt(b^2 + a) - b >= 0 under a > 0, b > 0, a < 2*b + 1.
        let feas_u_nonneg = ProofCert {
            radical_lifts: vec![RadicalLift {
                var: "s".into(),
                radicand: parse("b^2 + a")?,
                nonneg_step: 3,
                degree: 2,
            }],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),        // 0: a > 0
                L0Rule::Assume(1),        // 1: b > 0
                L0Rule::MulPos(1, 1),     // 2: b^2 > 0
                L0Rule::AddNonNeg(2, 0),  // 3: b^2 + a > 0
                L0Rule::RadicalNonNeg(0), // 4: s > 0
                L0Rule::RadicalEq(0),     // 5: s^2 - b^2 - a = 0
                L0Rule::PolyIdentity {
                    target: parse("s^2 - b^2")?,
                    base: Some(0),
                    ideal_terms: vec![(parse("1")?, 5)],
                }, // 6: s^2 - b^2 > 0
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg: 4,
                    rhs_nonneg: 1,
                    sq_diff: 6,
                }, // 7: s - b > 0
            ],
            denom_guards: vec![],
            conclusion: 7,
        };

        // Feasibility 1: sqrt(b^2 + a) - b < 1 under a > 0, b > 0, a < 2*b + 1.
        let feas_u_lt_1 = ProofCert {
            radical_lifts: vec![RadicalLift {
                var: "s".into(),
                radicand: parse("b^2 + a")?,
                nonneg_step: 6,
                degree: 2,
            }],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),           // 0: a > 0
                L0Rule::Assume(1),           // 1: b > 0
                L0Rule::Assume(2),           // 2: 2*b + 1 - a > 0
                L0Rule::ConstPos(rat(1, 1)), // 3: 1 > 0
                L0Rule::AddNonNeg(1, 3),     // 4: b + 1 > 0
                L0Rule::MulPos(1, 1),        // 5: b^2 > 0
                L0Rule::AddNonNeg(5, 0),     // 6: b^2 + a > 0
                L0Rule::RadicalNonNeg(0),    // 7: s > 0
                L0Rule::RadicalEq(0),        // 8: s^2 - b^2 - a = 0
                L0Rule::PolyIdentity {
                    target: parse("(b + 1)^2 - s^2")?,
                    base: Some(2),
                    ideal_terms: vec![(parse("-1")?, 8)],
                }, // 9: (b + 1)^2 - s^2 > 0
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg: 4,
                    rhs_nonneg: 7,
                    sq_diff: 9,
                }, // 10: (b + 1) - s > 0
            ],
            denom_guards: vec![],
            conclusion: 10,
        };

        // Equality attainment: ((s - b)^2 + a)/((s - b) + b) - 2*(s - b) = 0.
        let equality_cert = ProofCert {
            radical_lifts: vec![RadicalLift {
                var: "s".into(),
                radicand: parse("b^2 + a")?,
                nonneg_step: 3,
                degree: 2,
            }],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),        // 0: a > 0
                L0Rule::Assume(1),        // 1: b > 0
                L0Rule::MulPos(1, 1),     // 2: b^2 > 0
                L0Rule::AddNonNeg(2, 0),  // 3: b^2 + a > 0
                L0Rule::RadicalNonNeg(0), // 4: s > 0 (denom guard for (s - b) + b)
                L0Rule::RadicalEq(0),     // 5: s^2 - b^2 - a = 0
                L0Rule::PolyIdentity {
                    target: parse("-s^2 + b^2 + a")?,
                    base: None,
                    ideal_terms: vec![(parse("-1")?, 5)],
                }, // 6: -s^2 + b^2 + a = 0
            ],
            denom_guards: vec![(parse("s")?, 4)],
            conclusion: 6,
        };

        let mut witness_map = BTreeMap::new();
        witness_map.insert("u".into(), parse("sqrt(b^2 + a) - b")?);

        Ok(SharpParametricTheorem {
            params: vec!["a".into(), "b".into()],
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a < 2*b + 1")?,
            ],
            vars: vec!["u".into()],
            state_assumptions: vec![parse_relation("u >= 0")?, parse_relation("u < 1")?],
            goal: parse_relation("(u^2 + a)/(u + b) >= 2*(sqrt(b^2 + a) - b)")?,
            bound_cert,
            sharpness: SharpnessCert::Attained {
                witness_map,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![feas_u_nonneg, feas_u_lt_1],
                equality_cert,
            },
        })
    }

    /// Build Regime 2 of Astra's curved envelope:
    /// `a > 0, b > 0, a >= 2*b + 1, u >= 0, u < 1 |- (u^2 + a)/(u + b) >= (1 + a)/(1 + b)`,
    /// sharp via boundary limit `u = 1 - t` (`t -> 0+`, `q = 1`, `rate_k_expr = a / b`).
    fn build_astra_regime_2() -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
        let bound_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1),                     // 0: b > 0
                L0Rule::Assume(2),                     // 1: a - 2*b - 1 >= 0
                L0Rule::Assume(3),                     // 2: u >= 0
                L0Rule::Assume(4),                     // 3: 1 - u > 0
                L0Rule::ConstPos(rat(1, 1)),           // 4: 1 > 0
                L0Rule::AddNonNeg(2, 0),               // 5: u + b > 0 (denom guard)
                L0Rule::AddNonNeg(4, 0),               // 6: 1 + b > 0 (denom guard)
                L0Rule::MulNonNeg(3, 1),               // 7: (1 - u)*(a - 2*b - 1) >= 0
                L0Rule::SquareNonNeg(parse("1 - u")?), // 8: (1 - u)^2 >= 0
                L0Rule::MulNonNeg(6, 8),               // 9: (1 + b)*(1 - u)^2 >= 0
                L0Rule::AddNonNeg(7, 9),               // 10: sum >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u^2 + a)*(1 + b) - (1 + a)*(u + b)")?,
                    base: Some(10),
                    ideal_terms: vec![],
                }, // 11: cleared numerator >= 0
            ],
            denom_guards: vec![(parse("u + b")?, 5), (parse("1 + b")?, 6)],
            conclusion: 11,
        };

        // Curve context assumptions: 0: a > 0, 1: b > 0, 2: a >= 2*b + 1, 3: t > 0, 4: t <= 1.
        let feas_u_nonneg = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(4)], // 1 - t >= 0
            denom_guards: vec![],
            conclusion: 0,
        };
        let feas_u_lt_1 = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(3)], // 1 - (1 - t) = t > 0
            denom_guards: vec![],
            conclusion: 0,
        };
        let k_pos_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(0), L0Rule::Assume(1)],
            denom_guards: vec![(parse("b")?, 1)],
            conclusion: 0,
        };

        // Squeeze: ((1-t)^2 + a)/(1-t+b) - (1+a)/(1+b) <= (a/b)*t.
        // Cleared numerator = t*(a*(1-t)*(1+b) + a*b^2 + b^2 + b*(1-t) + b^2*(1-t)) >= 0.
        let squeeze_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),           // 0: a > 0
                L0Rule::Assume(1),           // 1: b > 0
                L0Rule::Assume(3),           // 2: t > 0
                L0Rule::Assume(4),           // 3: 1 - t >= 0
                L0Rule::ConstPos(rat(1, 1)), // 4: 1 > 0
                L0Rule::AddNonNeg(3, 1),     // 5: 1 - t + b > 0 (denom guard)
                L0Rule::AddNonNeg(4, 1),     // 6: 1 + b > 0 (denom guard)
                L0Rule::MulNonNeg(0, 3),     // 7: a*(1 - t) >= 0
                L0Rule::MulNonNeg(7, 6),     // 8: a*(1 - t)*(1 + b) >= 0
                L0Rule::MulPos(1, 1),        // 9: b^2 > 0
                L0Rule::MulPos(0, 9),        // 10: a*b^2 > 0
                L0Rule::MulNonNeg(1, 3),     // 11: b*(1 - t) >= 0
                L0Rule::MulNonNeg(9, 3),     // 12: b^2*(1 - t) >= 0
                L0Rule::AddNonNeg(8, 10),    // 13
                L0Rule::AddNonNeg(13, 9),    // 14
                L0Rule::AddNonNeg(14, 11),   // 15
                L0Rule::AddNonNeg(15, 12),   // 16: inner > 0
                L0Rule::MulNonNeg(2, 16),    // 17: t * inner >= 0
                L0Rule::PolyIdentity {
                    target: parse(
                        "a*t*(1 - t + b)*(1 + b) - b*(((1 - t)^2 + a)*(1 + b) - (1 + a)*(1 - t + b))",
                    )?,
                    base: Some(17),
                    ideal_terms: vec![],
                }, // 18
            ],
            denom_guards: vec![
                (parse("1 - t + b")?, 5),
                (parse("1 + b")?, 6),
                (parse("b")?, 1),
            ],
            conclusion: 18,
        };

        let mut curve_map = BTreeMap::new();
        curve_map.insert("u".into(), parse("1 - t")?);

        Ok(SharpParametricTheorem {
            params: vec!["a".into(), "b".into()],
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a >= 2*b + 1")?,
            ],
            vars: vec!["u".into()],
            state_assumptions: vec![parse_relation("u >= 0")?, parse_relation("u < 1")?],
            goal: parse_relation("(u^2 + a)/(u + b) >= (1 + a)/(1 + b)")?,
            bound_cert,
            sharpness: SharpnessCert::BoundaryLimit {
                curve_map,
                t_var: "t".into(),
                t_upper: rat(1, 1),
                feasibility_certs: vec![feas_u_nonneg, feas_u_lt_1],
                rate_k_expr: parse("a/b")?,
                rate_power_q: 1,
                k_pos_cert,
                squeeze_cert,
            },
        })
    }

    /// Append L0 steps proving `x*y + y*z + z*x - 3 >= 0` from `x > 0, y > 0, z > 0, x*y*z = 1`
    /// using degree-3 radical lifts `rx = x^(1/3)`, `ry = y^(1/3)`, `rz = z^(1/3)`.
    /// Returns `(radical_lifts, xy_yz_zx_ge_3_step)`.
    fn append_am_gm_pair_sum_ge_3(
        steps: &mut Vec<L0Rule>,
        x_pos: usize,
        y_pos: usize,
        z_pos: usize,
        prod_eq: usize,
    ) -> Result<(Vec<RadicalLift>, usize), Box<dyn std::error::Error>> {
        let lifts = vec![
            RadicalLift {
                var: "rx".into(),
                radicand: parse("x")?,
                nonneg_step: x_pos,
                degree: 3,
            },
            RadicalLift {
                var: "ry".into(),
                radicand: parse("y")?,
                nonneg_step: y_pos,
                degree: 3,
            },
            RadicalLift {
                var: "rz".into(),
                radicand: parse("z")?,
                nonneg_step: z_pos,
                degree: 3,
            },
        ];

        let mut push = |r: L0Rule| -> usize {
            let idx = steps.len();
            steps.push(r);
            idx
        };

        let rx_pos = push(L0Rule::RadicalNonNeg(0));
        let ry_pos = push(L0Rule::RadicalNonNeg(1));
        let rz_pos = push(L0Rule::RadicalNonNeg(2));
        let rx_eq = push(L0Rule::RadicalEq(0)); // rx^3 - x = 0
        let ry_eq = push(L0Rule::RadicalEq(1)); // ry^3 - y = 0
        let rz_eq = push(L0Rule::RadicalEq(2)); // rz^3 - z = 0

        let cube_eq = push(L0Rule::PolyIdentity {
            target: parse("(rx*ry*rz)^3 - 1")?,
            base: None,
            ideal_terms: vec![
                (parse("ry^3*rz^3")?, rx_eq),
                (parse("x*rz^3")?, ry_eq),
                (parse("x*y")?, rz_eq),
                (parse("1")?, prod_eq),
            ],
        });

        let rxy = push(L0Rule::MulPos(rx_pos, ry_pos));
        let rxyz = push(L0Rule::MulPos(rxy, rz_pos));
        let rxyz2 = push(L0Rule::MulPos(rxyz, rxyz));
        let one = push(L0Rule::ConstPos(rat(1, 1)));
        let m1 = push(L0Rule::AddNonNeg(rxyz2, rxyz));
        let m_pos = push(L0Rule::AddNonNeg(m1, one));
        let rxyz_eq = push(L0Rule::DivPosFactor {
            product_step: cube_eq,
            pos_factor_step: m_pos,
            quotient: parse("rx*ry*rz - 1")?,
        });

        // u = rx*ry, v = ry*rz, w = rz*rx.
        let ryz = push(L0Rule::MulPos(ry_pos, rz_pos));
        let rzx = push(L0Rule::MulPos(rz_pos, rx_pos));
        let uv_sum = push(L0Rule::AddNonNeg(rxy, ryz));
        let uvw_sum = push(L0Rule::AddNonNeg(uv_sum, rzx));

        let sq1 = push(L0Rule::SquareNonNeg(parse("rx*ry - ry*rz")?));
        let sq2 = push(L0Rule::SquareNonNeg(parse("ry*rz - rz*rx")?));
        let sq3 = push(L0Rule::SquareNonNeg(parse("rz*rx - rx*ry")?));
        let sq12 = push(L0Rule::AddNonNeg(sq1, sq2));
        let sq_all = push(L0Rule::AddNonNeg(sq12, sq3));
        let prod = push(L0Rule::MulNonNeg(uvw_sum, sq_all));
        let half = push(L0Rule::ConstPos(rat(1, 2)));
        let half_prod = push(L0Rule::MulNonNeg(half, prod));

        let pair_ge_3 = push(L0Rule::PolyIdentity {
            target: parse("x*y + y*z + z*x - 3")?,
            base: Some(half_prod),
            ideal_terms: vec![
                (parse("-ry^3 - z")?, rx_eq),
                (parse("-x - rz^3")?, ry_eq),
                (parse("-y - rx^3")?, rz_eq),
                (parse("3*(rx*ry*rz + 1)")?, rxyz_eq),
            ],
        });

        Ok((lifts, pair_ge_3))
    }

    /// Build 3-var product-simplex BoundaryLimit theorem (upper bound, `0 < a <= 2`):
    /// `0 < a <= 2, x, y, z > 0, x*y*z = 1 |- 1/(a + x) + 1/(a + y) + 1/(a + z) <= 2/a`,
    /// sharp via boundary curve `(x, y, z) = (t, t, 1/t^2)` (`t -> 0+`, `q = 1`, `rate_k_expr = 2/a^2`).
    fn build_product_simplex_upper_2_over_a()
    -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
        // Bound assumptions: 0: a > 0, 1: a <= 2, 2: x > 0, 3: y > 0, 4: z > 0, 5: x*y*z = 1.
        let mut steps = vec![
            L0Rule::Assume(0), // 0: a > 0
            L0Rule::Assume(1), // 1: 2 - a >= 0
            L0Rule::Assume(2), // 2: x > 0
            L0Rule::Assume(3), // 3: y > 0
            L0Rule::Assume(4), // 4: z > 0
            L0Rule::Assume(5), // 5: x*y*z - 1 = 0
        ];
        let ax = steps.len();
        steps.push(L0Rule::AddNonNeg(0, 2)); // a + x > 0
        let ay = steps.len();
        steps.push(L0Rule::AddNonNeg(0, 3)); // a + y > 0
        let az = steps.len();
        steps.push(L0Rule::AddNonNeg(0, 4)); // a + z > 0

        let (lifts, pair_ge_3) = append_am_gm_pair_sum_ge_3(&mut steps, 2, 3, 4, 5)?;
        let sq_a1 = steps.len();
        steps.push(L0Rule::SquareNonNeg(parse("a + 1")?)); // (a + 1)^2 >= 0
        let term1 = steps.len();
        steps.push(L0Rule::MulNonNeg(1, sq_a1)); // (2 - a)*(a + 1)^2 >= 0
        let term2 = steps.len();
        steps.push(L0Rule::MulNonNeg(0, pair_ge_3)); // a*(xy + yz + zx - 3) >= 0
        let sum = steps.len();
        steps.push(L0Rule::AddNonNeg(term1, term2)); // -a^3 + a*(xy + yz + zx) + 2 >= 0
        let concl = steps.len();
        steps.push(L0Rule::PolyIdentity {
            target: parse(
                "2*(a + x)*(a + y)*(a + z) - a*((a + y)*(a + z) + (a + z)*(a + x) + (a + x)*(a + y))",
            )?,
            base: Some(sum),
            ideal_terms: vec![(parse("2")?, 5)],
        });

        let bound_cert = ProofCert {
            radical_lifts: lifts,
            homogenization: None,
            case_split: None,
            steps,
            denom_guards: vec![
                (parse("a")?, 0),
                (parse("a + x")?, ax),
                (parse("a + y")?, ay),
                (parse("a + z")?, az),
            ],
            conclusion: concl,
        };

        // Curve context: 0: a > 0, 1: a <= 2, 2: t > 0, 3: t <= 1.
        let feas_t_pos = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(2)],
            denom_guards: vec![],
            conclusion: 0,
        };
        let feas_z_pos = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(2),           // 0: t > 0
                L0Rule::MulPos(0, 0),        // 1: t^2 > 0
                L0Rule::ConstPos(rat(1, 1)), // 2: 1 > 0
            ],
            denom_guards: vec![(parse("t^2")?, 1)],
            conclusion: 2,
        };
        let feas_prod = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(2),    // 0: t > 0
                L0Rule::MulPos(0, 0), // 1: t^2 > 0
                L0Rule::ConstZero,    // 2: t*t*1 - 1*t^2 = 0
            ],
            denom_guards: vec![(parse("t^2")?, 1)],
            conclusion: 2,
        };

        // rate_k_expr = 2/a^2 > 0 under 0: a > 0, 1: a <= 2.
        let k_pos_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),           // 0: a > 0
                L0Rule::MulPos(0, 0),        // 1: a^2 > 0
                L0Rule::ConstPos(rat(2, 1)), // 2: 2 > 0
            ],
            denom_guards: vec![(parse("a^2")?, 1)],
            conclusion: 2,
        };

        // Squeeze: 2/a - (1/(a+t) + 1/(a+t) + 1/(a + 1/t^2)) <= (2/a^2)*t.
        // LHS(gap) denominator structure from rational_from_expr:
        //   1/(a+t) + 1/(a+t) => num = 2, den = (a+t)
        //   1/(a + 1/t^2)     => num = t^2, den = a*t^2 + 1
        //   sum               => den = (a+t)*(a*t^2 + 1)
        //   gap = 2/a - sum   => den = a*(a+t)*(a*t^2 + 1)
        //   rhs = (2/a^2)*t   => den = a^2
        // Cleared inequality:
        //   rhs_num * gap_den - gap_num * rhs_den
        //   = 2*t * a*(a+t)*(a*t^2 + 1)
        //     - (2*(a+t)*(a*t^2 + 1) - a*(2*(a*t^2 + 1) + t^2*(a+t))) * a^2
        //   = a * t^2 * (2*(a*t^2 + 1) + a^2*(a + t)) > 0!
        let squeeze_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),           // 0: a > 0
                L0Rule::Assume(2),           // 1: t > 0
                L0Rule::ConstPos(rat(1, 1)), // 2: 1 > 0
                L0Rule::ConstPos(rat(2, 1)), // 3: 2 > 0
                L0Rule::MulPos(0, 0),        // 4: a^2 > 0
                L0Rule::MulPos(1, 1),        // 5: t^2 > 0
                L0Rule::AddNonNeg(0, 1),     // 6: a + t > 0
                L0Rule::MulPos(0, 5),        // 7: a*t^2 > 0
                L0Rule::AddNonNeg(7, 2),     // 8: a*t^2 + 1 > 0
                L0Rule::MulPos(3, 8),        // 9: 2*(a*t^2 + 1) > 0
                L0Rule::MulPos(4, 6),        // 10: a^2*(a + t) > 0
                L0Rule::AddNonNeg(9, 10),    // 11: 2*(a*t^2 + 1) + a^2*(a + t) > 0
                L0Rule::MulPos(0, 5),        // 12: a*t^2 > 0
                L0Rule::MulPos(12, 11),      // 13: a*t^2*(2*(a*t^2 + 1) + a^2*(a + t)) > 0
                L0Rule::PolyIdentity {
                    target: parse(
                        "2*t*a*(a + t)*(a*t^2 + 1) - (2*(a + t)*(a*t^2 + 1) - a*(2*(a*t^2 + 1) + t^2*(a + t)))*a^2",
                    )?,
                    base: Some(13),
                    ideal_terms: vec![],
                }, // 14
            ],
            denom_guards: vec![
                (parse("a")?, 0),
                (parse("a^2")?, 4),
                (parse("t^2")?, 5),
                (parse("a + t")?, 6),
                (parse("a*t^2 + 1")?, 8),
            ],
            conclusion: 14,
        };

        let mut curve_map = BTreeMap::new();
        curve_map.insert("x".into(), parse("t")?);
        curve_map.insert("y".into(), parse("t")?);
        curve_map.insert("z".into(), parse("1/t^2")?);

        Ok(SharpParametricTheorem {
            params: vec!["a".into()],
            param_assumptions: vec![parse_relation("a > 0")?, parse_relation("a <= 2")?],
            vars: vec!["x".into(), "y".into(), "z".into()],
            state_assumptions: vec![
                parse_relation("x > 0")?,
                parse_relation("y > 0")?,
                parse_relation("z > 0")?,
                parse_relation("x*y*z = 1")?,
            ],
            goal: parse_relation("1/(a + x) + 1/(a + y) + 1/(a + z) <= 2/a")?,
            bound_cert,
            sharpness: SharpnessCert::BoundaryLimit {
                curve_map,
                t_var: "t".into(),
                t_upper: rat(1, 1),
                feasibility_certs: vec![feas_t_pos.clone(), feas_t_pos, feas_z_pos, feas_prod],
                rate_k_expr: parse("2/a^2")?,
                rate_power_q: 1,
                k_pos_cert,
                squeeze_cert,
            },
        })
    }

    /// Build 3-var product-simplex strict lower bound with `1/x, 1/y, 1/z` for `a >= 2`:
    /// `a >= 2, x, y, z > 0, x*y*z = 1 |- 1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) > 1/a`,
    /// sharp via boundary curve `(x, y, z) = (t, t, 1/t^2)` (`t -> 0+`, `q = 1`, `rate_k_expr = 2`).
    fn build_product_simplex_strict_lower_1_over_a()
    -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
        // Bound assumptions: 0: a >= 2, 1: x > 0, 2: y > 0, 3: z > 0, 4: x*y*z = 1.
        let mut steps = vec![
            L0Rule::Assume(0),           // 0: a - 2 >= 0
            L0Rule::Assume(1),           // 1: x > 0
            L0Rule::Assume(2),           // 2: y > 0
            L0Rule::Assume(3),           // 3: z > 0
            L0Rule::Assume(4),           // 4: x*y*z - 1 = 0
            L0Rule::ConstPos(rat(2, 1)), // 5: 2 > 0
            L0Rule::ConstPos(rat(1, 1)), // 6: 1 > 0
        ];
        let a_pos = steps.len();
        steps.push(L0Rule::AddNonNeg(0, 5)); // a > 0
        let ax1 = steps.len();
        let ax = steps.len();
        steps.push(L0Rule::MulPos(a_pos, 1));
        steps.push(L0Rule::AddNonNeg(ax, 6)); // a*x + 1 > 0
        let ay = steps.len();
        steps.push(L0Rule::MulPos(a_pos, 2));
        let ay1 = steps.len();
        steps.push(L0Rule::AddNonNeg(ay, 6)); // a*y + 1 > 0
        let az = steps.len();
        steps.push(L0Rule::MulPos(a_pos, 3));
        let az1 = steps.len();
        steps.push(L0Rule::AddNonNeg(az, 6)); // a*z + 1 > 0
        let ax1_idx = ax1 + 1;

        let (lifts, pair_ge_3) = append_am_gm_pair_sum_ge_3(&mut steps, 1, 2, 3, 4)?;
        let two_a_minus_1 = steps.len();
        let two_a_minus_4 = steps.len();
        steps.push(L0Rule::MulNonNeg(5, 0)); // 2*(a - 2) >= 0
        let three = steps.len();
        steps.push(L0Rule::ConstPos(rat(3, 1)));
        steps.push(L0Rule::AddNonNeg(two_a_minus_4, three)); // 2*a - 1 > 0
        let two_a_minus_1_idx = two_a_minus_1 + 2;

        let a_plus_1 = steps.len();
        steps.push(L0Rule::AddNonNeg(a_pos, 6)); // a + 1 > 0
        let a_plus_1_sq = steps.len();
        steps.push(L0Rule::MulPos(a_plus_1, a_plus_1)); // (a + 1)^2 > 0
        let term1 = steps.len();
        steps.push(L0Rule::MulPos(two_a_minus_1_idx, a_plus_1_sq)); // (2*a - 1)*(a + 1)^2 > 0
        let a_sq = steps.len();
        steps.push(L0Rule::MulPos(a_pos, a_pos));
        let term2 = steps.len();
        steps.push(L0Rule::MulNonNeg(a_sq, pair_ge_3)); // a^2*(xy + yz + zx - 3) >= 0
        let sum = steps.len();
        steps.push(L0Rule::AddNonNeg(term1, term2)); // 2*a^3 + a^2*(xy + yz + zx) - 1 > 0

        let concl = steps.len();
        steps.push(L0Rule::PolyIdentity {
            target: parse(
                "a*(x*(a*y + 1)*(a*z + 1) + y*(a*z + 1)*(a*x + 1) + z*(a*x + 1)*(a*y + 1)) - (a*x + 1)*(a*y + 1)*(a*z + 1)",
            )?,
            base: Some(sum),
            ideal_terms: vec![(parse("2*a^3")?, 4)],
        });

        let bound_cert = ProofCert {
            radical_lifts: lifts,
            homogenization: None,
            case_split: None,
            steps,
            denom_guards: vec![
                (parse("a")?, a_pos),
                (parse("x")?, 1),
                (parse("y")?, 2),
                (parse("z")?, 3),
                (parse("a*x + 1")?, ax1_idx),
                (parse("a*y + 1")?, ay1),
                (parse("a*z + 1")?, az1),
            ],
            conclusion: concl,
        };

        // Curve context: 0: a >= 2, 1: t > 0, 2: t <= 1.
        let feas_t_pos = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(1)],
            denom_guards: vec![],
            conclusion: 0,
        };
        let feas_z_pos = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1),
                L0Rule::MulPos(0, 0),
                L0Rule::ConstPos(rat(1, 1)),
            ],
            denom_guards: vec![(parse("t^2")?, 1)],
            conclusion: 2,
        };
        let feas_prod = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(1), L0Rule::MulPos(0, 0), L0Rule::ConstZero],
            denom_guards: vec![(parse("t^2")?, 1)],
            conclusion: 2,
        };
        let k_pos_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::ConstPos(rat(2, 1))],
            denom_guards: vec![],
            conclusion: 0,
        };

        // Squeeze: 2*t/(a*t + 1) + 1/(a + t^2) - 1/a <= 2*t.
        // Cleared numerator:
        //   2*t*a*(a*t + 1)*(a + t^2) - (a*(2*t*(a + t^2) + (a*t + 1)) - (a*t + 1)*(a + t^2))
        //   = t^2 * (2*a^2*(a + t^2) + (a*t + 1)) > 0!
        let squeeze_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),           // 0: a - 2 >= 0
                L0Rule::Assume(1),           // 1: t > 0
                L0Rule::ConstPos(rat(2, 1)), // 2: 2 > 0
                L0Rule::ConstPos(rat(1, 1)), // 3: 1 > 0
                L0Rule::AddNonNeg(0, 2),     // 4: a > 0
                L0Rule::MulPos(4, 1),        // 5: a*t > 0
                L0Rule::AddNonNeg(5, 3),     // 6: a*t + 1 > 0
                L0Rule::MulPos(1, 1),        // 7: t^2 > 0
                L0Rule::AddNonNeg(4, 7),     // 8: a + t^2 > 0
                L0Rule::MulPos(4, 4),        // 9: a^2 > 0
                L0Rule::MulPos(2, 9),        // 10: 2*a^2 > 0
                L0Rule::MulPos(10, 8),       // 11: 2*a^2*(a + t^2) > 0
                L0Rule::AddNonNeg(11, 6),    // 12: 2*a^2*(a + t^2) + (a*t + 1) > 0
                L0Rule::MulPos(7, 12),       // 13: t^2*(...) > 0
                L0Rule::PolyIdentity {
                    target: parse(
                        "2*t*a*(a*t + 1)*(a + t^2) - (a*(2*t*(a + t^2) + (a*t + 1)) - (a*t + 1)*(a + t^2))",
                    )?,
                    base: Some(13),
                    ideal_terms: vec![],
                }, // 14
            ],
            denom_guards: vec![
                (parse("t")?, 1),
                (parse("t^2")?, 7),
                (parse("a")?, 4),
                (parse("a*t + 1")?, 6),
                (parse("a + t^2")?, 8),
            ],
            conclusion: 14,
        };

        let mut curve_map = BTreeMap::new();
        curve_map.insert("x".into(), parse("t")?);
        curve_map.insert("y".into(), parse("t")?);
        curve_map.insert("z".into(), parse("1/t^2")?);

        Ok(SharpParametricTheorem {
            params: vec!["a".into()],
            param_assumptions: vec![parse_relation("a >= 2")?],
            vars: vec!["x".into(), "y".into(), "z".into()],
            state_assumptions: vec![
                parse_relation("x > 0")?,
                parse_relation("y > 0")?,
                parse_relation("z > 0")?,
                parse_relation("x*y*z = 1")?,
            ],
            goal: parse_relation("1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) > 1/a")?,
            bound_cert,
            sharpness: SharpnessCert::BoundaryLimit {
                curve_map,
                t_var: "t".into(),
                t_upper: rat(1, 1),
                feasibility_certs: vec![feas_t_pos.clone(), feas_t_pos, feas_z_pos, feas_prod],
                rate_k_expr: parse("2")?,
                rate_power_q: 1,
                k_pos_cert,
                squeeze_cert,
            },
        })
    }

    #[test]
    fn positive_1_astra_curved_envelope_piecewise() -> Result<(), Box<dyn std::error::Error>> {
        let r1 = build_astra_regime_1()?;
        let r2 = build_astra_regime_2()?;

        let v1 = verify_sharp_parametric(&r1, PolyLimits::default())?;
        assert_eq!(v1.evidence, EvidenceLevel::Proved);
        assert_eq!(v1.sharpness_kind, SharpnessKind::Attained);
        assert_eq!(v1.feasibility_checks, 2);

        let v2 = verify_sharp_parametric(&r2, PolyLimits::default())?;
        assert_eq!(v2.evidence, EvidenceLevel::Proved);
        assert_eq!(v2.sharpness_kind, SharpnessKind::BoundaryLimit);
        assert_eq!(v2.feasibility_checks, 2);

        let piecewise = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1, r2],
            coverage_note: "Exhaustive split at a < 2*b + 1 vs a >= 2*b + 1".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        let pv = verify_piecewise_sharp(&piecewise, PolyLimits::default())?;
        assert_eq!(pv.evidence, EvidenceLevel::Proved);
        assert_eq!(pv.coverage, PiecewiseCoverage::ExhaustiveBinarySplit);
        assert_eq!(pv.regime_verdicts.len(), 2);
        assert_eq!(pv.total_steps, v1.total_steps + v2.total_steps);
        Ok(())
    }

    #[test]
    fn positive_2_product_simplex_boundary_limits() -> Result<(), Box<dyn std::error::Error>> {
        let upper = build_product_simplex_upper_2_over_a()?;
        let v_upper = verify_sharp_parametric(&upper, PolyLimits::default())?;
        assert_eq!(v_upper.evidence, EvidenceLevel::Proved);
        assert_eq!(v_upper.sharpness_kind, SharpnessKind::BoundaryLimit);
        assert_eq!(v_upper.feasibility_checks, 4);

        let lower = build_product_simplex_strict_lower_1_over_a()?;
        let v_lower = verify_sharp_parametric(&lower, PolyLimits::default())?;
        assert_eq!(v_lower.evidence, EvidenceLevel::Proved);
        assert_eq!(v_lower.sharpness_kind, SharpnessKind::BoundaryLimit);
        assert_eq!(v_lower.feasibility_checks, 4);
        Ok(())
    }

    #[test]
    fn negative_perturbed_sharp_constant_fails_sharpness() -> Result<(), Box<dyn std::error::Error>>
    {
        // Perturb Regime 1's sharp bound downward by 1/1000 so the universal bound still holds,
        // while equality attainment MUST fail.
        let mut r1 = build_astra_regime_1()?;
        r1.goal = parse_relation("(u^2 + a)/(u + b) >= 2*(sqrt(b^2 + a) - b) - 1/1000")?;

        // Build a valid universal bound proof for the looser bound.
        // Note: 1/1000 parses with denominator 1000, so relation_to_fact scales by 1000.
        r1.bound_cert = ProofCert {
            radical_lifts: vec![RadicalLift {
                var: "s".into(),
                radicand: parse("b^2 + a")?,
                nonneg_step: 4,
                degree: 2,
            }],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),                         // 0: a > 0
                L0Rule::Assume(1),                         // 1: b > 0
                L0Rule::Assume(3),                         // 2: u >= 0
                L0Rule::MulPos(1, 1),                      // 3: b^2 > 0
                L0Rule::AddNonNeg(3, 0),                   // 4: b^2 + a > 0
                L0Rule::AddNonNeg(2, 1),                   // 5: u + b > 0
                L0Rule::RadicalEq(0),                      // 6: s^2 - b^2 - a = 0
                L0Rule::SquareNonNeg(parse("u + b - s")?), // 7: (u + b - s)^2 >= 0
                L0Rule::ConstPos(rat(1000, 1)),            // 8: 1000 > 0
                L0Rule::MulNonNeg(8, 7),                   // 9: 1000*(u + b - s)^2 >= 0
                L0Rule::AddNonNeg(9, 5),                   // 10: 1000*(u + b - s)^2 + (u + b) > 0
                L0Rule::PolyIdentity {
                    target: parse("1000*(u^2 + a) - (2000*(s - b) - 1)*(u + b)")?,
                    base: Some(10),
                    ideal_terms: vec![(parse("-1000")?, 6)],
                }, // 11
            ],
            denom_guards: vec![(parse("u + b")?, 5)],
            conclusion: 11,
        };

        let res = verify_sharp_parametric(&r1, PolyLimits::default());
        assert!(matches!(res, Err(SharpParamError::EqualityProofFailed(_))));

        // Also perturb Regime 2's bound downward by 1/1000: bound holds, squeeze cert MUST fail.
        let mut r2 = build_astra_regime_2()?;
        r2.goal = parse_relation("(u^2 + a)/(u + b) >= (1 + a)/(1 + b) - 1/1000")?;
        r2.bound_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1),                     // 0: b > 0
                L0Rule::Assume(2),                     // 1: a - 2*b - 1 >= 0
                L0Rule::Assume(3),                     // 2: u >= 0
                L0Rule::Assume(4),                     // 3: 1 - u > 0
                L0Rule::ConstPos(rat(1, 1)),           // 4: 1 > 0
                L0Rule::AddNonNeg(2, 0),               // 5: u + b > 0
                L0Rule::AddNonNeg(4, 0),               // 6: 1 + b > 0
                L0Rule::MulNonNeg(3, 1),               // 7: (1 - u)*(a - 2*b - 1) >= 0
                L0Rule::SquareNonNeg(parse("1 - u")?), // 8: (1 - u)^2 >= 0
                L0Rule::MulNonNeg(6, 8),               // 9: (1 + b)*(1 - u)^2 >= 0
                L0Rule::AddNonNeg(7, 9),               // 10
                L0Rule::ConstPos(rat(1000, 1)),        // 11: 1000 > 0
                L0Rule::MulNonNeg(11, 10),             // 12: 1000*sum >= 0
                L0Rule::MulPos(5, 6),                  // 13: (u + b)*(1 + b) > 0
                L0Rule::AddNonNeg(12, 13),             // 14
                L0Rule::PolyIdentity {
                    target: parse("1000*(u^2 + a)*(1 + b) - (1000*(1 + a) - (1 + b))*(u + b)")?,
                    base: Some(14),
                    ideal_terms: vec![],
                }, // 15
            ],
            denom_guards: vec![(parse("u + b")?, 5), (parse("1 + b")?, 6)],
            conclusion: 15,
        };
        let res2 = verify_sharp_parametric(&r2, PolyLimits::default());
        assert!(matches!(res2, Err(SharpParamError::SqueezeProofFailed(_))));
        Ok(())
    }

    #[test]
    fn negative_infeasible_witness_and_curve_fail() -> Result<(), Box<dyn std::error::Error>> {
        // Witness violating u >= 0 (u = -b - sqrt(b^2 + a) < 0) must fail feasibility 0.
        let mut r1 = build_astra_regime_1()?;
        if let SharpnessCert::Attained {
            ref mut witness_map,
            ..
        } = r1.sharpness
        {
            witness_map.insert("u".into(), parse("-sqrt(b^2 + a) - b")?);
        }
        assert!(matches!(
            verify_sharp_parametric(&r1, PolyLimits::default()),
            Err(SharpParamError::FeasibilityProofFailed { index: 0, .. })
        ));

        // Curve violating product-simplex constraint x*y*z = 1 (z = 2/t^2) must fail feasibility 3
        // even when z > 0 feasibility certificate is updated to match 2/t^2 > 0.
        let mut simplex = build_product_simplex_upper_2_over_a()?;
        if let SharpnessCert::BoundaryLimit {
            ref mut curve_map,
            ref mut feasibility_certs,
            ..
        } = simplex.sharpness
        {
            curve_map.insert("z".into(), parse("2/t^2")?);
            feasibility_certs[2] = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                steps: vec![
                    L0Rule::Assume(2),
                    L0Rule::MulPos(0, 0),
                    L0Rule::ConstPos(rat(2, 1)),
                ],
                denom_guards: vec![(parse("t^2")?, 1)],
                conclusion: 2,
            };
        }
        assert!(matches!(
            verify_sharp_parametric(&simplex, PolyLimits::default()),
            Err(SharpParamError::FeasibilityProofFailed { index: 3, .. })
        ));
        Ok(())
    }

    #[test]
    fn negative_invalid_rate_power_and_bounds_fail() -> Result<(), Box<dyn std::error::Error>> {
        // rate_power_q == 0 must fail.
        let mut r2_zero_q = build_astra_regime_2()?;
        if let SharpnessCert::BoundaryLimit {
            ref mut rate_power_q,
            ..
        } = r2_zero_q.sharpness
        {
            *rate_power_q = 0;
        }
        assert!(matches!(
            verify_sharp_parametric(&r2_zero_q, PolyLimits::default()),
            Err(SharpParamError::NonPositiveRatePower)
        ));

        // Non-positive t_upper (0 and -1/2) must fail.
        for bad_upper in [rat(0, 1), rat(-1, 2)] {
            let mut r2_bad_t = build_astra_regime_2()?;
            if let SharpnessCert::BoundaryLimit {
                ref mut t_upper, ..
            } = r2_bad_t.sharpness
            {
                *t_upper = bad_upper;
            }
            assert!(matches!(
                verify_sharp_parametric(&r2_bad_t, PolyLimits::default()),
                Err(SharpParamError::NonPositiveTUpper(_))
            ));
        }

        // Non-positive rate_k_expr (-a/b) must fail rate positivity proof.
        let mut r2_neg_k = build_astra_regime_2()?;
        if let SharpnessCert::BoundaryLimit {
            ref mut rate_k_expr,
            ..
        } = r2_neg_k.sharpness
        {
            *rate_k_expr = parse("-a/b")?;
        }
        assert!(matches!(
            verify_sharp_parametric(&r2_neg_k, PolyLimits::default()),
            Err(SharpParamError::RatePosProofFailed(_))
        ));

        // rate_k_expr depending on t_var (1/t) must fail scope check.
        let mut r2_t_in_k = build_astra_regime_2()?;
        if let SharpnessCert::BoundaryLimit {
            ref mut rate_k_expr,
            ..
        } = r2_t_in_k.sharpness
        {
            *rate_k_expr = parse("1/t")?;
        }
        assert!(matches!(
            verify_sharp_parametric(&r2_t_in_k, PolyLimits::default()),
            Err(SharpParamError::OutOfScopeVariable(v, "rate_k_expr")) if v == "t"
        ));
        Ok(())
    }

    #[test]
    fn negative_missing_or_extra_map_keys_fail() -> Result<(), Box<dyn std::error::Error>> {
        // Missing key in witness_map.
        let mut r1 = build_astra_regime_1()?;
        if let SharpnessCert::Attained {
            ref mut witness_map,
            ..
        } = r1.sharpness
        {
            witness_map.remove("u");
        }
        assert!(matches!(
            verify_sharp_parametric(&r1, PolyLimits::default()),
            Err(SharpParamError::WitnessKeyMismatch(_))
        ));

        // Missing key in curve_map.
        let mut simplex = build_product_simplex_upper_2_over_a()?;
        if let SharpnessCert::BoundaryLimit {
            ref mut curve_map, ..
        } = simplex.sharpness
        {
            curve_map.remove("z");
        }
        assert!(matches!(
            verify_sharp_parametric(&simplex, PolyLimits::default()),
            Err(SharpParamError::WitnessKeyMismatch(_))
        ));

        // Extra key in witness_map.
        let mut r1_extra = build_astra_regime_1()?;
        if let SharpnessCert::Attained {
            ref mut witness_map,
            ..
        } = r1_extra.sharpness
        {
            witness_map.insert("v".into(), parse("1")?);
        }
        assert!(matches!(
            verify_sharp_parametric(&r1_extra, PolyLimits::default()),
            Err(SharpParamError::WitnessKeyMismatch(_))
        ));
        Ok(())
    }

    #[test]
    fn negative_piecewise_regime_coverage_gaps_fail() -> Result<(), Box<dyn std::error::Error>> {
        // Gap 1: strict `<` paired with strict `>` misses the boundary `a = 2*b + 1`.
        let r1 = build_astra_regime_1()?;
        let mut r2_strict = build_astra_regime_2()?;
        r2_strict.param_assumptions[2] = parse_relation("a > 2*b + 1")?;
        let gap_boundary = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1.clone(), r2_strict],
            coverage_note: "Missing boundary point a = 2*b + 1".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&gap_boundary, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // Gap 2: mismatched threshold (`a < 2*b` vs `a >= 2*b + 1`) leaves an interval gap.
        let mut r1_narrow = r1.clone();
        r1_narrow.param_assumptions[2] = parse_relation("a < 2*b")?;
        let r2 = build_astra_regime_2()?;
        let gap_interval = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1_narrow, r2.clone()],
            coverage_note: "Interval gap 2*b <= a < 2*b + 1".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&gap_interval, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // Gap 3: extra unguarded narrowing assumption in regime 2 (`a <= 10`).
        let mut r2_extra = r2;
        r2_extra.param_assumptions.push(parse_relation("a <= 10")?);
        let gap_narrowing = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1, r2_extra],
            coverage_note: "Extra narrowing assumption a <= 10".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&gap_narrowing, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));
        Ok(())
    }

    #[test]
    fn positive_overlapping_closed_split_and_aux_ray() -> Result<(), Box<dyn std::error::Error>> {
        // Test 1: Homogeneous ray witness using aux_vars = ["s"], aux_assumptions = ["s > 0"].
        // For a > 0, x > 0, y > 0: a*(x/y + y/x) >= 2*a, attained along x = s, y = s (s > 0).
        let bound_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),                     // 0: a > 0
                L0Rule::Assume(1),                     // 1: x > 0
                L0Rule::Assume(2),                     // 2: y > 0
                L0Rule::SquareNonNeg(parse("x - y")?), // 3: (x - y)^2 >= 0
                L0Rule::MulNonNeg(0, 3),               // 4: a*(x - y)^2 >= 0
                L0Rule::PolyIdentity {
                    target: parse("a*(x^2 + y^2) - 2*a*x*y")?,
                    base: Some(4),
                    ideal_terms: vec![],
                }, // 5
            ],
            denom_guards: vec![(parse("y")?, 2), (parse("x")?, 1)],
            conclusion: 5,
        };
        let feas_s_pos = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(1)], // aux_assumptions[0]: s > 0
            denom_guards: vec![],
            conclusion: 0,
        };
        let eq_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1), // 0: s > 0 (denom guard)
                L0Rule::ConstZero, // 1: a*(s + s) - 2*a*s = 0
            ],
            denom_guards: vec![(parse("s")?, 0)],
            conclusion: 1,
        };
        let mut witness_map = BTreeMap::new();
        witness_map.insert("x".into(), parse("s")?);
        witness_map.insert("y".into(), parse("s")?);

        let mut aux_witness_map = BTreeMap::new();
        aux_witness_map.insert("s".into(), parse("1")?);
        let aux_s_pos_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::ConstPos(rat(1, 1))],
            denom_guards: vec![],
            conclusion: 0,
        };

        let ray_thm = SharpParametricTheorem {
            params: vec!["a".into()],
            param_assumptions: vec![parse_relation("a > 0")?],
            vars: vec!["x".into(), "y".into()],
            state_assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
            goal: parse_relation("a*(x/y + y/x) >= 2*a")?,
            bound_cert,
            sharpness: SharpnessCert::Attained {
                witness_map,
                aux_vars: vec!["s".into()],
                aux_assumptions: vec![parse_relation("s > 0")?],
                aux_witness_map,
                aux_feasibility_certs: vec![aux_s_pos_cert],
                feasibility_certs: vec![feas_s_pos.clone(), feas_s_pos],
                equality_cert: eq_cert,
            },
        };
        let ray_verdict = verify_sharp_parametric(&ray_thm, PolyLimits::default())?;
        assert_eq!(ray_verdict.evidence, EvidenceLevel::Proved);
        assert_eq!(ray_verdict.sharpness_kind, SharpnessKind::Attained);

        // SingleRegime piecewise wrapper.
        let single_pw = PiecewiseSharpTheorem {
            params: vec!["a".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?],
            regimes: vec![ray_thm],
            coverage_note: "Single global regime a > 0".into(),
            split_expr: None,
            split_threshold: None,
        };
        let single_v = verify_piecewise_sharp(&single_pw, PolyLimits::default())?;
        assert_eq!(single_v.coverage, PiecewiseCoverage::SingleRegime);

        // Test 2: Overlapping closed split `a <= 1` vs `a >= 1` on `u >= 0 |- (u - a)^2 + 1 >= 1`
        // (and `(u - 1)^2 + a >= a` on `a >= 1`), certifying boundary `a = 1` in both regimes.
        let make_quad =
            |split_rel: &str| -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
                let mut wm = BTreeMap::new();
                wm.insert("u".into(), parse("a")?);
                Ok(SharpParametricTheorem {
                    params: vec!["a".into()],
                    param_assumptions: vec![parse_relation("a > 0")?, parse_relation(split_rel)?],
                    vars: vec!["u".into()],
                    state_assumptions: vec![parse_relation("u >= 0")?],
                    goal: parse_relation("(u - a)^2 + a >= a")?,
                    bound_cert: ProofCert {
                        radical_lifts: vec![],
                        homogenization: None,
                        case_split: None,
                        steps: vec![L0Rule::SquareNonNeg(parse("u - a")?)],
                        denom_guards: vec![],
                        conclusion: 0,
                    },
                    sharpness: SharpnessCert::Attained {
                        witness_map: wm,
                        aux_vars: vec![],
                        aux_assumptions: vec![],
                        aux_witness_map: BTreeMap::new(),
                        aux_feasibility_certs: vec![],
                        feasibility_certs: vec![ProofCert {
                            radical_lifts: vec![],
                            homogenization: None,
                            case_split: None,
                            steps: vec![L0Rule::Assume(0)],
                            denom_guards: vec![],
                            conclusion: 0,
                        }],
                        equality_cert: ProofCert {
                            radical_lifts: vec![],
                            homogenization: None,
                            case_split: None,
                            steps: vec![L0Rule::ConstZero],
                            denom_guards: vec![],
                            conclusion: 0,
                        },
                    },
                })
            };

        let closed_pw = PiecewiseSharpTheorem {
            params: vec!["a".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?],
            regimes: vec![make_quad("a <= 1")?, make_quad("a >= 1")?],
            coverage_note: "Overlapping closed split at a = 1".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("1")?),
        };
        let closed_v = verify_piecewise_sharp(&closed_pw, PolyLimits::default())?;
        assert_eq!(closed_v.coverage, PiecewiseCoverage::ExhaustiveBinarySplit);
        assert_eq!(closed_v.regime_verdicts.len(), 2);
        Ok(())
    }

    #[test]
    fn negative_hygiene_and_strict_attained_fail() -> Result<(), Box<dyn std::error::Error>> {
        // Strict `>` goal cannot use SharpnessCert::Attained.
        let mut r1_strict = build_astra_regime_1()?;
        r1_strict.goal.op = RelOp::Gt;
        assert!(matches!(
            verify_sharp_parametric(&r1_strict, PolyLimits::default()),
            Err(SharpParamError::InvalidGoalOp(RelOp::Gt))
        ));

        // Auxiliary assumption without any auxiliary variable must fail.
        let mut r1_bad_aux = build_astra_regime_1()?;
        if let SharpnessCert::Attained {
            ref mut aux_assumptions,
            ..
        } = r1_bad_aux.sharpness
        {
            aux_assumptions.push(parse_relation("a = 1")?);
        }
        assert!(matches!(
            verify_sharp_parametric(&r1_bad_aux, PolyLimits::default()),
            Err(SharpParamError::AuxAssumptionWithoutAuxVar(0))
        ));

        // Approach variable colliding with a parameter name must fail.
        let mut r2_collide = build_astra_regime_2()?;
        if let SharpnessCert::BoundaryLimit { ref mut t_var, .. } = r2_collide.sharpness {
            *t_var = "a".into();
        }
        assert!(matches!(
            verify_sharp_parametric(&r2_collide, PolyLimits::default()),
            Err(SharpParamError::OverlappingVariable(v)) if v == "a"
        ));
        Ok(())
    }

    #[test]
    fn negative_infeasible_aux_assumptions_rejected() -> Result<(), Box<dyn std::error::Error>> {
        // Astra's P0 soundness counterexample:
        // goal `x^2 + 1 >= 0`, `aux_vars = ["s"]`, `aux_assumptions = ["s^2 + 1 = 0"]`,
        // `witness_map = {"x": "s"}`, `equality_cert = Assume(0)`.
        // Must be rejected because `s^2 + 1 = 0` has no real witness!
        let bound_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::SquareNonNeg(parse("x")?),
                L0Rule::ConstPos(rat(1, 1)),
                L0Rule::AddNonNeg(0, 1),
            ],
            denom_guards: vec![],
            conclusion: 2,
        };
        let eq_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(0)],
            denom_guards: vec![],
            conclusion: 0,
        };
        let mut witness_map = BTreeMap::new();
        witness_map.insert("x".into(), parse("s")?);

        // Case 1: missing aux_witness_map and aux_feasibility_certs.
        let mut bogus = SharpParametricTheorem {
            params: vec![],
            param_assumptions: vec![],
            vars: vec!["x".into()],
            state_assumptions: vec![],
            goal: parse_relation("x^2 + 1 >= 0")?,
            bound_cert,
            sharpness: SharpnessCert::Attained {
                witness_map,
                aux_vars: vec!["s".into()],
                aux_assumptions: vec![parse_relation("s^2 + 1 = 0")?],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![],
                equality_cert: eq_cert,
            },
        };
        assert!(matches!(
            verify_sharp_parametric(&bogus, PolyLimits::default()),
            Err(SharpParamError::AuxFeasibilityCertCountMismatch {
                expected: 1,
                actual: 0
            })
        ));

        // Case 2: cert count matches, but aux_witness_map is missing key "s".
        if let SharpnessCert::Attained {
            ref mut aux_feasibility_certs,
            ..
        } = bogus.sharpness
        {
            aux_feasibility_certs.push(ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                steps: vec![L0Rule::ConstZero],
                denom_guards: vec![],
                conclusion: 0,
            });
        }
        assert!(matches!(
            verify_sharp_parametric(&bogus, PolyLimits::default()),
            Err(SharpParamError::AuxWitnessKeyMismatch(_))
        ));

        // Case 3: concrete real witness s = 0 fails aux_feasibility_cert (0^2 + 1 != 0).
        if let SharpnessCert::Attained {
            ref mut aux_witness_map,
            ..
        } = bogus.sharpness
        {
            aux_witness_map.insert("s".into(), parse("0")?);
        }
        assert!(matches!(
            verify_sharp_parametric(&bogus, PolyLimits::default()),
            Err(SharpParamError::AuxFeasibilityProofFailed { index: 0, .. })
        ));

        // Case 4: non-total aux witness (1/0) must be rejected before replay.
        if let SharpnessCert::Attained {
            ref mut aux_witness_map,
            ..
        } = bogus.sharpness
        {
            aux_witness_map.insert("s".into(), parse("1/0")?);
        }
        assert!(matches!(
            verify_sharp_parametric(&bogus, PolyLimits::default()),
            Err(SharpParamError::NonTotalAuxWitness(v)) if v == "s"
        ));
        Ok(())
    }

    #[test]
    fn negative_piecewise_regime_problem_mismatch_fails() -> Result<(), Box<dyn std::error::Error>>
    {
        let r1 = build_astra_regime_1()?;
        let r2 = build_astra_regime_2()?;

        // Mismatch 1: different state variables.
        let mut r2_diff_var = r2.clone();
        r2_diff_var.vars = vec!["v".into()];
        let pw_var = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1.clone(), r2_diff_var],
            coverage_note: "Different state var in regime 2".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&pw_var, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 1, .. })
        ));

        // Mismatch 2: different state assumptions.
        let mut r2_diff_state = r2.clone();
        r2_diff_state.state_assumptions = vec![parse_relation("u >= 0")?, parse_relation("u < 2")?];
        let pw_state = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1.clone(), r2_diff_state],
            coverage_note: "Different state domain in regime 2".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&pw_state, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 1, .. })
        ));

        // Mismatch 3: different goal operator (`<=` vs `>=`).
        let mut r2_diff_op = r2.clone();
        r2_diff_op.goal.op = RelOp::Le;
        let pw_op = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1.clone(), r2_diff_op],
            coverage_note: "Different goal op in regime 2".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&pw_op, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 1, .. })
        ));

        // Mismatch 4: different objective LHS for `>=`.
        let mut r2_diff_lhs = r2;
        r2_diff_lhs.goal.lhs = parse("(u^2 + a + 1)/(u + b)")?;
        let pw_lhs = PiecewiseSharpTheorem {
            params: vec!["a".into(), "b".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            regimes: vec![r1, r2_diff_lhs],
            coverage_note: "Different objective LHS in regime 2".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("2*b + 1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&pw_lhs, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 1, .. })
        ));

        // Mismatch 5: different objective RHS for `<=`.
        let make_le = |split_rel: &str,
                       rhs: &str|
         -> Result<SharpParametricTheorem, Box<dyn std::error::Error>> {
            let mut wm = BTreeMap::new();
            wm.insert("u".into(), parse("0")?);
            Ok(SharpParametricTheorem {
                params: vec!["a".into()],
                param_assumptions: vec![parse_relation("a > 0")?, parse_relation(split_rel)?],
                vars: vec!["u".into()],
                state_assumptions: vec![parse_relation("u >= 0")?],
                goal: Relation {
                    lhs: parse("0")?,
                    op: RelOp::Le,
                    rhs: parse(rhs)?,
                },
                bound_cert: ProofCert {
                    radical_lifts: vec![],
                    homogenization: None,
                    case_split: None,
                    steps: vec![L0Rule::SquareNonNeg(parse("u")?)],
                    denom_guards: vec![],
                    conclusion: 0,
                },
                sharpness: SharpnessCert::Attained {
                    witness_map: wm,
                    aux_vars: vec![],
                    aux_assumptions: vec![],
                    aux_witness_map: BTreeMap::new(),
                    aux_feasibility_certs: vec![],
                    feasibility_certs: vec![ProofCert {
                        radical_lifts: vec![],
                        homogenization: None,
                        case_split: None,
                        steps: vec![L0Rule::ConstZero],
                        denom_guards: vec![],
                        conclusion: 0,
                    }],
                    equality_cert: ProofCert {
                        radical_lifts: vec![],
                        homogenization: None,
                        case_split: None,
                        steps: vec![L0Rule::ConstZero],
                        denom_guards: vec![],
                        conclusion: 0,
                    },
                },
            })
        };
        let pw_le_rhs = PiecewiseSharpTheorem {
            params: vec!["a".into()],
            global_param_assumptions: vec![parse_relation("a > 0")?],
            regimes: vec![make_le("a < 1", "u^2")?, make_le("a >= 1", "u^4")?],
            coverage_note: "Different objective RHS for <= in regime 2".into(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("1")?),
        };
        assert!(matches!(
            verify_piecewise_sharp(&pw_le_rhs, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 1, .. })
        ));
        Ok(())
    }

    #[test]
    fn negative_unused_witness_symbolic_exponent_fails() -> Result<(), Box<dyn std::error::Error>> {
        // Unused state variable `v` with symbolic exponent `0^a` (or negative exponent `a^(-1)`)
        // must fail the unused-witness totality check.
        for bad_expr in ["0^a", "a^(-1)", "1/0"] {
            let mut wm = BTreeMap::new();
            wm.insert("u".into(), parse("0")?);
            wm.insert("v".into(), parse(bad_expr)?);
            let thm = SharpParametricTheorem {
                params: vec!["a".into()],
                param_assumptions: vec![parse_relation("a > 0")?],
                vars: vec!["u".into(), "v".into()],
                state_assumptions: vec![parse_relation("u >= 0")?],
                goal: parse_relation("u^2 >= 0")?,
                bound_cert: ProofCert {
                    radical_lifts: vec![],
                    homogenization: None,
                    case_split: None,
                    steps: vec![L0Rule::SquareNonNeg(parse("u")?)],
                    denom_guards: vec![],
                    conclusion: 0,
                },
                sharpness: SharpnessCert::Attained {
                    witness_map: wm,
                    aux_vars: vec![],
                    aux_assumptions: vec![],
                    aux_witness_map: BTreeMap::new(),
                    aux_feasibility_certs: vec![],
                    feasibility_certs: vec![ProofCert {
                        radical_lifts: vec![],
                        homogenization: None,
                        case_split: None,
                        steps: vec![L0Rule::ConstZero],
                        denom_guards: vec![],
                        conclusion: 0,
                    }],
                    equality_cert: ProofCert {
                        radical_lifts: vec![],
                        homogenization: None,
                        case_split: None,
                        steps: vec![L0Rule::ConstZero],
                        denom_guards: vec![],
                        conclusion: 0,
                    },
                },
            };
            assert!(matches!(
                verify_sharp_parametric(&thm, PolyLimits::default()),
                Err(SharpParamError::NonTotalUnusedWitness(v)) if v == "v"
            ));
        }
        Ok(())
    }

    fn const_zero_cert() -> ProofCert {
        ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::ConstZero],
            denom_guards: vec![],
            conclusion: 0,
        }
    }

    fn assume_cert(idx: usize) -> ProofCert {
        ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::Assume(idx)],
            denom_guards: vec![],
            conclusion: 0,
        }
    }

    /// Build a `b + 1 > 0` proof given `b > 0` at assumption index `b_idx`.
    fn b_plus_one_pos_cert(b_idx: usize) -> ProofCert {
        ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(b_idx),
                L0Rule::ConstPos(rat(1, 1)),
                L0Rule::AddNonNeg(0, 1),
            ],
            denom_guards: vec![],
            conclusion: 2,
        }
    }

    /// Build a 3-regime (`K = 3`) `ExhaustiveChainSplit` piecewise sharp theorem:
    /// Minimize `(u - a)^2` over `b <= u <= 2*b + 1` on `a > 0, b > 0` with ordered
    /// parametric thresholds `b <= 2*b + 1`.
    fn build_chain_3_theorem()
    -> Result<PartitionedPiecewiseSharpTheorem, Box<dyn std::error::Error>> {
        let params = vec!["a".into(), "b".into()];
        let global_param_assumptions = vec![parse_relation("a > 0")?, parse_relation("b > 0")?];
        let vars = vec!["u".into()];
        let state_assumptions = vec![parse_relation("u >= b")?, parse_relation("u <= 2*b + 1")?];

        // Regime 0: a <= b |- (u - a)^2 >= (b - a)^2, attained at u = b.
        let r0_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(2),                     // 0: b - a >= 0
                L0Rule::Assume(3),                     // 1: u - b >= 0
                L0Rule::SquareNonNeg(parse("u - b")?), // 2: (u - b)^2 >= 0
                L0Rule::ConstPos(rat(2, 1)),           // 3: 2 > 0
                L0Rule::MulNonNeg(1, 0),               // 4: (u - b)*(b - a) >= 0
                L0Rule::MulNonNeg(3, 4),               // 5: 2*(u - b)*(b - a) >= 0
                L0Rule::AddNonNeg(2, 5),               // 6: sum >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 - (b - a)^2")?,
                    base: Some(6),
                    ideal_terms: vec![],
                }, // 7
            ],
            denom_guards: vec![],
            conclusion: 7,
        };
        let mut r0_wm = BTreeMap::new();
        r0_wm.insert("u".into(), parse("b")?);
        let r0 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a <= b")?,
            ],
            vars: vars.clone(),
            state_assumptions: state_assumptions.clone(),
            goal: parse_relation("(u - a)^2 >= (b - a)^2")?,
            bound_cert: r0_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r0_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![const_zero_cert(), b_plus_one_pos_cert(1)],
                equality_cert: const_zero_cert(),
            },
        };

        // Regime 1: a <= 2*b + 1, b <= a |- (u - a)^2 >= 0, attained at u = a.
        // Intentionally lists upper bound first and uses canonical `b <= a` form.
        let r1_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::SquareNonNeg(parse("u - a")?)],
            denom_guards: vec![],
            conclusion: 0,
        };
        let mut r1_wm = BTreeMap::new();
        r1_wm.insert("u".into(), parse("a")?);
        let r1 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a <= 2*b + 1")?,
                parse_relation("b <= a")?,
            ],
            vars: vars.clone(),
            state_assumptions: state_assumptions.clone(),
            goal: parse_relation("(u - a)^2 >= 0")?,
            bound_cert: r1_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r1_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![assume_cert(3), assume_cert(2)],
                equality_cert: const_zero_cert(),
            },
        };

        // Regime 2: a >= 2*b + 1 |- (u - a)^2 >= (a - 2*b - 1)^2, attained at u = 2*b + 1.
        let r2_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(2),                           // 0: a - 2*b - 1 >= 0
                L0Rule::Assume(4),                           // 1: 2*b + 1 - u >= 0
                L0Rule::SquareNonNeg(parse("2*b + 1 - u")?), // 2: (2*b + 1 - u)^2 >= 0
                L0Rule::ConstPos(rat(2, 1)),                 // 3: 2 > 0
                L0Rule::MulNonNeg(1, 0),                     // 4: (2*b + 1 - u)*(a - 2*b - 1) >= 0
                L0Rule::MulNonNeg(3, 4),                     // 5: 2*(...) >= 0
                L0Rule::AddNonNeg(2, 5),                     // 6: sum >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 - (a - 2*b - 1)^2")?,
                    base: Some(6),
                    ideal_terms: vec![],
                }, // 7
            ],
            denom_guards: vec![],
            conclusion: 7,
        };
        let mut r2_wm = BTreeMap::new();
        r2_wm.insert("u".into(), parse("2*b + 1")?);
        let r2 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a >= 2*b + 1")?,
            ],
            vars,
            state_assumptions,
            goal: parse_relation("(u - a)^2 >= (a - 2*b - 1)^2")?,
            bound_cert: r2_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r2_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![b_plus_one_pos_cert(1), const_zero_cert()],
                equality_cert: const_zero_cert(),
            },
        };

        Ok(PartitionedPiecewiseSharpTheorem {
            params,
            global_param_assumptions,
            regimes: vec![r0, r1, r2],
            coverage_note: "3-phase chain partition of a across b <= 2*b + 1".into(),
            partition: PartitionCert::ExhaustiveChainSplit {
                phase_expr: parse("a")?,
                thresholds: vec![parse("b")?, parse("2*b + 1")?],
                ordering_certs: vec![b_plus_one_pos_cert(1)],
            },
        })
    }

    /// Build a 4-regime (`K = 4`) `ExhaustiveChainSplit` piecewise sharp theorem:
    /// Minimize `(u - a)^2 + (v - a)^2` over `b <= u <= 2*b`, `2*b <= v <= 3*b + 1`
    /// on `a > 0, b > 0` with ordered parametric thresholds `b <= 2*b <= 3*b + 1`,
    /// exercising all three exhaustive boundary pairs: `(<, >=)`, `(<=, >)`, `(<=, >=)`.
    fn build_chain_4_theorem()
    -> Result<PartitionedPiecewiseSharpTheorem, Box<dyn std::error::Error>> {
        let params = vec!["a".into(), "b".into()];
        let global_param_assumptions = vec![parse_relation("a > 0")?, parse_relation("b > 0")?];
        let vars = vec!["u".into(), "v".into()];
        let state_assumptions = vec![
            parse_relation("u >= b")?,
            parse_relation("u <= 2*b")?,
            parse_relation("v >= 2*b")?,
            parse_relation("v <= 3*b + 1")?,
        ];

        // Regime 0: a < b |- (u - a)^2 + (v - a)^2 >= (b - a)^2 + (2*b - a)^2, attained at (b, 2*b).
        let r0_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1),                       // 0: b > 0
                L0Rule::Assume(2),                       // 1: b - a > 0
                L0Rule::Assume(3),                       // 2: u - b >= 0
                L0Rule::Assume(5),                       // 3: v - 2*b >= 0
                L0Rule::ConstPos(rat(2, 1)),             // 4: 2 > 0
                L0Rule::AddNonNeg(1, 0),                 // 5: 2*b - a > 0
                L0Rule::SquareNonNeg(parse("u - b")?),   // 6
                L0Rule::MulNonNeg(2, 1),                 // 7: (u - b)*(b - a) >= 0
                L0Rule::MulNonNeg(4, 7),                 // 8: 2*(u - b)*(b - a) >= 0
                L0Rule::AddNonNeg(6, 8),                 // 9: u-part >= 0
                L0Rule::SquareNonNeg(parse("v - 2*b")?), // 10
                L0Rule::MulNonNeg(3, 5),                 // 11: (v - 2*b)*(2*b - a) >= 0
                L0Rule::MulNonNeg(4, 11),                // 12: 2*(v - 2*b)*(2*b - a) >= 0
                L0Rule::AddNonNeg(10, 12),               // 13: v-part >= 0
                L0Rule::AddNonNeg(9, 13),                // 14: total >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 + (v - a)^2 - ((b - a)^2 + (2*b - a)^2)")?,
                    base: Some(14),
                    ideal_terms: vec![],
                }, // 15
            ],
            denom_guards: vec![],
            conclusion: 15,
        };
        let mut r0_wm = BTreeMap::new();
        r0_wm.insert("u".into(), parse("b")?);
        r0_wm.insert("v".into(), parse("2*b")?);
        let r0 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a < b")?,
            ],
            vars: vars.clone(),
            state_assumptions: state_assumptions.clone(),
            goal: parse_relation("(u - a)^2 + (v - a)^2 >= (b - a)^2 + (2*b - a)^2")?,
            bound_cert: r0_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r0_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![
                    const_zero_cert(),
                    assume_cert(1),
                    const_zero_cert(),
                    b_plus_one_pos_cert(1),
                ],
                equality_cert: const_zero_cert(),
            },
        };

        // Regime 1: a >= b, a <= 2*b |- (u - a)^2 + (v - a)^2 >= (2*b - a)^2, attained at (a, 2*b).
        let r1_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(3),                       // 0: 2*b - a >= 0
                L0Rule::Assume(6),                       // 1: v - 2*b >= 0
                L0Rule::ConstPos(rat(2, 1)),             // 2: 2 > 0
                L0Rule::SquareNonNeg(parse("u - a")?),   // 3
                L0Rule::SquareNonNeg(parse("v - 2*b")?), // 4
                L0Rule::MulNonNeg(1, 0),                 // 5: (v - 2*b)*(2*b - a) >= 0
                L0Rule::MulNonNeg(2, 5),                 // 6: 2*(v - 2*b)*(2*b - a) >= 0
                L0Rule::AddNonNeg(4, 6),                 // 7: v-part >= 0
                L0Rule::AddNonNeg(3, 7),                 // 8: total >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 + (v - a)^2 - (2*b - a)^2")?,
                    base: Some(8),
                    ideal_terms: vec![],
                }, // 9
            ],
            denom_guards: vec![],
            conclusion: 9,
        };
        let mut r1_wm = BTreeMap::new();
        r1_wm.insert("u".into(), parse("a")?);
        r1_wm.insert("v".into(), parse("2*b")?);
        let r1 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a >= b")?,
                parse_relation("a <= 2*b")?,
            ],
            vars: vars.clone(),
            state_assumptions: state_assumptions.clone(),
            goal: parse_relation("(u - a)^2 + (v - a)^2 >= (2*b - a)^2")?,
            bound_cert: r1_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r1_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![
                    assume_cert(2),
                    assume_cert(3),
                    const_zero_cert(),
                    b_plus_one_pos_cert(1),
                ],
                equality_cert: const_zero_cert(),
            },
        };

        // Regime 2: a > 2*b, a <= 3*b + 1 |- (u - a)^2 + (v - a)^2 >= (a - 2*b)^2, attained at (2*b, a).
        let r2_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(2),                       // 0: a - 2*b > 0
                L0Rule::Assume(5),                       // 1: 2*b - u >= 0
                L0Rule::ConstPos(rat(2, 1)),             // 2: 2 > 0
                L0Rule::SquareNonNeg(parse("2*b - u")?), // 3
                L0Rule::MulNonNeg(1, 0),                 // 4: (2*b - u)*(a - 2*b) >= 0
                L0Rule::MulNonNeg(2, 4),                 // 5: 2*(2*b - u)*(a - 2*b) >= 0
                L0Rule::AddNonNeg(3, 5),                 // 6: u-part >= 0
                L0Rule::SquareNonNeg(parse("v - a")?),   // 7
                L0Rule::AddNonNeg(6, 7),                 // 8: total >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 + (v - a)^2 - (a - 2*b)^2")?,
                    base: Some(8),
                    ideal_terms: vec![],
                }, // 9
            ],
            denom_guards: vec![],
            conclusion: 9,
        };
        let mut r2_wm = BTreeMap::new();
        r2_wm.insert("u".into(), parse("2*b")?);
        r2_wm.insert("v".into(), parse("a")?);
        let r2 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a > 2*b")?,
                parse_relation("a <= 3*b + 1")?,
            ],
            vars: vars.clone(),
            state_assumptions: state_assumptions.clone(),
            goal: parse_relation("(u - a)^2 + (v - a)^2 >= (a - 2*b)^2")?,
            bound_cert: r2_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r2_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![
                    assume_cert(1),
                    const_zero_cert(),
                    assume_cert(2),
                    assume_cert(3),
                ],
                equality_cert: const_zero_cert(),
            },
        };

        // Regime 3: a >= 3*b + 1 |- (u - a)^2 + (v - a)^2 >= (a - 2*b)^2 + (a - 3*b - 1)^2,
        // attained at (2*b, 3*b + 1).
        let r3_bound = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(1),                           // 0: b > 0
                L0Rule::Assume(2),                           // 1: a - 3*b - 1 >= 0
                L0Rule::Assume(4),                           // 2: 2*b - u >= 0
                L0Rule::Assume(6),                           // 3: 3*b + 1 - v >= 0
                L0Rule::ConstPos(rat(1, 1)),                 // 4: 1 > 0
                L0Rule::ConstPos(rat(2, 1)),                 // 5: 2 > 0
                L0Rule::AddNonNeg(0, 4),                     // 6: b + 1 > 0
                L0Rule::AddNonNeg(1, 6),                     // 7: a - 2*b > 0
                L0Rule::SquareNonNeg(parse("2*b - u")?),     // 8
                L0Rule::MulNonNeg(2, 7),                     // 9: (2*b - u)*(a - 2*b) >= 0
                L0Rule::MulNonNeg(5, 9),                     // 10
                L0Rule::AddNonNeg(8, 10),                    // 11: u-part >= 0
                L0Rule::SquareNonNeg(parse("3*b + 1 - v")?), // 12
                L0Rule::MulNonNeg(3, 1),                     // 13: (3*b + 1 - v)*(a - 3*b - 1) >= 0
                L0Rule::MulNonNeg(5, 13),                    // 14
                L0Rule::AddNonNeg(12, 14),                   // 15: v-part >= 0
                L0Rule::AddNonNeg(11, 15),                   // 16: total >= 0
                L0Rule::PolyIdentity {
                    target: parse("(u - a)^2 + (v - a)^2 - ((a - 2*b)^2 + (a - 3*b - 1)^2)")?,
                    base: Some(16),
                    ideal_terms: vec![],
                }, // 17
            ],
            denom_guards: vec![],
            conclusion: 17,
        };
        let mut r3_wm = BTreeMap::new();
        r3_wm.insert("u".into(), parse("2*b")?);
        r3_wm.insert("v".into(), parse("3*b + 1")?);
        let r3 = SharpParametricTheorem {
            params: params.clone(),
            param_assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a >= 3*b + 1")?,
            ],
            vars,
            state_assumptions,
            goal: parse_relation("(u - a)^2 + (v - a)^2 >= (a - 2*b)^2 + (a - 3*b - 1)^2")?,
            bound_cert: r3_bound,
            sharpness: SharpnessCert::Attained {
                witness_map: r3_wm,
                aux_vars: vec![],
                aux_assumptions: vec![],
                aux_witness_map: BTreeMap::new(),
                aux_feasibility_certs: vec![],
                feasibility_certs: vec![
                    assume_cert(1),
                    const_zero_cert(),
                    b_plus_one_pos_cert(1),
                    const_zero_cert(),
                ],
                equality_cert: const_zero_cert(),
            },
        };

        Ok(PartitionedPiecewiseSharpTheorem {
            params,
            global_param_assumptions,
            regimes: vec![r0, r1, r2, r3],
            coverage_note: "4-phase chain partition of a across b <= 2*b <= 3*b + 1".into(),
            partition: PartitionCert::ExhaustiveChainSplit {
                phase_expr: parse("a")?,
                thresholds: vec![parse("b")?, parse("2*b")?, parse("3*b + 1")?],
                ordering_certs: vec![assume_cert(1), b_plus_one_pos_cert(1)],
            },
        })
    }

    #[test]
    fn positive_chain_split_k3_and_k4_verified() -> Result<(), Box<dyn std::error::Error>> {
        // K = 3 via both `verify_partitioned_piecewise_sharp` and `verify_piecewise_sharp_with_partition`.
        let thm3 = build_chain_3_theorem()?;
        let v3 = verify_partitioned_piecewise_sharp(&thm3, PolyLimits::default())?;
        assert_eq!(v3.evidence, EvidenceLevel::Proved);
        assert_eq!(v3.coverage, PiecewiseCoverage::ExhaustiveChainSplit);
        assert_eq!(v3.regime_verdicts.len(), 3);
        let expected_steps_3 = 3usize
            + v3.regime_verdicts
                .iter()
                .map(|rv| rv.total_steps)
                .sum::<usize>();
        assert_eq!(v3.total_steps, expected_steps_3);

        let pw3 = PiecewiseSharpTheorem {
            params: thm3.params.clone(),
            global_param_assumptions: thm3.global_param_assumptions.clone(),
            regimes: thm3.regimes.clone(),
            coverage_note: thm3.coverage_note.clone(),
            split_expr: None,
            split_threshold: None,
        };
        let v3_alt =
            verify_piecewise_sharp_with_partition(&pw3, &thm3.partition, PolyLimits::default())?;
        assert_eq!(v3_alt, v3);

        // K = 4 with mixed strict/non-strict boundaries (< vs >=, <= vs >, <= vs >=).
        let thm4 = build_chain_4_theorem()?;
        let v4 = verify_partitioned_piecewise_sharp(&thm4, PolyLimits::default())?;
        assert_eq!(v4.evidence, EvidenceLevel::Proved);
        assert_eq!(v4.coverage, PiecewiseCoverage::ExhaustiveChainSplit);
        assert_eq!(v4.regime_verdicts.len(), 4);
        let expected_steps_4 = (1usize + 3usize)
            + v4.regime_verdicts
                .iter()
                .map(|rv| rv.total_steps)
                .sum::<usize>();
        assert_eq!(v4.total_steps, expected_steps_4);
        Ok(())
    }

    #[test]
    fn negative_chain_split_inverted_thresholds_and_bad_ordering_fail()
    -> Result<(), Box<dyn std::error::Error>> {
        // 1. Inverted thresholds (tau_0 = 2*b + 1 > tau_1 = b) must fail ordering replay.
        let mut inverted = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut thresholds, ..
        } = inverted.partition
        {
            thresholds.swap(0, 1);
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&inverted, PolyLimits::default()),
            Err(SharpParamError::ThresholdOrderingProofFailed { index: 0, .. })
        ));

        // 2. Wrong ordering_certs count (0 instead of 1, and 2 instead of 1).
        let mut too_few_certs = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut ordering_certs,
            ..
        } = too_few_certs.partition
        {
            ordering_certs.clear();
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&too_few_certs, PolyLimits::default()),
            Err(SharpParamError::OrderingCertCountMismatch {
                expected: 1,
                actual: 0
            })
        ));

        let mut too_many_certs = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut ordering_certs,
            ..
        } = too_many_certs.partition
        {
            ordering_certs.push(b_plus_one_pos_cert(1));
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&too_many_certs, PolyLimits::default()),
            Err(SharpParamError::OrderingCertCountMismatch {
                expected: 1,
                actual: 2
            })
        ));

        // 3. Identical adjacent thresholds (b, b) must be rejected.
        let mut dup_thresholds = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut thresholds,
            ref mut ordering_certs,
            ..
        } = dup_thresholds.partition
        {
            thresholds[1] = parse("b")?;
            ordering_certs[0] = const_zero_cert();
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&dup_thresholds, PolyLimits::default()),
            Err(SharpParamError::InvalidSplitExpr(_))
        ));
        Ok(())
    }

    #[test]
    fn negative_chain_split_missing_bounds_and_boundary_gaps_fail()
    -> Result<(), Box<dyn std::error::Error>> {
        // 1. Interior regime missing its upper bound (a <= 2*b + 1).
        let mut missing_upper = build_chain_3_theorem()?;
        missing_upper.regimes[1].param_assumptions.remove(2);
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&missing_upper, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // 2. Interior regime missing its lower bound (b <= a).
        let mut missing_lower = build_chain_3_theorem()?;
        missing_lower.regimes[1].param_assumptions.remove(3);
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&missing_lower, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // 3. Interior regime duplicating lower bound instead of providing upper bound.
        let mut dup_lower = build_chain_3_theorem()?;
        dup_lower.regimes[1].param_assumptions[2] = parse_relation("a >= b")?;
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&dup_lower, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // 4. Strict-strict boundary gap (`a < b` paired with `a > b`) at boundary 0.
        let mut strict_gap = build_chain_4_theorem()?;
        strict_gap.regimes[1].param_assumptions[2] = parse_relation("a > b")?;
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&strict_gap, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // 5. Extra narrowing assumption on last regime (`a <= 100`).
        let mut extra_narrow = build_chain_3_theorem()?;
        extra_narrow.regimes[2]
            .param_assumptions
            .push(parse_relation("a <= 100")?);
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&extra_narrow, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));
        Ok(())
    }

    #[test]
    fn negative_chain_split_scope_objective_and_arity_fail()
    -> Result<(), Box<dyn std::error::Error>> {
        // 1. Threshold referencing a state variable (`u`) must fail scope check.
        let mut state_in_threshold = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut thresholds, ..
        } = state_in_threshold.partition
        {
            thresholds[0] = parse("u")?;
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&state_in_threshold, PolyLimits::default()),
            Err(SharpParamError::OutOfScopeVariable(v, "thresholds")) if v == "u"
        ));

        // 2. Phase expression referencing a state variable (`u`) must fail scope check.
        let mut state_in_phase = build_chain_3_theorem()?;
        if let PartitionCert::ExhaustiveChainSplit {
            ref mut phase_expr, ..
        } = state_in_phase.partition
        {
            *phase_expr = parse("u")?;
        }
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&state_in_phase, PolyLimits::default()),
            Err(SharpParamError::OutOfScopeVariable(v, "phase_expr")) if v == "u"
        ));

        // 3. Mismatched regime objective in regime 2.
        let mut mismatched_obj = build_chain_3_theorem()?;
        mismatched_obj.regimes[2].goal.lhs = parse("(u - a)^2 + 1")?;
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&mismatched_obj, PolyLimits::default()),
            Err(SharpParamError::RegimeProblemMismatch { index: 2, .. })
        ));

        // 4. Fewer than 3 regimes (K = 2) with ExhaustiveChainSplit must fail.
        let mut too_few_regimes = build_chain_3_theorem()?;
        too_few_regimes.regimes.pop();
        assert!(matches!(
            verify_partitioned_piecewise_sharp(&too_few_regimes, PolyLimits::default()),
            Err(SharpParamError::RegimeCoverageGap(_))
        ));

        // 5. Conflicting split_expr on PiecewiseSharpTheorem with ExhaustiveChainSplit.
        let thm3 = build_chain_3_theorem()?;
        let conflicting_pw = PiecewiseSharpTheorem {
            params: thm3.params.clone(),
            global_param_assumptions: thm3.global_param_assumptions.clone(),
            regimes: thm3.regimes.clone(),
            coverage_note: thm3.coverage_note.clone(),
            split_expr: Some(parse("a")?),
            split_threshold: Some(parse("b")?),
        };
        assert!(matches!(
            verify_piecewise_sharp_with_partition(
                &conflicting_pw,
                &thm3.partition,
                PolyLimits::default()
            ),
            Err(SharpParamError::InvalidSplitExpr(_))
        ));
        Ok(())
    }
}
