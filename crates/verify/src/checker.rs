//! Independent L0 DAG proof verifier and exact counterexample verifier.
//! 100% pure Rust, zero C dependencies.

use crate::model::{CounterexampleCert, Homogenization, L0Rule, Problem, ProofCert};
use expr::{EvalError, Expr, Interval, Poly, PolyError, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

const MAX_CERT_STEPS: usize = 50_000;
const MAX_CASE_SPLIT_DEPTH: usize = 6;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum VerifyError {
    #[error("certificate exceeds maximum step limit {MAX_CERT_STEPS}")]
    TooManySteps,
    #[error("invalid step reference {0} at step {1}")]
    InvalidStepRef(usize, usize),
    #[error("invalid assumption index {0}")]
    InvalidAssumptionIndex(usize),
    #[error("undeclared or duplicate problem variable '{0}'")]
    InvalidVariable(String),
    #[error("invalid radical lift index {0}")]
    InvalidRadicalLift(usize),
    #[error("radical lift variable '{0}' is not fresh")]
    NonFreshRadicalVar(String),
    #[error("radical lift {0} requires a Ge or Gt step proving radicand >= 0")]
    RadicalNotNonNeg(usize),
    #[error("constant {0} is not strictly positive")]
    ConstantNotPositive(String),
    #[error("rule requires Ge or Gt premise at step {0}")]
    ExpectedNonNeg(usize),
    #[error("rule requires strict Gt premise at step {0}")]
    ExpectedStrictPos(usize),
    #[error("rule requires Eq premise at step {0}")]
    ExpectedEq(usize),
    #[error("polynomial identity check failed at step {0}")]
    PolyIdentityMismatch(usize),
    #[error("positive factor division mismatch at step {0}")]
    DivPosFactorMismatch(usize),
    #[error("missing or invalid denominator well-definedness guard for '{0}'")]
    MissingDenomGuard(String),
    #[error("homogenization invalid: {0}")]
    InvalidHomogenization(String),
    #[error("case split invalid: {0}")]
    InvalidCaseSplit(String),
    #[error("conclusion step {0} does not match goal")]
    ConclusionMismatch(usize),
    #[error("transcendental expressions are unsupported in L0 verifier")]
    UnsupportedTranscendental,
    #[error("polynomial error: {0}")]
    Poly(#[from] PolyError),
    #[error("evaluation error: {0}")]
    Eval(#[from] EvalError),
    #[error("counterexample missing variable '{0}'")]
    MissingVariable(String),
    #[error("counterexample violates assumption {0}")]
    CounterexampleViolatesAssumption(usize),
    #[error("counterexample does not violate goal")]
    CounterexampleDoesNotViolateGoal,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Fact {
    Eq(Poly),
    Ge(Poly),
    Gt(Poly),
    Ne(Poly),
}

impl Fact {
    fn as_poly(&self) -> &Poly {
        match self {
            Self::Eq(p) | Self::Ge(p) | Self::Gt(p) | Self::Ne(p) => p,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DenomSign {
    Pos,
    Neg,
    NonZero,
}

/// Apply all declared radical/power-root lifts (`sqrt(A)` or `A^(p/k)` -> `var` or `var^p`).
fn apply_radical_lifts(expr: &Expr, cert: &ProofCert) -> Expr {
    let mut current = expr.clone();
    for lift in &cert.radical_lifts {
        current = current.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    current
}

/// Determine the verified sign of denominator `q_poly` from `facts` and `denom_guards`.
fn lookup_denom_sign(
    q_expr: &Expr,
    q_poly: &Poly,
    facts: &[Fact],
    cert: &ProofCert,
    limits: PolyLimits,
) -> Option<DenomSign> {
    if let Some(c) = q_poly.as_constant() {
        if c.is_positive() {
            return Some(DenomSign::Pos);
        }
        if c.is_negative() {
            return Some(DenomSign::Neg);
        }
        return None;
    }
    // Check explicit denom_guards matching either the raw expression or lifted polynomial.
    for (guard_expr, step_id) in &cert.denom_guards {
        let Some(fact) = facts.get(*step_id) else {
            continue;
        };
        let lifted_guard = apply_radical_lifts(guard_expr, cert);
        let guard_matches_expr = guard_expr == q_expr || &lifted_guard == q_expr;
        let guard_poly = Poly::from_expr(&lifted_guard, limits).ok();
        let guard_matches_poly = guard_poly.as_ref() == Some(q_poly);
        if !guard_matches_expr && !guard_matches_poly {
            continue;
        }
        match fact {
            Fact::Gt(p) if p == q_poly => return Some(DenomSign::Pos),
            Fact::Gt(p) if p == &q_poly.neg() => return Some(DenomSign::Neg),
            Fact::Ne(p) if p == q_poly || p == &q_poly.neg() => return Some(DenomSign::NonZero),
            _ => {}
        }
    }
    None
}

/// Reduce a rational expression `e` to `(num, den, den_sign)` while checking EVERY
/// syntactic denominator has a valid guard in `facts`.
fn checked_rational_form(
    e: &Expr,
    facts: &[Fact],
    cert: &ProofCert,
    limits: PolyLimits,
    require_strict_sign: bool,
) -> Result<(Poly, Poly, DenomSign), VerifyError> {
    let lifted = apply_radical_lifts(e, cert);
    if lifted.has_transcendental() {
        return Err(VerifyError::UnsupportedTranscendental);
    }
    // Verify every syntactic denominator appearing in `lifted`.
    for d in lifted.denominators() {
        let (dn, dd) = Poly::rational_from_expr(&d, limits)?;
        let n_sign = lookup_denom_sign(&d, &dn, facts, cert, limits);
        let sign = if dd == Poly::one() {
            n_sign
        } else {
            let d_sign = lookup_denom_sign(&dd.to_expr(), &dd, facts, cert, limits);
            match (n_sign, d_sign) {
                (Some(DenomSign::Pos), Some(DenomSign::Pos))
                | (Some(DenomSign::Neg), Some(DenomSign::Neg)) => Some(DenomSign::Pos),
                (Some(DenomSign::Pos), Some(DenomSign::Neg))
                | (Some(DenomSign::Neg), Some(DenomSign::Pos)) => Some(DenomSign::Neg),
                (Some(_), Some(_)) => Some(DenomSign::NonZero),
                _ => None,
            }
        };
        match (sign, require_strict_sign) {
            (Some(DenomSign::Pos | DenomSign::Neg), _) => {}
            (Some(DenomSign::NonZero), false) => {}
            _ => return Err(VerifyError::MissingDenomGuard(d.to_string())),
        }
    }
    let (num, den) = Poly::rational_from_expr(&lifted, limits)?;
    let den_sign = infer_product_sign(&lifted, facts, cert, limits, require_strict_sign)?;
    Ok((num, den, den_sign))
}

/// Compute exact sign of the denominator produced by `Poly::rational_from_expr`.
fn infer_product_sign(
    e: &Expr,
    facts: &[Fact],
    cert: &ProofCert,
    limits: PolyLimits,
    require_strict_sign: bool,
) -> Result<DenomSign, VerifyError> {
    fn mul_sign(a: DenomSign, b: DenomSign) -> DenomSign {
        match (a, b) {
            (DenomSign::Pos, DenomSign::Pos) | (DenomSign::Neg, DenomSign::Neg) => DenomSign::Pos,
            (DenomSign::Pos, DenomSign::Neg) | (DenomSign::Neg, DenomSign::Pos) => DenomSign::Neg,
            _ => DenomSign::NonZero,
        }
    }

    match e {
        Expr::Num(_) | Expr::Var(_) => Ok(DenomSign::Pos),
        Expr::Neg(a) => infer_product_sign(a, facts, cert, limits, require_strict_sign),
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let (_, d1) = Poly::rational_from_expr(a, limits)?;
            let (_, d2) = Poly::rational_from_expr(b, limits)?;
            let s1 = infer_product_sign(a, facts, cert, limits, require_strict_sign)?;
            if d1 == d2 {
                Ok(s1)
            } else {
                let s2 = infer_product_sign(b, facts, cert, limits, require_strict_sign)?;
                Ok(mul_sign(s1, s2))
            }
        }
        Expr::Mul(a, b) => {
            let s1 = infer_product_sign(a, facts, cert, limits, require_strict_sign)?;
            let s2 = infer_product_sign(b, facts, cert, limits, require_strict_sign)?;
            Ok(mul_sign(s1, s2))
        }
        Expr::Div(a, b) => {
            let s1 = infer_product_sign(a, facts, cert, limits, require_strict_sign)?;
            let (n2, _) = Poly::rational_from_expr(b, limits)?;
            // Sign of `b`'s numerator: if `b` itself is a polynomial, n2 == b_poly.
            let b_sign = lookup_denom_sign(b, &n2, facts, cert, limits)
                .ok_or_else(|| VerifyError::MissingDenomGuard(b.to_string()))?;
            if require_strict_sign && b_sign == DenomSign::NonZero {
                return Err(VerifyError::MissingDenomGuard(b.to_string()));
            }
            Ok(mul_sign(s1, b_sign))
        }
        Expr::Pow(base, exp) => {
            let e_poly = Poly::from_expr(exp, limits)?;
            let Some(c) = e_poly.as_constant() else {
                return Err(VerifyError::Poly(PolyError::NotAPolynomial(
                    "non-constant exponent".to_string(),
                )));
            };
            let abs_e = c.numer().magnitude().clone();
            let is_even = (&abs_e % 2u32).is_zero();
            if c.is_negative() {
                let (nb, _) = Poly::rational_from_expr(base, limits)?;
                let b_sign = lookup_denom_sign(base, &nb, facts, cert, limits)
                    .ok_or_else(|| VerifyError::MissingDenomGuard(base.to_string()))?;
                if require_strict_sign && b_sign == DenomSign::NonZero && !is_even {
                    return Err(VerifyError::MissingDenomGuard(base.to_string()));
                }
                if is_even {
                    Ok(DenomSign::Pos)
                } else {
                    Ok(b_sign)
                }
            } else {
                let sb = infer_product_sign(base, facts, cert, limits, require_strict_sign)?;
                if is_even { Ok(DenomSign::Pos) } else { Ok(sb) }
            }
        }
        Expr::Call(name, _) => Err(VerifyError::Poly(PolyError::NotAPolynomial(name.clone()))),
    }
}

/// Convert a relation `lhs op rhs` into a normalized polynomial `Fact`
/// after verifying all denominators.
fn relation_to_fact(
    rel: &Relation,
    facts: &[Fact],
    cert: &ProofCert,
    limits: PolyLimits,
) -> Result<Fact, VerifyError> {
    let is_ineq = matches!(rel.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt);
    let (n1, d1, s1) = checked_rational_form(&rel.lhs, facts, cert, limits, is_ineq)?;
    let (n2, d2, s2) = checked_rational_form(&rel.rhs, facts, cert, limits, is_ineq)?;
    let diff = n1.mul(&d2, limits)?.sub(&n2.mul(&d1, limits)?, limits)?;
    let prod_sign = match (s1, s2) {
        (DenomSign::Pos, DenomSign::Pos) | (DenomSign::Neg, DenomSign::Neg) => DenomSign::Pos,
        (DenomSign::Pos, DenomSign::Neg) | (DenomSign::Neg, DenomSign::Pos) => DenomSign::Neg,
        _ => DenomSign::NonZero,
    };
    let signed_diff = match prod_sign {
        DenomSign::Pos => diff,
        DenomSign::Neg => diff.neg(),
        DenomSign::NonZero => {
            if is_ineq {
                return Err(VerifyError::MissingDenomGuard(rel.to_string()));
            }
            diff
        }
    };
    Ok(match rel.op {
        RelOp::Eq => Fact::Eq(signed_diff),
        RelOp::Ne => Fact::Ne(signed_diff),
        RelOp::Ge => Fact::Ge(signed_diff),
        RelOp::Gt => Fact::Gt(signed_diff),
        RelOp::Le => Fact::Ge(signed_diff.neg()),
        RelOp::Lt => Fact::Gt(signed_diff.neg()),
    })
}

/// Validate a homogenization declaration on `problem`.
fn validate_homogenization(
    problem: &Problem,
    homog: &Homogenization,
    facts: &[Fact],
    cert: &ProofCert,
    limits: PolyLimits,
) -> Result<Poly, VerifyError> {
    if homog
        .scale_sum
        .free_vars()
        .iter()
        .any(|v| !problem.variables.contains(v))
    {
        return Err(VerifyError::InvalidHomogenization(
            "scale uses an auxiliary variable".into(),
        ));
    }
    let scale_poly = Poly::from_expr(&homog.scale_sum, limits)?;
    let mut sum_sq = Poly::zero();
    for v in &problem.variables {
        sum_sq = sum_sq.add(&Poly::var(v).pow(2, limits)?, limits)?;
    }
    let is_unit_sphere = !problem.variables.is_empty() && scale_poly == sum_sq;
    if scale_poly.is_homogeneous() != Some(1) && !is_unit_sphere {
        return Err(VerifyError::InvalidHomogenization(
            "scale_sum must be homogeneous of degree 1 or sum of squares of all variables"
                .to_string(),
        ));
    }
    // Compute exact integer scaling weights under `x_i -> t^L * x_i` (`L = 12`, divisible by 2,3,4,6):
    // - Each problem variable has weight `L`.
    // - Each radical lift `r = (n/d)^(1/deg)` has weight `(w(n) - w(d)) / deg` when `n` and `d` are
    //   weighted-homogeneous and `deg | (w(n) - w(d))`.
    let base_w: i64 = 12;
    let mut var_weights: BTreeMap<String, i64> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), base_w))
        .collect();
    let weighted_homog_deg = |p: &Poly, weights: &BTreeMap<String, i64>| -> Option<i64> {
        if p.is_zero() {
            return Some(0);
        }
        let mut expected: Option<i64> = None;
        for m in p.terms().keys() {
            let mut d: i64 = 0;
            for (v, &e) in m.powers() {
                let w = *weights.get(v)?;
                d = d.checked_add(w.checked_mul(i64::from(e))?)?;
            }
            match expected {
                None => expected = Some(d),
                Some(prev) if prev != d => return None,
                Some(_) => {}
            }
        }
        expected
    };
    for lift in &cert.radical_lifts {
        let rad_lifted = apply_radical_lifts(&lift.radicand, cert);
        let (rn, rd) = Poly::rational_from_expr(&rad_lifted, limits)?;
        let wn = weighted_homog_deg(&rn, &var_weights).ok_or_else(|| {
            VerifyError::InvalidHomogenization(format!(
                "non-homogeneous radical lift numerator: {}",
                lift.radicand
            ))
        })?;
        let wd = weighted_homog_deg(&rd, &var_weights).ok_or_else(|| {
            VerifyError::InvalidHomogenization(format!(
                "non-homogeneous radical lift denominator: {}",
                lift.radicand
            ))
        })?;
        let deg_i = i64::from(lift.degree);
        let delta = wn
            .checked_sub(wd)
            .ok_or_else(|| VerifyError::InvalidHomogenization("weight overflow".into()))?;
        if delta % deg_i != 0 {
            return Err(VerifyError::InvalidHomogenization(format!(
                "radical lift degree incompatible with homogenization: {}",
                lift.radicand
            )));
        }
        var_weights.insert(lift.var.clone(), delta / deg_i);
    }

    // A nested denominator can disappear when fractions cancel. Its domain
    // must still be invariant under positive scaling.
    let check_domain = |e: &Expr| -> Result<(), VerifyError> {
        for d in e.denominators() {
            let (n, q) = Poly::rational_from_expr(&d, limits)?;
            if weighted_homog_deg(&n, &var_weights).is_none()
                || weighted_homog_deg(&q, &var_weights).is_none()
            {
                return Err(VerifyError::InvalidHomogenization(
                    "non-homogeneous denominator".into(),
                ));
            }
        }
        Ok(())
    };
    for lift in &cert.radical_lifts {
        check_domain(&apply_radical_lifts(&lift.radicand, cert))?;
    }
    // Check that every assumption and the goal are weighted-homogeneous in `problem.variables`.
    // (For rational expressions `n/d`, both `n` and `d` must be weighted-homogeneous.)
    let check_rel_homog = |rel: &Relation| -> Result<(), VerifyError> {
        let l = apply_radical_lifts(&rel.lhs, cert);
        let r = apply_radical_lifts(&rel.rhs, cert);
        check_domain(&l)?;
        check_domain(&r)?;
        let (n1, d1) = Poly::rational_from_expr(&l, limits)?;
        let (n2, d2) = Poly::rational_from_expr(&r, limits)?;
        let diff = n1.mul(&d2, limits)?.sub(&n2.mul(&d1, limits)?, limits)?;
        if weighted_homog_deg(&diff, &var_weights).is_none()
            || weighted_homog_deg(&d1, &var_weights).is_none()
            || weighted_homog_deg(&d2, &var_weights).is_none()
        {
            return Err(VerifyError::InvalidHomogenization(format!(
                "non-homogeneous relation: {rel}"
            )));
        }
        Ok(())
    };
    for a in &problem.assumptions {
        check_rel_homog(a)?;
    }
    check_rel_homog(&problem.goal)?;

    // Either scale_sum > 0 is proved, OR origin must be checked explicitly.
    if let Some(pos_step) = homog.pos_sum_step {
        match facts.get(pos_step) {
            Some(Fact::Gt(p)) if p == &scale_poly => return Ok(scale_poly),
            _ => {
                return Err(VerifyError::InvalidHomogenization(
                    "pos_sum_step does not prove scale_sum > 0".to_string(),
                ));
            }
        }
    }
    if !homog.check_origin {
        return Err(VerifyError::InvalidHomogenization(
            "missing pos_sum_step and check_origin is false".to_string(),
        ));
    }
    // Normalization must reach every nonzero ray. On the nonnegative
    // orthant, a positive linear combination must include every coordinate.
    if !is_unit_sphere {
        let supported = scale_poly.terms().len() == problem.variables.len()
            && scale_poly.terms().values().all(Signed::is_positive)
            && problem.variables.iter().all(|v| {
                let x = Poly::var(v);
                facts.iter().any(|f| matches!(f, Fact::Ge(p) | Fact::Gt(p) if p == &x))
                    || problem.assumptions.iter().any(|a|
                        matches!(relation_to_fact(a, facts, cert, limits), Ok(Fact::Ge(p) | Fact::Gt(p)) if p == x))
            });
        if !supported {
            return Err(VerifyError::InvalidHomogenization(
                "scale not proved positive away from origin".into(),
            ));
        }
    }
    // Check origin x_i = 0: if all assumptions hold at origin, goal MUST be well-defined and hold!
    let zero_env: BTreeMap<String, Interval> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), Interval::point(BigRational::zero())))
        .collect();
    let mut origin_assumptions_hold = true;
    for a in &problem.assumptions {
        match eval_relation_interval(a, &zero_env, 64) {
            Ok(Some(true)) => {}
            Ok(Some(false)) => {
                origin_assumptions_hold = false;
                break;
            }
            _ => {
                return Err(VerifyError::InvalidHomogenization(
                    "indeterminate assumption at origin".into(),
                ));
            }
        }
    }
    if origin_assumptions_hold {
        // Goal must be well-defined (no 0/0) and hold at origin!
        for d in problem
            .goal
            .lhs
            .denominators()
            .into_iter()
            .chain(problem.goal.rhs.denominators())
        {
            let iv = d.eval_interval(&zero_env, 64).map_err(|_| {
                VerifyError::InvalidHomogenization("goal denominator undefined at origin".into())
            })?;
            if iv.contains_zero() {
                return Err(VerifyError::InvalidHomogenization(
                    "goal denominator vanishes at origin".into(),
                ));
            }
        }
        match eval_relation_interval(&problem.goal, &zero_env, 64) {
            Ok(Some(true)) => {}
            _ => {
                return Err(VerifyError::InvalidHomogenization(
                    "goal does not hold at origin".into(),
                ));
            }
        }
    }
    Ok(scale_poly)
}

fn get_fact(id: usize, step_idx: usize, facts: &[Fact]) -> Result<&Fact, VerifyError> {
    if id >= step_idx {
        return Err(VerifyError::InvalidStepRef(id, step_idx));
    }
    facts
        .get(id)
        .ok_or(VerifyError::InvalidStepRef(id, step_idx))
}

/// Replay and verify an L0 DAG proof certificate against `problem`.
/// Returns `Ok(())` ONLY if every step, denominator guard, radical lift, and conclusion is exact.
pub fn verify_proof(
    problem: &Problem,
    cert: &ProofCert,
    limits: PolyLimits,
) -> Result<(), VerifyError> {
    validate_variables(problem)?;
    let mut total_steps = 0usize;
    verify_proof_inner(problem, cert, limits, 0, &mut total_steps).or_else(|original| {
        // Retry only the deterministic equality substitution. Never accept a
        // replacement goal supplied by the prover.
        let reduced = problem.fixed_power_goal().ok_or(original)?;
        verify_proof_inner(&reduced, cert, limits, 0, &mut 0)
    })
}

fn validate_variables(problem: &Problem) -> Result<(), VerifyError> {
    let mut vars = BTreeSet::new();
    for v in &problem.variables {
        if !vars.insert(v.as_str()) {
            return Err(VerifyError::InvalidVariable(v.clone()));
        }
    }
    for rel in problem.assumptions.iter().chain([&problem.goal]) {
        for v in rel.lhs.free_vars().into_iter().chain(rel.rhs.free_vars()) {
            if !vars.contains(v.as_str()) {
                return Err(VerifyError::InvalidVariable(v));
            }
        }
    }
    Ok(())
}

/// Return the signed numerator, positive denominator and strictness of a checked root.
fn check_root(
    idx: usize,
    cert: &ProofCert,
    facts: &[Fact],
    limits: PolyLimits,
) -> Result<(Poly, Poly, bool), VerifyError> {
    let lift = cert
        .radical_lifts
        .get(idx)
        .ok_or(VerifyError::InvalidRadicalLift(idx))?;
    let (n, d, sign) = checked_rational_form(&lift.radicand, facts, cert, limits, true)?;
    let (n, d) = match sign {
        DenomSign::Pos => (n, d),
        DenomSign::Neg => (n.neg(), d.neg()),
        DenomSign::NonZero => return Err(VerifyError::RadicalNotNonNeg(idx)),
    };
    let strict = match get_fact(lift.nonneg_step, facts.len(), facts)? {
        Fact::Gt(p) if p == &n => true,
        Fact::Ge(p) if p == &n => false,
        _ => return Err(VerifyError::RadicalNotNonNeg(idx)),
    };
    Ok((n, d, strict))
}

fn substitute_abs_in_relation(rel: &Relation, target_arg: &Expr, replacement: &Expr) -> Relation {
    Relation {
        lhs: rel.lhs.replace_abs(target_arg, replacement),
        op: rel.op,
        rhs: rel.rhs.replace_abs(target_arg, replacement),
    }
}

fn verify_proof_inner(
    problem: &Problem,
    cert: &ProofCert,
    limits: PolyLimits,
    depth: usize,
    total_steps: &mut usize,
) -> Result<(), VerifyError> {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return Err(VerifyError::UnsupportedTranscendental);
    }

    if let Some(cs) = &cert.case_split {
        if depth >= MAX_CASE_SPLIT_DEPTH {
            return Err(VerifyError::InvalidCaseSplit(
                "maximum case-split depth exceeded".to_string(),
            ));
        }
        if cs.split_expr.has_transcendental()
            || cs.split_expr.has_abs()
            || !cs.split_expr.denominators().is_empty()
        {
            return Err(VerifyError::InvalidCaseSplit(
                "split_expr must be a total polynomial without denominators or abs".to_string(),
            ));
        }
        // Verify `split_expr` is a valid polynomial in `problem.variables` (total on R^n).
        let _ = Poly::from_expr(&cs.split_expr, limits)?;
        let allowed_vars: BTreeSet<&str> = problem.variables.iter().map(String::as_str).collect();
        for v in cs.split_expr.free_vars() {
            if !allowed_vars.contains(v.as_str()) {
                return Err(VerifyError::InvalidCaseSplit(format!(
                    "split_expr references unknown variable '{v}'"
                )));
            }
        }

        let neg_split = Expr::mk_neg(cs.split_expr.clone());

        let mut nonneg_assums: Vec<Relation> = problem
            .assumptions
            .iter()
            .map(|a| substitute_abs_in_relation(a, &cs.split_expr, &cs.split_expr))
            .collect();
        nonneg_assums.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: nonneg_assums,
            goal: substitute_abs_in_relation(&problem.goal, &cs.split_expr, &cs.split_expr),
        };

        let mut nonpos_assums: Vec<Relation> = problem
            .assumptions
            .iter()
            .map(|a| substitute_abs_in_relation(a, &cs.split_expr, &neg_split))
            .collect();
        nonpos_assums.push(Relation {
            lhs: neg_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: nonpos_assums,
            goal: substitute_abs_in_relation(&problem.goal, &cs.split_expr, &neg_split),
        };

        verify_proof_inner(
            &nonneg_prob,
            &cs.nonneg_branch,
            limits,
            depth + 1,
            total_steps,
        )?;
        verify_proof_inner(
            &nonpos_prob,
            &cs.nonpos_branch,
            limits,
            depth + 1,
            total_steps,
        )?;
        return Ok(());
    }

    *total_steps = total_steps.saturating_add(cert.steps.len());
    if *total_steps > MAX_CERT_STEPS {
        return Err(VerifyError::TooManySteps);
    }

    // Validate radical lift variable freshness.
    let mut used_vars: BTreeSet<String> = problem.variables.iter().cloned().collect();
    for (idx, lift) in cert.radical_lifts.iter().enumerate() {
        if !(2..=8).contains(&lift.degree) || !lift.radicand.free_vars().is_subset(&used_vars) {
            return Err(VerifyError::InvalidRadicalLift(idx));
        }
        if !used_vars.insert(lift.var.clone()) {
            return Err(VerifyError::NonFreshRadicalVar(lift.var.clone()));
        }
    }

    let mut facts: Vec<Fact> = Vec::with_capacity(cert.steps.len());

    for (step_idx, rule) in cert.steps.iter().enumerate() {
        let fact = match rule {
            L0Rule::Assume(idx) => {
                let rel = problem
                    .assumptions
                    .get(*idx)
                    .ok_or(VerifyError::InvalidAssumptionIndex(*idx))?;
                relation_to_fact(rel, &facts, cert, limits)?
            }
            L0Rule::ConstPos(c) => {
                if !c.is_positive() {
                    return Err(VerifyError::ConstantNotPositive(c.to_string()));
                }
                Fact::Gt(Poly::constant(c.clone()))
            }
            L0Rule::ConstZero => Fact::Eq(Poly::zero()),
            L0Rule::SquareNonNeg(e) => {
                let p = Poly::from_expr(&apply_radical_lifts(e, cert), limits)?;
                Fact::Ge(p.mul(&p, limits)?)
            }
            L0Rule::AddNonNeg(a, b) => {
                let fa = get_fact(*a, step_idx, &facts)?;
                let fb = get_fact(*b, step_idx, &facts)?;
                match (fa, fb) {
                    (Fact::Ge(pa), Fact::Ge(pb)) => Fact::Ge(pa.add(pb, limits)?),
                    (Fact::Gt(pa), Fact::Ge(pb))
                    | (Fact::Ge(pa), Fact::Gt(pb))
                    | (Fact::Gt(pa), Fact::Gt(pb)) => Fact::Gt(pa.add(pb, limits)?),
                    (Fact::Eq(_) | Fact::Ne(_), _) => return Err(VerifyError::ExpectedNonNeg(*a)),
                    (_, Fact::Eq(_) | Fact::Ne(_)) => return Err(VerifyError::ExpectedNonNeg(*b)),
                }
            }
            L0Rule::MulNonNeg(a, b) => {
                let fa = get_fact(*a, step_idx, &facts)?;
                let fb = get_fact(*b, step_idx, &facts)?;
                match (fa, fb) {
                    (Fact::Ge(pa) | Fact::Gt(pa), Fact::Ge(pb) | Fact::Gt(pb)) => {
                        Fact::Ge(pa.mul(pb, limits)?)
                    }
                    (Fact::Eq(_) | Fact::Ne(_), _) => return Err(VerifyError::ExpectedNonNeg(*a)),
                    (_, Fact::Eq(_) | Fact::Ne(_)) => return Err(VerifyError::ExpectedNonNeg(*b)),
                }
            }
            L0Rule::MulPos(a, b) => {
                let fa = get_fact(*a, step_idx, &facts)?;
                let fb = get_fact(*b, step_idx, &facts)?;
                match (fa, fb) {
                    (Fact::Gt(pa), Fact::Gt(pb)) => Fact::Gt(pa.mul(pb, limits)?),
                    (Fact::Gt(pa) | Fact::Ne(pa), Fact::Gt(pb) | Fact::Ne(pb)) => {
                        Fact::Ne(pa.mul(pb, limits)?)
                    }
                    (Fact::Gt(_) | Fact::Ne(_), _) => {
                        return Err(VerifyError::ExpectedStrictPos(*b));
                    }
                    _ => return Err(VerifyError::ExpectedStrictPos(*a)),
                }
            }
            L0Rule::WeakenGtToGe(a) => match get_fact(*a, step_idx, &facts)? {
                Fact::Gt(p) => Fact::Ge(p.clone()),
                _ => return Err(VerifyError::ExpectedStrictPos(*a)),
            },
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => {
                let target_poly = Poly::from_expr(&apply_radical_lifts(target, cert), limits)?;
                let mut ideal_sum = Poly::zero();
                for (coeff_expr, eq_step) in ideal_terms {
                    let h = Poly::from_expr(&apply_radical_lifts(coeff_expr, cert), limits)?;
                    let Fact::Eq(eq_poly) = get_fact(*eq_step, step_idx, &facts)? else {
                        return Err(VerifyError::ExpectedEq(*eq_step));
                    };
                    ideal_sum = ideal_sum.add(&h.mul(eq_poly, limits)?, limits)?;
                }
                if let Some(base_id) = base {
                    let base_fact = get_fact(*base_id, step_idx, &facts)?;
                    let diff = target_poly.sub(base_fact.as_poly(), limits)?;
                    if diff != ideal_sum {
                        return Err(VerifyError::PolyIdentityMismatch(step_idx));
                    }
                    match base_fact {
                        Fact::Eq(_) => Fact::Eq(target_poly),
                        Fact::Ge(_) => Fact::Ge(target_poly),
                        Fact::Gt(_) => Fact::Gt(target_poly),
                        Fact::Ne(_) => Fact::Ne(target_poly),
                    }
                } else {
                    if target_poly != ideal_sum {
                        return Err(VerifyError::PolyIdentityMismatch(step_idx));
                    }
                    Fact::Eq(target_poly)
                }
            }
            L0Rule::InvertPos(a) => match get_fact(*a, step_idx, &facts)? {
                Fact::Gt(p) => Fact::Ne(p.clone()),
                _ => return Err(VerifyError::ExpectedStrictPos(*a)),
            },
            L0Rule::InvertNeg(a) => match get_fact(*a, step_idx, &facts)? {
                Fact::Gt(p) => Fact::Ne(p.neg()),
                _ => return Err(VerifyError::ExpectedStrictPos(*a)),
            },
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => {
                let prod_fact = get_fact(*product_step, step_idx, &facts)?;
                let Fact::Gt(m_poly) = get_fact(*pos_factor_step, step_idx, &facts)? else {
                    return Err(VerifyError::ExpectedStrictPos(*pos_factor_step));
                };
                let q_poly = Poly::from_expr(&apply_radical_lifts(quotient, cert), limits)?;
                let expected = m_poly.mul(&q_poly, limits)?;
                match prod_fact {
                    Fact::Ge(p) if p == &expected => Fact::Ge(q_poly),
                    Fact::Gt(p) if p == &expected => Fact::Gt(q_poly),
                    Fact::Eq(p) if p == &expected => Fact::Eq(q_poly),
                    _ => return Err(VerifyError::DivPosFactorMismatch(step_idx)),
                }
            }
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => {
                let a_poly = match get_fact(*lhs_nonneg, step_idx, &facts)? {
                    Fact::Ge(p) | Fact::Gt(p) => p,
                    _ => return Err(VerifyError::ExpectedNonNeg(*lhs_nonneg)),
                };
                let b_poly = match get_fact(*rhs_nonneg, step_idx, &facts)? {
                    Fact::Ge(p) | Fact::Gt(p) => p,
                    _ => return Err(VerifyError::ExpectedNonNeg(*rhs_nonneg)),
                };
                let a2 = a_poly.mul(a_poly, limits)?;
                let b2 = b_poly.mul(b_poly, limits)?;
                let expected2 = a2.sub(&b2, limits)?;
                let expected3 = a_poly
                    .pow(3, limits)
                    .and_then(|a3| b_poly.pow(3, limits).and_then(|b3| a3.sub(&b3, limits)))
                    .ok();
                let diff = a_poly.sub(b_poly, limits)?;
                match get_fact(*sq_diff, step_idx, &facts)? {
                    Fact::Ge(p) if p == &expected2 || expected3.as_ref() == Some(p) => {
                        Fact::Ge(diff)
                    }
                    Fact::Gt(p) if p == &expected2 || expected3.as_ref() == Some(p) => {
                        Fact::Gt(diff)
                    }
                    Fact::Ge(_) | Fact::Gt(_) => {
                        return Err(VerifyError::PolyIdentityMismatch(step_idx));
                    }
                    _ => return Err(VerifyError::ExpectedNonNeg(*sq_diff)),
                }
            }
            L0Rule::RadicalNonNeg(idx) | L0Rule::RadicalEq(idx) => {
                let (n, d, strict) = check_root(*idx, cert, &facts, limits)?;
                let lift = &cert.radical_lifts[*idx];
                let root = Poly::var(&lift.var);
                if matches!(rule, L0Rule::RadicalEq(_)) {
                    Fact::Eq(
                        d.mul(&root.pow(lift.degree, limits)?, limits)?
                            .sub(&n, limits)?,
                    )
                } else if strict {
                    Fact::Gt(root)
                } else {
                    Fact::Ge(root)
                }
            }
            L0Rule::HomogUnit => {
                let Some(homog) = &cert.homogenization else {
                    return Err(VerifyError::InvalidHomogenization(
                        "no homogenization declared".to_string(),
                    ));
                };
                let scale_poly = validate_homogenization(problem, homog, &facts, cert, limits)?;
                Fact::Eq(scale_poly.sub(&Poly::one(), limits)?)
            }
        };
        facts.push(fact);
    }

    // Substitution also occurs without RadicalEq or RadicalNonNeg. A
    // declaration alone must never erase an undefined root from the goal.
    for idx in 0..cert.radical_lifts.len() {
        check_root(idx, cert, &facts, limits)?;
    }
    // Verify the goal (including ALL syntactic denominator guards of the goal!).
    let expected_goal = relation_to_fact(&problem.goal, &facts, cert, limits)?;
    let actual = facts
        .get(cert.conclusion)
        .ok_or(VerifyError::InvalidStepRef(cert.conclusion, facts.len()))?;

    let matches = match (&expected_goal, actual) {
        (Fact::Eq(e), Fact::Eq(a)) => e == a,
        (Fact::Ge(e), Fact::Ge(a) | Fact::Gt(a) | Fact::Eq(a)) => e == a,
        (Fact::Gt(e), Fact::Gt(a)) => e == a,
        (Fact::Ne(e), Fact::Ne(a) | Fact::Gt(a)) => e == a || e == &a.neg(),
        _ => false,
    };
    if !matches {
        return Err(VerifyError::ConclusionMismatch(cert.conclusion));
    }
    Ok(())
}

/// Evaluate a relation under exact `BigRational` intervals.
/// Returns `Ok(Some(true))` if provably true, `Ok(Some(false))` if provably false,
/// `Ok(None)` if indeterminate at this interval width.
fn eval_relation_interval(
    rel: &Relation,
    env: &BTreeMap<String, Interval>,
    precision_bits: u32,
) -> Result<Option<bool>, VerifyError> {
    if rel.lhs.has_transcendental() || rel.rhs.has_transcendental() {
        return Err(VerifyError::UnsupportedTranscendental);
    }
    let lhs = rel.lhs.eval_interval(env, precision_bits)?;
    let rhs = rel.rhs.eval_interval(env, precision_bits)?;
    let diff = lhs.sub(&rhs);
    Ok(match rel.op {
        RelOp::Eq => {
            if diff.lo() == diff.hi() && diff.lo().is_zero() {
                Some(true)
            } else if !diff.contains_zero() {
                Some(false)
            } else {
                None
            }
        }
        RelOp::Ne => {
            if !diff.contains_zero() {
                Some(true)
            } else if diff.lo() == diff.hi() && diff.lo().is_zero() {
                Some(false)
            } else {
                None
            }
        }
        RelOp::Ge => {
            if diff.is_nonneg() {
                Some(true)
            } else if diff.is_strictly_neg() {
                Some(false)
            } else {
                None
            }
        }
        RelOp::Gt => {
            if diff.is_strictly_pos() {
                Some(true)
            } else if diff.is_nonpos() {
                Some(false)
            } else {
                None
            }
        }
        RelOp::Le => {
            if diff.is_nonpos() {
                Some(true)
            } else if diff.is_strictly_pos() {
                Some(false)
            } else {
                None
            }
        }
        RelOp::Lt => {
            if diff.is_strictly_neg() {
                Some(true)
            } else if diff.is_nonneg() {
                Some(false)
            } else {
                None
            }
        }
    })
}

/// Verify an exact rational (or rational-interval) counterexample certificate.
/// Returns `Ok(())` ONLY if all assumptions are provably satisfied, all goal denominators
/// are provably non-zero, and the goal is provably violated.
pub fn verify_counterexample(
    problem: &Problem,
    cert: &CounterexampleCert,
) -> Result<(), VerifyError> {
    validate_variables(problem)?;
    let mut env = BTreeMap::new();
    for v in &problem.variables {
        let val = cert
            .assignment
            .get(v)
            .ok_or_else(|| VerifyError::MissingVariable(v.clone()))?;
        env.insert(v.clone(), Interval::point(val.clone()));
    }
    let bits = cert.precision_bits.clamp(32, 1024);

    // Every assumption must be provably satisfied.
    for (idx, assumption) in problem.assumptions.iter().enumerate() {
        let holds = eval_relation_interval(assumption, &env, bits)?;
        if holds != Some(true) {
            return Err(VerifyError::CounterexampleViolatesAssumption(idx));
        }
    }

    // Every denominator in the goal must be provably non-zero.
    for d in problem
        .goal
        .lhs
        .denominators()
        .into_iter()
        .chain(problem.goal.rhs.denominators())
    {
        let iv = d.eval_interval(&env, bits)?;
        if iv.contains_zero() {
            return Err(VerifyError::MissingDenomGuard(d.to_string()));
        }
    }

    // The goal must be provably false.
    let goal_holds = eval_relation_interval(&problem.goal, &env, bits)?;
    if goal_holds != Some(false) {
        return Err(VerifyError::CounterexampleDoesNotViolateGoal);
    }
    Ok(())
}

/// A domain violation is separate from a false, defined relation.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DomainViolationCert {
    pub assignment: BTreeMap<String, BigRational>,
    pub requirement: expr::Requirement,
}

fn point_holds(r: &Relation, values: &BTreeMap<String, BigRational>) -> bool {
    use std::cmp::Ordering::*;
    let cmp = match (r.lhs.eval_rational(values), r.rhs.eval_rational(values)) {
        (Ok(a), Ok(b)) => a.cmp(&b),
        _ => {
            let env = values
                .iter()
                .map(|(k, v)| (k.clone(), Expr::Num(v.clone())))
                .collect();
            let exact = |e: &Expr| expr::Algebraic::from_constant_expr(&e.substitute(&env));
            let Some(order) = exact(&r.lhs).and_then(|a| a.compare(&exact(&r.rhs)?)) else {
                return false;
            };
            order
        }
    };
    match r.op {
        RelOp::Eq => cmp == Equal,
        RelOp::Ne => cmp != Equal,
        RelOp::Ge => cmp != Less,
        RelOp::Le => cmp != Greater,
        RelOp::Gt => cmp == Greater,
        RelOp::Lt => cmp == Less,
    }
}

fn admissible(p: &Problem, values: &BTreeMap<String, BigRational>) -> bool {
    validate_variables(p).is_ok()
        && values.len() == p.variables.len()
        && p.variables.iter().all(|k| values.contains_key(k))
        && p.assumptions.iter().all(|r| point_holds(r, values))
}

pub fn verify_domain_violation(p: &Problem, c: &DomainViolationCert) -> bool {
    use expr::Requirement::*;
    admissible(p, &c.assignment)
        && [&p.goal.lhs, &p.goal.rhs]
            .iter()
            .any(|e| e.requirements().contains(&c.requirement))
        && match &c.requirement {
            Nonzero(e) => e.eval_rational(&c.assignment).is_ok_and(|v| v.is_zero()),
            Nonnegative(e) => e
                .eval_rational(&c.assignment)
                .is_ok_and(|v| v.is_negative()),
        }
}

/// The caller must also check the bound proof against this same concrete problem.
pub fn verify_attainment(p: &Problem, values: &BTreeMap<String, BigRational>) -> bool {
    matches!(p.goal.op, RelOp::Ge | RelOp::Le | RelOp::Eq)
        && admissible(p, values)
        && point_holds(
            &Relation {
                op: RelOp::Eq,
                ..p.goal.clone()
            },
            values,
        )
}
