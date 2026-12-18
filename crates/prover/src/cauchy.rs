//! Pure-L0 Titu's Lemma (Cauchy-Schwarz in Engel Form) Rational Sum Reduction.
//!
//! For any rational sum inequality `sum_{i=1}^k (N_i / D_i) >= R` (or `R <= sum_i (N_i / D_i)`)
//! with `D_i > 0` and `N_i >= 0` (or `> 0`), rewrites each term as `P_i^2 / Q_i` (`Q_i > 0`),
//! reduces the `k`-denominator sum to the single-denominator inequality
//! `(sum_i P_i)^2 / (sum_i Q_i) >= R`, solves the reduced inequality via pure-L0 SOS,
//! and inline-expands the exact Lagrange / Titu identity:
//!   `(sum Q_i) * (sum P_i^2 * prod_{m!=i} Q_m) - (sum P_i)^2 * prod Q_i`
//!   `= sum_{i<j} (P_i Q_j - P_j Q_i)^2 * prod_{m!=i,j} Q_m >= 0`
//! into a 100% pure-L0 `verify::ProofCert` verified by `verify::verify_proof`.

use crate::sos::prove_inequality_sos;
use crate::subst::prove_via_prod_one_param;
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Attempt to prove a rational sum inequality `sum_i (N_i / D_i) >= R` (or `>`, `<=`, `<`) via
/// pure-L0 Titu / Cauchy-Schwarz Engel reduction.
pub fn prove_via_titu_cauchy(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    // Identify the sum side (`sum_side >= other_side` or `sum_side > other_side`).
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };
    if sum_side.has_radicals() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    // Parse each additive term as a fraction `N_i / D_i` (require at least 2 genuine denominators).
    let mut fracs: Vec<(Poly, Poly)> = Vec::with_capacity(k);
    let mut non_unit_dens = 0usize;
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if n_p.is_zero() {
            return None;
        }
        if d_p != Poly::one() {
            non_unit_dens += 1;
        }
        fracs.push((n_p, d_p));
    }
    if non_unit_dens < 2 {
        return None;
    }

    // Build up to 2 clean, non-explosive Titu representations `(P_i, Q_i, extra_factor_i)`
    // where `N_i / D_i == P_i^2 / Q_i` and `Q_i == extra_factor_i * D_i` (`extra_factor_i > 0`):
    // 1. Direct square-numerator (if every `N_i = A_i^2`, e.g., `1`, `a^2`, `(a+b)^2`):
    //    `P_i = A_i`, `Q_i = D_i`, `extra_factor_i = 1`.
    // 2. Standard Engel (`N_i > 0`):
    //    `P_i = N_i`, `Q_i = N_i * D_i`, `extra_factor_i = N_i`.
    type TituCand = Vec<(Poly, Poly, Poly)>; // (P_i, Q_i, extra_i)
    let mut candidates: Vec<TituCand> = Vec::new();

    // Candidate 1: exact polynomial square root of each `N_i` (handles `1`, `c^2`, `x^2`, `c^2*x^2`, etc.).
    let mut sq_cand = Vec::with_capacity(k);
    let mut all_sq = true;
    for (n_p, d_p) in &fracs {
        if let Some(root_p) = exact_poly_sqrt(n_p, limits) {
            sq_cand.push((root_p, d_p.clone(), Poly::one()));
        } else {
            all_sq = false;
            break;
        }
    }
    if all_sq {
        candidates.push(sq_cand);
    }

    // Candidate 1b: Minimal-Square Engel for monomial numerators with odd exponents >= 3
    // (e.g., `a^3 / b = (a^2)^2 / (a * b)`, cutting degree by -2 to -4 vs standard Engel!).
    if !all_sq {
        let mut min_sq_cand = Vec::with_capacity(k);
        let mut ok = true;
        let mut strictly_smaller = false;
        for (n_p, d_p) in &fracs {
            if let Some((p_i, extra_i)) = minimal_monomial_square_factor(n_p, limits)
                && let Ok(q_i) = extra_i.mul(d_p, limits)
            {
                if extra_i.degree() < n_p.degree() {
                    strictly_smaller = true;
                }
                min_sq_cand.push((p_i, q_i, extra_i));
            } else {
                ok = false;
                break;
            }
        }
        if ok && strictly_smaller {
            candidates.push(min_sq_cand);
        }
    }

    // Candidate 2: Standard Engel `P_i = N_i, Q_i = N_i * D_i` (skip if all `N_i == 1`, already in Cand 1).
    if !fracs.iter().all(|(n_p, _)| *n_p == Poly::one()) {
        let mut engel_cand = Vec::with_capacity(k);
        let mut ok = true;
        for (n_p, d_p) in &fracs {
            if let Ok(q_p) = n_p.mul(d_p, limits) {
                engel_cand.push((n_p.clone(), q_p, n_p.clone()));
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            candidates.push(engel_cand);
        }
    }

    // Candidate 3: Variable-weighted Titu (`W_i = v_i`) when `k == problem.variables.len()` and `all_sq`.
    // E.g., `1/(a*(a+b)) = a^2 / (a^3*(a+b))` or `1/D_i = v_i^2 / (v_i^2 * D_i)`.
    if all_sq && k == problem.variables.len() && k <= 4 {
        let mut w_cand = Vec::with_capacity(k);
        let mut ok = true;
        for (i, (n_p, d_p)) in fracs.iter().enumerate() {
            if let Some(root_p) = exact_poly_sqrt(n_p, limits)
                && let Ok(w_p) = Poly::var(&problem.variables[i]).mul(&root_p, limits)
                && let Ok(w_sq) = Poly::var(&problem.variables[i]).pow(2, limits)
                && let Ok(q_p) = d_p.mul(&w_sq, limits)
            {
                w_cand.push((w_p, q_p, w_sq));
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            candidates.push(w_cand);
        }
    }

    for cand in candidates {
        if let Some(cert) = try_titu_candidate(
            problem,
            &fracs,
            &cand,
            other_side,
            sum_on_lhs,
            is_strict,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        ) {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Complement Titu for UPPER-BOUND rational sums:
/// Rewrites `sum_{i=1}^k (N_i / D_i) <= R` (or `< R`, or `R >= sum ...`) into the
/// algebraically identical lower-bound problem `sum_{i=1}^k ((D_i - N_i) / D_i) >= k - R`
/// whenever every `D_i - N_i` is non-zero, solves via `prove_via_titu_cauchy`, and verifies
/// the resulting certificate directly on `problem` (same cleared-denominator polynomial!).
pub fn prove_via_complement_titu(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if sum_side.has_radicals() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut comp_terms: Vec<Expr> = Vec::with_capacity(k);
    let mut non_unit_dens = 0usize;
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if d_p != Poly::one() {
            non_unit_dens += 1;
        }
        let comp_p = d_p.sub(&n_p, limits).ok()?;
        if comp_p.is_zero() {
            return None;
        }
        // Fast filter: skip if `D_i - N_i` has all negative coefficients.
        if !comp_p.terms().values().any(Signed::is_positive) {
            return None;
        }
        comp_terms.push(Expr::mk_div(comp_p.to_expr(), d_p.to_expr()));
    }
    if non_unit_dens < 2 {
        return None;
    }

    let comp_lhs = comp_terms.into_iter().reduce(Expr::mk_add)?;
    let comp_rhs = Expr::mk_sub(Expr::int(k as i64), other_side.clone());
    let comp_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: comp_lhs,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: comp_rhs,
        },
    };

    let cert = prove_via_titu_cauchy(&comp_prob, max_mult_deg, max_sos_deg, max_sos_vars, limits)?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_titu_candidate(
    problem: &Problem,
    fracs: &[(Poly, Poly)],
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = cand.len();
    let mut sum_p = Poly::zero();
    let mut sum_q = Poly::zero();
    for (p_i, q_i, _) in cand {
        sum_p = sum_p.add(p_i, limits).ok()?;
        sum_q = sum_q.add(q_i, limits).ok()?;
    }
    if sum_p.is_zero() || sum_q.is_zero() {
        return None;
    }

    // Build reduced single-denominator problem: `(sum P_i)^2 / (sum Q_i) >= other_side` (or `>`).
    let sum_p_sq_expr = Expr::mk_pow(sum_p.to_expr(), Expr::int(2));
    let reduced_lhs = Expr::mk_div(sum_p_sq_expr, sum_q.to_expr());
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: reduced_lhs,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: reduced_lhs,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };

    // Quick numerical check: if the reduced inequality is FALSE at a random positive point, skip SOS immediately!
    if !quick_numeric_check(&reduced_prob) {
        return None;
    }

    // Solve the reduced single-denominator inequality via pure-L0 SOS (or prod=1 parametrization)!
    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if reduced_cert.case_split.is_some() {
        return None;
    }

    // Build the combined 100% pure-L0 DAG certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Guard denominators on `sum_side` (and `other_side` if radical-free; radical denominators are guarded by `reduced_cert`).
    if sum_on_lhs {
        if !builder.guard_all_denominators(&problem.goal.lhs) {
            return None;
        }
    } else if !builder.guard_all_denominators(&problem.goal.rhs) {
        return None;
    }
    if !other_side.has_radicals() && !builder.guard_all_denominators(other_side) {
        return None;
    }

    // Prove every `Q_i > 0` and every `extra_i > 0` (when `extra_i != 1`).
    let mut q_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut extra_pos_steps: Vec<Option<usize>> = Vec::with_capacity(k);
    for (_, q_i, extra_i) in cand {
        let qs = builder.prove_pos(&q_i.to_expr())?;
        q_pos_steps.push(qs);
        if *extra_i == Poly::one() {
            extra_pos_steps.push(None);
        } else {
            extra_pos_steps.push(Some(builder.prove_pos(&extra_i.to_expr())?));
        }
    }

    // Prove `sum_q > 0` and `prod_q > 0`.
    let mut sum_q_pos = q_pos_steps[0];
    let mut prod_q_pos = q_pos_steps[0];
    for &qs in &q_pos_steps[1..] {
        sum_q_pos = builder.push_step(L0Rule::AddNonNeg(sum_q_pos, qs));
        prod_q_pos = builder.push_step(L0Rule::MulPos(prod_q_pos, qs));
    }
    let sum_q_pos = builder.push_step(L0Rule::PolyIdentity {
        target: sum_q.to_expr(),
        base: Some(sum_q_pos),
        ideal_terms: vec![],
    });

    // Apply any radical lifts from `reduced_cert` to `other_side` so we can get `d_other` cleanly.
    let mut lifted_other = other_side.clone();
    for lift in &reduced_cert.radical_lifts {
        lifted_other = lifted_other.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (_, d_other) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Inline-expand Lagrange / Titu identity:
    // `sum_{i<j} (P_i * Q_j - P_j * Q_i)^2 * prod_{m!=i,j} Q_m >= 0`.
    let mut titu_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let diff_ij = cand[i]
                .0
                .mul(&cand[j].1, limits)
                .ok()?
                .sub(&cand[j].0.mul(&cand[i].1, limits).ok()?, limits)
                .ok()?;
            let mut term_step = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            for (m, &qm_pos) in q_pos_steps.iter().enumerate() {
                if m != i && m != j {
                    term_step = builder.push_step(L0Rule::MulNonNeg(term_step, qm_pos));
                }
            }
            titu_sum = Some(match titu_sum {
                None => term_step,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_step)),
            });
        }
    }
    let mut titu_total = titu_sum?;
    if let Some(dp) = d_other_pos {
        titu_total = builder.push_step(L0Rule::MulNonNeg(titu_total, dp));
    }

    // Splice `reduced_cert.steps`, `radical_lifts`, `denom_guards`, and `homogenization` into `builder`.
    let offset = builder.steps.len();
    for lift in &reduced_cert.radical_lifts {
        builder.radical_lifts.push(RadicalLift {
            var: lift.var.clone(),
            radicand: lift.radicand.clone(),
            nonneg_step: lift.nonneg_step + offset,
            degree: lift.degree,
        });
    }
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;
    let scaled_reduced = if is_strict {
        builder.push_step(L0Rule::MulPos(prod_q_pos, reduced_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(prod_q_pos, reduced_concl))
    };

    // Combine: `titu_total + scaled_reduced >= 0` (or `> 0`) equals `(sum Q_i) * (prod extra_i) * target_poly`!
    let combined = builder.push_step(L0Rule::AddNonNeg(titu_total, scaled_reduced));

    // Build exact divisor `div_poly = sum_q * prod(extra_i)` and its strict positivity proof `div_pos`!
    let mut div_poly = sum_q.clone();
    let mut div_pos = sum_q_pos;
    for (i, (_, _, extra_i)) in cand.iter().enumerate() {
        if let Some(ep) = extra_pos_steps[i] {
            div_poly = div_poly.mul(extra_i, limits).ok()?;
            div_pos = builder.push_step(L0Rule::MulPos(div_pos, ep));
        }
    }

    // Compute exact `target_poly` of `problem.goal` (after applying any `reduced_cert.radical_lifts`).
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (nl, dl) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    // Check if `dl` (from `sum_side`) collapsed any duplicate denominators compared to `prod_i D_i`:
    let mut prod_d = Poly::one();
    for (_, d_i) in fracs {
        prod_d = prod_d.mul(d_i, limits).ok()?;
    }
    let sum_den = if sum_on_lhs { &dl } else { &dr };
    if *sum_den != prod_d {
        return None;
    }

    let expected_prod = div_poly.mul(&target_poly, limits).ok()?;
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: expected_prod.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: div_pos,
        quotient: target_poly.to_expr(),
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Cauchy-Schwarz for square-root sums:
/// Proves `sum_i (c_i * sqrt(A_i)) <= R` (or `< R`, or `R >= sum_i ...`) where `c_i > 0` are
/// rationals and `R` is either radical-free OR `c_R * sqrt(B)` (e.g., `sqrt(3)`, `sqrt(2*(a+b))`).
/// Reduces to the radical-free inequality `R^2 >= (sum c_i^2) * (sum A_i)`, then inline-expands
/// `(sum c_i^2)*(sum A_i) - (sum c_i r_i)^2 = sum_{i<j} (c_i r_j - c_j r_i)^2 - (sum c_i^2)*sum(r_i^2 - A_i) >= 0`
/// and divides out `R + sum c_i r_i > 0` via `DivPosFactor`.
pub fn prove_radical_sum_via_cauchy(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le | RelOp::Lt if problem.goal.lhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge | RelOp::Gt if problem.goal.rhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    if !rad_side.denominators().is_empty() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut rad_terms: Vec<(BigRational, Expr)> = Vec::with_capacity(k);
    let mut sum_c_sq = BigRational::zero();
    for t in &raw_terms {
        let (c, rad) = extract_pos_coeff_sqrt_local(t)?;
        if !rad.denominators().is_empty() {
            return None;
        }
        sum_c_sq += &c * &c;
        rad_terms.push((c, rad));
    }

    // Parse `other_side` (`R`): either radical-free or `c_R * sqrt(B)`.
    let (r_sq_expr, rhs_rad): (Expr, Option<(BigRational, Expr)>) = if !other_side.has_radicals() {
        (Expr::mk_pow(other_side.clone(), Expr::int(2)), None)
    } else {
        let (cr, br) = extract_pos_coeff_sqrt_local(other_side)?;
        if !br.denominators().is_empty() {
            return None;
        }
        (
            Expr::mk_mul(Expr::Num(&cr * &cr), br.clone()),
            Some((cr, br)),
        )
    };

    // Build reduced radical-free problem: `R^2 >= sum_c_sq * sum(A_i)` (or `>`).
    let sum_a_expr = rad_terms
        .iter()
        .map(|(_, a)| a.clone())
        .reduce(Expr::mk_add)?;
    let scaled_sum_a = Expr::mk_mul(Expr::Num(sum_c_sq.clone()), sum_a_expr);
    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: scaled_sum_a,
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: r_sq_expr,
        }
    } else {
        Relation {
            lhs: r_sq_expr,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: scaled_sum_a,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };

    if !quick_numeric_check(&reduced_prob) {
        return None;
    }

    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if !reduced_cert.radical_lifts.is_empty() {
        return None;
    }

    // Build combined pure-L0 certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // If `reduced_cert` used `HomogUnit`, adopt the same homogenization so `scale_sum = 1 > 0`!
    let homogenization = reduced_cert.homogenization.clone();
    if let Some(ref h) = homogenization
        && let Ok(sp) = Poly::from_expr(&h.scale_sum, limits)
    {
        let h_step = builder.push_step(L0Rule::HomogUnit);
        let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
        let sum_pos = builder.push_step(L0Rule::PolyIdentity {
            target: h.scale_sum.clone(),
            base: Some(one_pos),
            ideal_terms: vec![(Expr::int(1), h_step)],
        });
        builder.pos_steps.insert(sp, sum_pos);
    }

    // Lift all LHS radicands `A_i` -> `__cr{i}`.
    let mut rad_lift_map: BTreeMap<Expr, (String, usize, usize)> = BTreeMap::new(); // rad -> (var, r_nn_step, r_eq_step)
    let mut seen = BTreeSet::new();
    let mut l_cnt = 0usize;
    for (_, rad) in &rad_terms {
        if !seen.insert(rad.clone()) {
            continue;
        }
        let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(rad) {
            (ps, true)
        } else {
            (builder.prove_nonneg(rad)?, false)
        };
        let v = format!("__cr{l_cnt}");
        l_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), r_nn);
        if is_pos {
            builder.pos_steps.insert(Poly::var(&v), r_nn);
        }
        rad_lift_map.insert(rad.clone(), (v, r_nn, r_eq));
    }

    // Lift RHS radical `B` -> `__cr_rhs` if present.
    let rhs_lifted: (Expr, Option<(BigRational, usize)>) = if let Some((ref cr, ref br)) = rhs_rad {
        let (v, _, r_eq) = if let Some(existing) = rad_lift_map.get(br) {
            existing.clone()
        } else {
            let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(br) {
                (ps, true)
            } else {
                (builder.prove_nonneg(br)?, false)
            };
            let v = format!("__cr{l_cnt}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: v.clone(),
                radicand: br.clone(),
                nonneg_step: nn_step,
                degree: 2,
            });
            let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.nonneg_steps.insert(Poly::var(&v), r_nn);
            if is_pos {
                builder.pos_steps.insert(Poly::var(&v), r_nn);
            }
            rad_lift_map.insert(br.clone(), (v.clone(), r_nn, r_eq));
            (v, r_nn, r_eq)
        };
        let rhs_e = if cr.is_one() {
            Expr::Var(v)
        } else {
            Expr::mk_mul(Expr::Num(cr.clone()), Expr::Var(v))
        };
        (rhs_e, Some((cr.clone(), r_eq)))
    } else {
        (other_side.clone(), None)
    };

    if !builder.guard_all_denominators(other_side) {
        return None;
    }

    // Prove `D_other * R + D_other * sum(c_i * r_i) > 0` (the conjugate divisor)!
    let (r_num, d_other) = Poly::rational_from_expr(&rhs_lifted.0, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Build `sum_cr_expr = sum(c_i * r_i)`.
    let mut sum_cr_poly = Poly::zero();
    for (ci, rad) in &rad_terms {
        let (v, _, _) = &rad_lift_map[rad];
        sum_cr_poly = sum_cr_poly.add(&Poly::var(v).scale(ci), limits).ok()?;
    }
    let conj_poly = r_num
        .add(&d_other.mul(&sum_cr_poly, limits).ok()?, limits)
        .ok()?;
    let conj_pos = builder.prove_pos(&conj_poly.to_expr())?;

    // Inline-expand Cauchy-Schwarz:
    // `sum_{i<j} (c_i * r_j - c_j * r_i)^2 >= 0`, then subtract `sum_c_sq * sum(r_i^2 - A_i)`!
    let mut cs_sq_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let (vi, _, _) = &rad_lift_map[&rad_terms[i].1];
            let (vj, _, _) = &rad_lift_map[&rad_terms[j].1];
            let diff_ij = Expr::mk_sub(
                Expr::mk_mul(Expr::Num(rad_terms[i].0.clone()), Expr::Var(vj.clone())),
                Expr::mk_mul(Expr::Num(rad_terms[j].0.clone()), Expr::Var(vi.clone())),
            );
            let sq = builder.push_step(L0Rule::SquareNonNeg(diff_ij));
            cs_sq_sum = Some(match cs_sq_sum {
                None => sq,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, sq)),
            });
        }
    }
    let cs_sq_base = cs_sq_sum?;
    let mut cs_ideal: Vec<(Expr, usize)> = Vec::new();
    for (_, rad) in &rad_terms {
        let (_, _, r_eq) = rad_lift_map[rad];
        cs_ideal.push((Expr::Num(-sum_c_sq.clone()), r_eq));
    }
    let sum_a_poly = rad_terms
        .iter()
        .map(|(_, a)| Poly::from_expr(a, limits).ok())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .try_fold(Poly::zero(), |acc, p| acc.add(&p, limits).ok())?;
    let cs_target_poly = sum_a_poly
        .scale(&sum_c_sq)
        .sub(&sum_cr_poly.mul(&sum_cr_poly, limits).ok()?, limits)
        .ok()?;
    let cs_ge = builder.push_step(L0Rule::PolyIdentity {
        target: cs_target_poly.to_expr(),
        base: Some(cs_sq_base),
        ideal_terms: cs_ideal,
    });

    // Multiply `cs_ge` by `d_other^2 > 0` so it matches the denominator of `R^2` (`d_other^2`)!
    let mut scaled_cs = cs_ge;
    if let Some(dp) = d_other_pos {
        let dp2 = builder.push_step(L0Rule::MulPos(dp, dp));
        scaled_cs = builder.push_step(L0Rule::MulNonNeg(dp2, scaled_cs));
    }

    // Splice `reduced_cert.steps` into `builder` (proves `d_other^2 * (R^2 - sum_c_sq * sum A_i) >= 0` or `> 0`)!
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    let combined = builder.push_step(L0Rule::AddNonNeg(reduced_concl, scaled_cs));

    // Link to `conj_poly * target_poly` (including `c_R^2 * (r_rhs^2 - B)` if RHS was a radical)!
    let target_poly = r_num
        .sub(&d_other.mul(&sum_cr_poly, limits).ok()?, limits)
        .ok()?;
    let expected_prod = conj_poly.mul(&target_poly, limits).ok()?;
    let rhs_ideal = if let Some((cr, r_eq)) = rhs_lifted.1 {
        vec![(Expr::Num(&cr * &cr), r_eq)]
    } else {
        vec![]
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: expected_prod.to_expr(),
        base: Some(combined),
        ideal_terms: rhs_ideal,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: conj_pos,
        quotient: target_poly.to_expr(),
    });
    let cert = ProofCert {
        radical_lifts: builder.radical_lifts,
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards: builder.denom_guards,
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn extract_pos_coeff_sqrt_local(e: &Expr) -> Option<(BigRational, Expr)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some((BigRational::one(), args[0].clone()))
        }
        Expr::Mul(a, b) => {
            let empty = BTreeMap::new();
            if let Ok(c) = a.eval_rational(&empty)
                && c.is_positive()
                && let Some((c2, rad)) = extract_pos_coeff_sqrt_local(b)
            {
                return Some((c * c2, rad));
            }
            if let Ok(c) = b.eval_rational(&empty)
                && c.is_positive()
                && let Some((c2, rad)) = extract_pos_coeff_sqrt_local(a)
            {
                return Some((c * c2, rad));
            }
            None
        }
        _ => None,
    }
}

/// Exact square root of a single-term polynomial `c * m^2` (e.g., `1`, `4`, `a^2`, `9*x^2*y^4`).
fn exact_poly_sqrt(p: &Poly, limits: PolyLimits) -> Option<Poly> {
    if p.num_terms() != 1 {
        return None;
    }
    let (m, c) = p.terms().iter().next()?;
    if !c.is_positive() {
        return None;
    }
    let rn = c.numer().sqrt();
    let rd = c.denom().sqrt();
    if &rn * &rn != *c.numer() || &rd * &rd != *c.denom() {
        return None;
    }
    let root_c = BigRational::new(rn, rd);
    let mut root_p = Poly::constant(root_c);
    for (v, &e) in m.powers() {
        if !e.is_multiple_of(2) {
            return None;
        }
        let vp = Poly::var(v).pow(e / 2, limits).ok()?;
        root_p = root_p.mul(&vp, limits).ok()?;
    }
    Some(root_p)
}

/// For a single positive monomial `N = c * prod v_j^{e_j}` where `c = s^2 > 0`,
/// return `(P, extra)` with `extra = prod_{e_j odd} v_j` and `P^2 == N * extra`.
fn minimal_monomial_square_factor(p: &Poly, limits: PolyLimits) -> Option<(Poly, Poly)> {
    if p.num_terms() != 1 {
        return None;
    }
    let (m, c) = p.terms().iter().next()?;
    if !c.is_positive() {
        return None;
    }
    let rn = c.numer().sqrt();
    let rd = c.denom().sqrt();
    if &rn * &rn != *c.numer() || &rd * &rd != *c.denom() {
        return None;
    }
    let s = BigRational::new(rn, rd);
    let mut root_p = Poly::constant(s);
    let mut extra_p = Poly::one();
    for (v, &e) in m.powers() {
        let half_ceil = e.div_ceil(2);
        let vp = Poly::var(v).pow(half_ceil, limits).ok()?;
        root_p = root_p.mul(&vp, limits).ok()?;
        if e % 2 == 1 {
            extra_p = extra_p.mul(&Poly::var(v), limits).ok()?;
        }
    }
    Some((root_p, extra_p))
}

/// Detect 2-term univariate denominator `c + d * x^k` with `c > 0, d > 0, k >= 2`
/// where `m = k * d / (c + d)` is an exact integer (`1 <= m < k`), so `c + d*x^k >= (c + d)*x^m` on `x > 0`.
fn detect_amgm_denom(d_poly: &Poly) -> Option<(BigRational, BigRational, String, u32, u32)> {
    if d_poly.num_terms() != 2 {
        return None;
    }
    let mut c_val: Option<BigRational> = None;
    let mut term_info: Option<(BigRational, String, u32)> = None;
    for (m, coeff) in d_poly.terms() {
        if !coeff.is_positive() {
            return None;
        }
        if m.degree() == 0 {
            c_val = Some(coeff.clone());
        } else if m.powers().len() == 1 {
            let (v, &k) = m.powers().iter().next()?;
            if k >= 2 {
                term_info = Some((coeff.clone(), v.clone(), k));
            }
        }
    }
    let (c, (d, var, k)) = (c_val?, term_info?);
    let sum_cd = &c + &d;
    let m_rat = BigRational::from_integer(num_bigint::BigInt::from(k)) * &d / &sum_cd;
    if !m_rat.is_integer() {
        return None;
    }
    let m_u32 = u32::try_from(m_rat.numer()).ok()?;
    if m_u32 == 0 || m_u32 >= k {
        return None;
    }
    Some((c, d, var, k, m_u32))
}

/// Pure-L0 Reverse AM-GM (Cauchy reverse technique) for `sum_i P_i / (c_i + d_i * x_i^{k_i}) >= R`:
/// Uses `P_i / (c_i + d_i*x_i^k) >= P_i/c_i - (d_i / (c_i*(c_i+d_i))) * P_i * x_i^{k-m}`
/// (since `c_i + d_i*x_i^k - (c_i+d_i)*x_i^m >= 0`), eliminating ALL denominators in one step!
pub fn prove_via_reverse_am_gm(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    type RevTerm = (Poly, Poly, BigRational, BigRational, String, u32, u32);
    let mut terms: Vec<RevTerm> = Vec::with_capacity(k);
    let mut lower_poly = Poly::zero();

    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        let (c, d, var, deg_k, deg_m) = detect_amgm_denom(&d_p)?;
        let sum_cd = &c + &d;
        // Lower bound polynomial: `P_i / c - (d / (c * (c + d))) * P_i * x^{k - m}`.
        let x_rem = Poly::var(&var).pow(deg_k - deg_m, limits).ok()?;
        let part1 = n_p.scale(&(BigRational::one() / &c));
        let part2 = n_p.mul(&x_rem, limits).ok()?.scale(&(&d / (&c * &sum_cd)));
        let lb_i = part1.sub(&part2, limits).ok()?;
        lower_poly = lower_poly.add(&lb_i, limits).ok()?;
        terms.push((n_p, d_p, c, d, var, deg_k, deg_m));
    }

    // Solve the denominator-free reduced inequality `lower_poly >= other_side` (or `>`)!
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: lower_poly.to_expr(),
            op: problem.goal.op,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: problem.goal.op,
            rhs: lower_poly.to_expr(),
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };
    if !quick_numeric_check(&reduced_prob) {
        return None;
    }
    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )?;
    if reduced_cert.case_split.is_some()
        || reduced_cert.homogenization.is_some()
        || !reduced_cert.radical_lifts.is_empty()
    {
        return None;
    }

    // Build combined 100% pure-L0 certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Prove every `D_i > 0` and every `P_i >= 0` and every `x_i > 0`, and prove each univariate
    // AM-GM gap `c_i + d_i*x_i^k - (c_i + d_i)*x_i^m >= 0` via univariate pure-L0 SOS!
    let mut d_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut gap_steps: Vec<usize> = Vec::with_capacity(k);
    let mut d_prod = Poly::one();
    let mut d_prod_pos: Option<usize> = None;

    for (n_p, d_p, c, d, var, deg_k, deg_m) in &terms {
        let dp = builder.prove_pos(&d_p.to_expr())?;
        d_pos_steps.push(dp);
        d_prod = d_prod.mul(d_p, limits).ok()?;
        d_prod_pos = Some(match d_prod_pos {
            None => dp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dp)),
        });

        let x_pos = builder.prove_pos(&Expr::var(var))?;
        let p_nn = builder.prove_nonneg(&n_p.to_expr())?;

        // Prove univariate `c + d*x^k - (c+d)*x^m >= 0` on `x > 0`!
        let sum_cd = c + d;
        let uni_poly = d_p
            .sub(
                &Poly::var(var).pow(*deg_m, limits).ok()?.scale(&sum_cd),
                limits,
            )
            .ok()?;
        let uni_prob = Problem {
            variables: vec![var.clone()],
            assumptions: vec![Relation {
                lhs: Expr::var(var),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            }],
            goal: Relation {
                lhs: uni_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let uni_cert = prove_inequality_sos(&uni_prob, 1, 8, 1, limits)?;
        if uni_cert.case_split.is_some()
            || uni_cert.homogenization.is_some()
            || !uni_cert.radical_lifts.is_empty()
        {
            return None;
        }
        // Splice `uni_cert`, mapping `Assume(0)` -> `x_pos`!
        let mut remap = Vec::with_capacity(uni_cert.steps.len());
        for rule in &uni_cert.steps {
            let mapped = match rule {
                L0Rule::Assume(0) => x_pos,
                other => {
                    let r_shifted = remap_rule(other, &remap);
                    builder.push_step(r_shifted)
                }
            };
            remap.push(mapped);
        }
        let amgm_step = remap[uni_cert.conclusion];

        // Multiply by `(d / (c*(c+d))) * P_i * x^{k - m} >= 0`!
        let coeff_pos = builder.push_step(L0Rule::ConstPos(d / (c * &sum_cd)));
        let mut term_gap = builder.push_step(L0Rule::MulNonNeg(coeff_pos, p_nn));
        for _ in 0..(deg_k - deg_m) {
            term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, x_pos));
        }
        term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, amgm_step));
        gap_steps.push(term_gap);
    }

    // Multiply each `gap_steps[i]` by `prod_{j!=i} D_j > 0` and sum!
    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    let mut total_gap: Option<usize> = None;
    for (i, &gs) in gap_steps.iter().enumerate() {
        let mut g = gs;
        for (j, &dj) in d_pos_steps.iter().enumerate() {
            if j != i {
                g = builder.push_step(L0Rule::MulNonNeg(g, dj));
            }
        }
        if let Some(do_pos) = d_other_pos {
            g = builder.push_step(L0Rule::MulNonNeg(g, do_pos));
        }
        total_gap = Some(match total_gap {
            None => g,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, g)),
        });
    }

    // Splice `reduced_cert` and multiply by `prod D_i > 0`!
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let red_concl = reduced_cert.conclusion + offset;
    let d_prod_pos = d_prod_pos?;
    let scaled_red = if is_strict {
        builder.push_step(L0Rule::MulPos(red_concl, d_prod_pos))
    } else {
        builder.push_step(L0Rule::MulNonNeg(red_concl, d_prod_pos))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(total_gap?, scaled_red));

    // Match `target_poly` of `problem.goal` via `PolyIdentity`!
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target_poly.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn remap_rule(rule: &L0Rule, remap: &[usize]) -> L0Rule {
    match rule {
        L0Rule::Assume(i) => L0Rule::Assume(*i),
        L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
        L0Rule::ConstZero => L0Rule::ConstZero,
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
        L0Rule::AddNonNeg(a, b) => L0Rule::AddNonNeg(remap[*a], remap[*b]),
        L0Rule::MulNonNeg(a, b) => L0Rule::MulNonNeg(remap[*a], remap[*b]),
        L0Rule::MulPos(a, b) => L0Rule::MulPos(remap[*a], remap[*b]),
        L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(remap[*a]),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.clone(),
            base: base.map(|b| remap[b]),
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, id)| (h.clone(), remap[*id]))
                .collect(),
        },
        L0Rule::InvertPos(a) => L0Rule::InvertPos(remap[*a]),
        L0Rule::InvertNeg(a) => L0Rule::InvertNeg(remap[*a]),
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: remap[*product_step],
            pos_factor_step: remap[*pos_factor_step],
            quotient: quotient.clone(),
        },
        L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(*i),
        L0Rule::RadicalEq(i) => L0Rule::RadicalEq(*i),
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    }
}

/// Fast numerical falsification check on `reduced_prob` to avoid wasting SDP calls on false reductions.
fn quick_numeric_check(problem: &Problem) -> bool {
    crate::counterexample::find_counterexample(problem, 64).is_none()
}

fn flatten_add(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        _ => out.push(e.clone()),
    }
}

fn shift_rule(rule: &L0Rule, offset: usize) -> L0Rule {
    match rule {
        L0Rule::Assume(i) => L0Rule::Assume(*i),
        L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
        L0Rule::ConstZero => L0Rule::ConstZero,
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
        L0Rule::AddNonNeg(a, b) => L0Rule::AddNonNeg(a + offset, b + offset),
        L0Rule::MulNonNeg(a, b) => L0Rule::MulNonNeg(a + offset, b + offset),
        L0Rule::MulPos(a, b) => L0Rule::MulPos(a + offset, b + offset),
        L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(a + offset),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.clone(),
            base: base.map(|b| b + offset),
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, id)| (h.clone(), id + offset))
                .collect(),
        },
        L0Rule::InvertPos(a) => L0Rule::InvertPos(a + offset),
        L0Rule::InvertNeg(a) => L0Rule::InvertNeg(a + offset),
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: product_step + offset,
            pos_factor_step: pos_factor_step + offset,
            quotient: quotient.clone(),
        },
        L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(*i),
        L0Rule::RadicalEq(i) => L0Rule::RadicalEq(*i),
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    }
}
