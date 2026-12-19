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

use crate::buffalo::prove_via_buffalo_way;
use crate::sos::prove_inequality_sos;
use crate::subst::prove_via_prod_one_param;
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{One, Signed};
use std::collections::{BTreeMap, BTreeSet};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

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

    lift_cauchy_case_split(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_titu_leaf(
            leaf_prob, fracs, cand, other_side, sum_on_lhs, is_strict, leaf_cert, limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn assemble_titu_leaf(
    problem: &Problem,
    fracs: &[(Poly, Poly)],
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = cand.len();
    let mut sum_q = Poly::zero();
    for (_, q_i, _) in cand {
        sum_q = sum_q.add(q_i, limits).ok()?;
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
/// Pure-L0 Generalized Weighted Cauchy-Schwarz for radical-sum upper bounds:
/// `sum_{i=1}^k P_i * sqrt(A_i / B_i) <= R` (or `< R`, with `R` radical-free or `P_R * sqrt(N_R / D_R)`).
///
/// For any positive polynomial weights `w_1, ..., w_k`:
///   `(sum_i P_i * sqrt(A_i / B_i))^2 <= (sum_i w_i) * (sum_i P_i^2 * A_i / (w_i * B_i))`
/// reducing to the radical-free inequality `(sum w_i) * (sum P_i^2 * A_i / (w_i * B_i)) <= R^2`,
/// and inline-expanding the exact weighted Lagrange identity into a 100% pure-L0 `ProofCert`
/// (closing with `DivPosFactor` or `NonNegSquareDiff`).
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

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    // Parse each term as `P_i * sqrt(rad_i)` where `rad_i = A_i / B_i` (`P_i, A_i, B_i` polynomials).
    type RadTerm = (Poly, Expr, Poly, Poly); // (P_i, raw_rad_expr, A_i, B_i)
    let mut rad_terms: Vec<RadTerm> = Vec::with_capacity(k);
    for t in &raw_terms {
        rad_terms.push(extract_poly_sqrt_term(t, limits)?);
    }

    // Parse `other_side` (`R`): radical-free, `P_R * sqrt(rad_R)`, or `c / sqrt(d)`.
    let (r_sq_expr, rhs_rad): (Expr, Option<(Poly, Expr, Poly, Poly)>) =
        if !other_side.has_radicals() {
            (Expr::mk_pow(other_side.clone(), Expr::int(2)), None)
        } else if let Some((pr, rad_r, nr, dr)) = extract_poly_sqrt_term(other_side, limits) {
            let pr2 = pr.pow(2, limits).ok()?;
            let sq_e = if dr == Poly::one() {
                Expr::mk_mul(pr2.to_expr(), nr.to_expr())
            } else {
                Expr::mk_div(Expr::mk_mul(pr2.to_expr(), nr.to_expr()), dr.to_expr())
            };
            (sq_e, Some((pr, rad_r, nr, dr)))
        } else if let Expr::Div(num, den) = other_side
            && !num.has_radicals()
            && let Expr::Call(fn_name, args) = den.as_ref()
            && fn_name == "sqrt"
            && args.len() == 1
            && !args[0].has_radicals()
            && let (Ok(np), Ok(dp)) = (
                Poly::from_expr(num, limits),
                Poly::from_expr(&args[0], limits),
            )
            && let Some(dc) = dp.as_constant()
            && dc.is_positive()
        {
            // `num / sqrt(d) == (num / d) * sqrt(d)`!
            let pr = np.scale(&dc.recip());
            let sq_e = Expr::mk_div(
                Expr::mk_pow(num.as_ref().clone(), Expr::int(2)),
                args[0].clone(),
            );
            (sq_e, Some((pr, args[0].clone(), dp, Poly::one())))
        } else {
            return None;
        };

    // Build candidate weight tuples `w = [w_1, ..., w_k]`:
    let mut weight_cands: Vec<Vec<Poly>> = Vec::new();
    let all_const_p = rad_terms.iter().all(|(p, _, _, _)| p.degree() == 0);
    if all_const_p {
        // Classic Cauchy-Schwarz: `w_i = c_i^2` (matches `(sum c_i^2) * (sum A_i/B_i)`).
        if let Some(ws) = rad_terms
            .iter()
            .map(|(p, _, _, _)| p.pow(2, limits).ok())
            .collect::<Option<Vec<_>>>()
        {
            weight_cands.push(ws);
        }
    } else {
        // 1. `w_i = P_i` (e.g., `a*sqrt(b+c)` -> `(a+b+c) * sum a*(b+c)`).
        weight_cands.push(rad_terms.iter().map(|(p, _, _, _)| p.clone()).collect());
        // 2. `w_i = P_i^2` (gives `(sum P_i^2) * (sum A_i/B_i)`).
        if let Some(ws) = rad_terms
            .iter()
            .map(|(p, _, _, _)| p.pow(2, limits).ok())
            .collect::<Option<Vec<_>>>()
        {
            weight_cands.push(ws);
        }
        // 3. `w_i = 1`.
        weight_cands.push(vec![Poly::one(); k]);
    }

    // 4. For 3-variable 3-term cyclic sums, try variable & cyclic pair-sum weights
    //    (e.g., `w = (a+c, b+a, c+b)` unlocks `sum sqrt(2a/(a+b)) <= 3`!).
    if k == 3 && problem.variables.len() == 3 {
        let v0 = Poly::var(&problem.variables[0]);
        let v1 = Poly::var(&problem.variables[1]);
        let v2 = Poly::var(&problem.variables[2]);
        weight_cands.push(vec![v0.clone(), v1.clone(), v2.clone()]);
        if let (Ok(s01), Ok(s12), Ok(s20)) = (
            v0.add(&v1, limits),
            v1.add(&v2, limits),
            v2.add(&v0, limits),
        ) {
            weight_cands.push(vec![s20.clone(), s01.clone(), s12.clone()]);
            weight_cands.push(vec![s12.clone(), s20.clone(), s01.clone()]);
            weight_cands.push(vec![s01, s12, s20]);
        }
    }

    // 5. For `k == 2` with multiplicative radicands (e.g., `sqrt(a*b*c) + sqrt((1-a)*(1-b)*(1-c))`),
    //    try complementary factor pairs `w_1 = f_1, w_2 = f_2` where `f_1 + f_2` is a positive constant!
    if k == 2 {
        let mut f1s = Vec::new();
        let mut f2s = Vec::new();
        flatten_mul(&rad_terms[0].1, &mut f1s);
        flatten_mul(&rad_terms[1].1, &mut f2s);
        'pair_search: for e1 in &f1s {
            let Ok(p1) = Poly::from_expr(e1, limits) else {
                continue;
            };
            if p1.degree() == 0 {
                continue;
            }
            for e2 in &f2s {
                let Ok(p2) = Poly::from_expr(e2, limits) else {
                    continue;
                };
                if p2.degree() == 0 {
                    continue;
                }
                if let Ok(sum_p) = p1.add(&p2, limits)
                    && let Some(c) = sum_p.as_constant()
                    && c.is_positive()
                {
                    weight_cands.push(vec![p1, p2]);
                    break 'pair_search;
                }
            }
        }
    }

    for weights in weight_cands {
        if let Some(cert) = try_weighted_radical_cauchy(
            problem,
            &rad_terms,
            &weights,
            other_side,
            &r_sq_expr,
            rhs_rad.as_ref(),
            rad_on_lhs,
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

#[allow(clippy::too_many_arguments)]
fn try_weighted_radical_cauchy(
    problem: &Problem,
    rad_terms: &[(Poly, Expr, Poly, Poly)],
    weights: &[Poly],
    other_side: &Expr,
    r_sq_expr: &Expr,
    rhs_rad: Option<&(Poly, Expr, Poly, Poly)>,
    rad_on_lhs: bool,
    is_strict: bool,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = rad_terms.len();
    let mut w_sum = Poly::zero();
    for w in weights {
        w_sum = w_sum.add(w, limits).ok()?;
    }
    if w_sum.is_zero() {
        return None;
    }

    // Build reduced radical-free inequality:
    // `(sum w_i) * sum_i (P_i^2 * A_i / (w_i * B_i)) <= R^2` (or `< R^2`),
    // cancelling exact common factors (`w_i == P_i`, `w_i == P_i^2`, `A_i == w_i * Q_i`,
    // or 3-term cyclic `w_i == B_{(i+2)%3}` sharing LCM `B_0 * B_1 * B_2`)
    // so `reduced_prob` stays minimal-degree without spurious denominators!
    let sum_terms_expr = if k == 3
        && weights[0] == rad_terms[2].3
        && weights[1] == rad_terms[0].3
        && weights[2] == rad_terms[1].3
        && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
    {
        // Common denominator is `B_0 * B_1 * B_2`: term `i` gets missing factor `B_{(i+1)%3}`!
        let mut combined_num = Poly::zero();
        for i in 0..3 {
            let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
            let term_num = p_i_sq
                .mul(&rad_terms[i].2, limits)
                .ok()?
                .mul(&rad_terms[(i + 1) % 3].3, limits)
                .ok()?;
            combined_num = combined_num.add(&term_num, limits).ok()?;
        }
        let b_all = rad_terms[0]
            .3
            .mul(&rad_terms[1].3, limits)
            .ok()?
            .mul(&rad_terms[2].3, limits)
            .ok()?;
        Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
    } else if k == 3
        && weights[0] == rad_terms[1].3
        && weights[1] == rad_terms[2].3
        && weights[2] == rad_terms[0].3
        && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
    {
        // Common denominator is `B_0 * B_1 * B_2`: term `i` gets missing factor `B_{(i+2)%3}`!
        let mut combined_num = Poly::zero();
        for i in 0..3 {
            let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
            let term_num = p_i_sq
                .mul(&rad_terms[i].2, limits)
                .ok()?
                .mul(&rad_terms[(i + 2) % 3].3, limits)
                .ok()?;
            combined_num = combined_num.add(&term_num, limits).ok()?;
        }
        let b_all = rad_terms[0]
            .3
            .mul(&rad_terms[1].3, limits)
            .ok()?
            .mul(&rad_terms[2].3, limits)
            .ok()?;
        Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
    } else {
        let mut term_exprs = Vec::with_capacity(k);
        for (i, (p_i, raw_rad, a_i, b_i)) in rad_terms.iter().enumerate() {
            let p_i_sq = p_i.pow(2, limits).ok()?;
            let (num_p, den_p) = if weights[i] == p_i_sq {
                (a_i.clone(), b_i.clone())
            } else if weights[i] == *p_i {
                (p_i.mul(a_i, limits).ok()?, b_i.clone())
            } else if let Some(a_quot) = exact_mul_quotient(raw_rad, &weights[i], limits)
                && b_i == &Poly::one()
            {
                (p_i_sq.mul(&a_quot, limits).ok()?, Poly::one())
            } else {
                (
                    p_i_sq.mul(a_i, limits).ok()?,
                    weights[i].mul(b_i, limits).ok()?,
                )
            };
            let term_e = if den_p == Poly::one() {
                num_p.to_expr()
            } else {
                Expr::mk_div(num_p.to_expr(), den_p.to_expr())
            };
            term_exprs.push(term_e);
        }
        term_exprs.into_iter().reduce(Expr::mk_add)?
    };
    let lhs_reduced = if w_sum == Poly::one() {
        sum_terms_expr
    } else {
        Expr::mk_mul(w_sum.to_expr(), sum_terms_expr)
    };

    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: lhs_reduced.clone(),
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: r_sq_expr.clone(),
        }
    } else {
        Relation {
            lhs: r_sq_expr.clone(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: lhs_reduced.clone(),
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

    let reduced_cert = prove_via_buffalo_way(&reduced_prob, false, limits)
        .or_else(|| {
            prove_inequality_sos(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })
        .or_else(|| prove_via_buffalo_way(&reduced_prob, true, limits))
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

    lift_cauchy_case_split(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_weighted_radical_cauchy_leaf(
            leaf_prob,
            rad_terms,
            weights,
            &w_sum,
            &lhs_reduced,
            other_side,
            r_sq_expr,
            rhs_rad,
            rad_on_lhs,
            is_strict,
            &reduced_prob,
            leaf_cert,
            limits,
        )
    })
}

fn lift_cauchy_case_split<F>(
    problem: &Problem,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
    assemble_leaf: &F,
) -> Option<ProofCert>
where
    F: Fn(&Problem, &ProofCert) -> Option<ProofCert>,
{
    if let Some(cs) = &reduced_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            lift_cauchy_case_split(&nn_prob, &cs.nonneg_branch, limits, assemble_leaf)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            lift_cauchy_case_split(&np_prob, &cs.nonpos_branch, limits, assemble_leaf)?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }
    assemble_leaf(problem, reduced_cert)
}

#[allow(clippy::too_many_arguments)]
fn assemble_weighted_radical_cauchy_leaf(
    problem: &Problem,
    rad_terms: &[(Poly, Expr, Poly, Poly)],
    weights: &[Poly],
    w_sum: &Poly,
    lhs_reduced: &Expr,
    other_side: &Expr,
    r_sq_expr: &Expr,
    rhs_rad: Option<&(Poly, Expr, Poly, Poly)>,
    _rad_on_lhs: bool,
    is_strict: bool,
    _reduced_prob: &Problem,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = rad_terms.len();
    let _ = r_sq_expr;
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut w_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut w_prod = Poly::one();
    let mut w_prod_pos: Option<usize> = None;
    for w in weights {
        let wp = builder.prove_pos(&w.to_expr())?;
        w_pos_steps.push(wp);
        w_prod = w_prod.mul(w, limits).ok()?;
        w_prod_pos = Some(match w_prod_pos {
            None => wp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, wp)),
        });
    }
    let w_prod_pos = w_prod_pos?;

    let mut b_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut b_prod = Poly::one();
    let mut b_prod_pos: Option<usize> = None;
    for (_, _, _, b_i) in rad_terms {
        let bp = builder.prove_pos(&b_i.to_expr())?;
        b_pos_steps.push(bp);
        b_prod = b_prod.mul(b_i, limits).ok()?;
        b_prod_pos = Some(match b_prod_pos {
            None => bp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, bp)),
        });
    }
    let b_prod_pos = b_prod_pos?;

    // Lift all LHS radicands `rad_i = A_i / B_i` -> `__cr{idx}`.
    let mut rad_lift_map: BTreeMap<Expr, (String, usize, usize)> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut l_cnt = 0usize;
    for (_, raw_rad, a_i, b_i) in rad_terms {
        if !seen.insert(raw_rad.clone()) {
            continue;
        }
        let (nn_step, is_pos) = if *b_i == Poly::one()
            && let Some(ps) = builder.prove_pos(raw_rad)
        {
            (ps, true)
        } else if let Some(ps) = builder.prove_pos(&a_i.to_expr()) {
            (ps, true)
        } else if *b_i == Poly::one()
            && let Some(ns) = builder.prove_nonneg(raw_rad)
        {
            (ns, false)
        } else {
            (builder.prove_nonneg(&a_i.to_expr())?, false)
        };
        let v = format!("__cr{l_cnt}");
        l_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: raw_rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), r_nn);
        if is_pos {
            builder.pos_steps.insert(Poly::var(&v), r_nn);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![raw_rad.clone()]), r_nn));
            builder.denom_guards.push((Expr::Var(v.clone()), r_nn));
        }
        rad_lift_map.insert(raw_rad.clone(), (v, r_nn, r_eq));
    }

    // Lift RHS radical `rad_R = N_R / D_R` if present.
    let rhs_is_div_sqrt = matches!(
        other_side,
        Expr::Div(_, den) if matches!(den.as_ref(), Expr::Call(fn_name, args) if fn_name == "sqrt" && args.len() == 1)
    );
    let rhs_lifted: (Expr, Option<(Poly, Poly, usize, bool)>) =
        if let Some((pr, raw_rad_r, nr, dr)) = rhs_rad {
            let (v, _, r_eq) = if let Some(existing) = rad_lift_map.get(raw_rad_r) {
                existing.clone()
            } else {
                let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(&nr.to_expr()) {
                    (ps, true)
                } else {
                    (builder.prove_nonneg(&nr.to_expr())?, false)
                };
                let v = format!("__cr{l_cnt}");
                let lidx = builder.radical_lifts.len();
                builder.radical_lifts.push(RadicalLift {
                    var: v.clone(),
                    radicand: raw_rad_r.clone(),
                    nonneg_step: nn_step,
                    degree: 2,
                });
                let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
                let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
                builder.nonneg_steps.insert(Poly::var(&v), r_nn);
                if is_pos {
                    builder.pos_steps.insert(Poly::var(&v), r_nn);
                    builder
                        .denom_guards
                        .push((Expr::Call("sqrt".into(), vec![raw_rad_r.clone()]), r_nn));
                    builder.denom_guards.push((Expr::Var(v.clone()), r_nn));
                }
                rad_lift_map.insert(raw_rad_r.clone(), (v.clone(), r_nn, r_eq));
                (v, r_nn, r_eq)
            };
            let rhs_e = other_side.replace_frac_power(raw_rad_r, 2, &v);
            (rhs_e, Some((pr.clone(), dr.clone(), r_eq, rhs_is_div_sqrt)))
        } else {
            (other_side.clone(), None)
        };

    // Guard all denominators inside radicands first (before `replace_frac_power` hides them!),
    // then guard remaining denominators in `lifted_rad_side` and `rhs_lifted.0` (so `1 / sqrt(d)` is guarded via `__cr > 0`).
    for (_, raw_rad, _, _) in rad_terms {
        if !builder.guard_all_denominators(raw_rad) {
            return None;
        }
    }
    if let Some((_, raw_rad_r, _, _)) = rhs_rad
        && !builder.guard_all_denominators(raw_rad_r)
    {
        return None;
    }
    let mut lifted_rad_side = if _rad_on_lhs {
        problem.goal.lhs.clone()
    } else {
        problem.goal.rhs.clone()
    };
    for (raw_rad, (v, _, _)) in &rad_lift_map {
        lifted_rad_side = lifted_rad_side.replace_frac_power(raw_rad, 2, v);
    }
    if !builder.guard_all_denominators(&lifted_rad_side)
        || !builder.guard_all_denominators(&rhs_lifted.0)
    {
        return None;
    }

    // Build `sum_pr_poly = sum_i P_i * r_i`.
    let mut sum_pr_poly = Poly::zero();
    for (p_i, raw_rad, _, _) in rad_terms {
        let (v, _, _) = &rad_lift_map[raw_rad];
        sum_pr_poly = sum_pr_poly
            .add(&p_i.mul(&Poly::var(v), limits).ok()?, limits)
            .ok()?;
    }

    // Inline-expand weighted Cauchy-Schwarz:
    // `sum_{i<j} (w_i * P_j * r_j - w_j * P_i * r_i)^2 * prod_{m!=i,j} w_m >= 0`.
    let mut cs_sq_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let (vi, _, _) = &rad_lift_map[&rad_terms[i].1];
            let (vj, _, _) = &rad_lift_map[&rad_terms[j].1];
            let term_a = weights[i]
                .mul(&rad_terms[j].0, limits)
                .ok()?
                .mul(&Poly::var(vj), limits)
                .ok()?;
            let term_b = weights[j]
                .mul(&rad_terms[i].0, limits)
                .ok()?
                .mul(&Poly::var(vi), limits)
                .ok()?;
            let diff_ij = term_a.sub(&term_b, limits).ok()?;
            let mut sq = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            for (m, &wm_pos) in w_pos_steps.iter().enumerate() {
                if m != i && m != j {
                    sq = builder.push_step(L0Rule::MulNonNeg(sq, wm_pos));
                }
            }
            cs_sq_sum = Some(match cs_sq_sum {
                None => sq,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, sq)),
            });
        }
    }
    let cs_sq_base = builder.push_step(L0Rule::MulNonNeg(cs_sq_sum?, b_prod_pos));

    // Substitute `B_i * r_i^2 - A_i = 0` to obtain:
    // `cs_target = W_sum * sum_i (P_i^2 * A_i * prod_{m!=i}(w_m * B_m)) - W_prod * B_prod * (sum P_i r_i)^2 >= 0`.
    let mut cs_ideal: Vec<(Expr, usize)> = Vec::with_capacity(k);
    let mut sum_num = Poly::zero();
    for i in 0..k {
        let mut prod_wb_except = Poly::one();
        for m in 0..k {
            if m != i {
                prod_wb_except = prod_wb_except
                    .mul(&weights[m], limits)
                    .ok()?
                    .mul(&rad_terms[m].3, limits)
                    .ok()?;
            }
        }
        let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
        let p2_prod = p_i_sq.mul(&prod_wb_except, limits).ok()?;
        let (_, _, r_eq) = rad_lift_map[&rad_terms[i].1];
        let coeff = w_sum.mul(&p2_prod, limits).ok()?.neg();
        cs_ideal.push((coeff.to_expr(), r_eq));
        sum_num = sum_num
            .add(&p2_prod.mul(&rad_terms[i].2, limits).ok()?, limits)
            .ok()?;
    }
    let wb_prod = w_prod.mul(&b_prod, limits).ok()?;
    let cs_target_poly = w_sum
        .mul(&sum_num, limits)
        .ok()?
        .sub(
            &wb_prod
                .mul(&sum_pr_poly.pow(2, limits).ok()?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let cs_ge = builder.push_step(L0Rule::PolyIdentity {
        target: cs_target_poly.to_expr(),
        base: Some(cs_sq_base),
        ideal_terms: cs_ideal,
    });

    // Compute exact denominators `(dl_r, dr_r)` of `reduced_prob` so we cancel the middle term cleanly!
    let (_, dl_r) = Poly::rational_from_expr(lhs_reduced, limits).ok()?;
    let (nr_r, dr_r) = Poly::rational_from_expr(r_sq_expr, limits).ok()?;
    let dl_r_pos = builder.prove_pos(&dl_r.to_expr())?;
    let dr_r_pos = builder.prove_pos(&dr_r.to_expr())?;
    let wb_prod_pos = builder.push_step(L0Rule::MulPos(w_prod_pos, b_prod_pos));

    // Splice `reduced_cert.steps` (`dl_r * nr_r - dr_r * nl_r >= 0` or `> 0`) and its homogenization!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Combine `reduced_concl` and `cs_ge` with minimal denominator degree (avoiding `dl_r * wb_prod` blowup
    // whenever `dl_r` already equals `wb_prod`, `w_prod`, or `b_prod`!).
    let (scaled_red, scaled_cs, cancel_poly, cancel_pos) = if dl_r == wb_prod {
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (reduced_concl, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else if dl_r == w_prod {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, b_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, b_prod_pos))
        };
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (sc_red, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else if dl_r == b_prod {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, w_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, w_prod_pos))
        };
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (sc_red, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, wb_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, wb_prod_pos))
        };
        let dr_dl_pos = builder.push_step(L0Rule::MulPos(dr_r_pos, dl_r_pos));
        let sc_cs = builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_dl_pos));
        let cp = dl_r.mul(&wb_prod, limits).ok()?;
        let cp_pos = builder.push_step(L0Rule::MulPos(dl_r_pos, wb_prod_pos));
        (sc_red, sc_cs, cp, cp_pos)
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_red, scaled_cs));

    // Divide out `cancel_poly > 0` to get `nr_r - dr_r * (sum P_i r_i)^2 >= 0` (or `> 0`)!
    let sq_diff_r = nr_r
        .sub(
            &dr_r.mul(&sum_pr_poly.pow(2, limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?;
    let combined_id = builder.push_step(L0Rule::PolyIdentity {
        target: cancel_poly.mul(&sq_diff_r, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let sq_diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: combined_id,
        pos_factor_step: cancel_pos,
        quotient: sq_diff_r.to_expr(),
    });

    // Now convert `nr_r - dr_r * (sum P_i r_i)^2` into `(r_num)^2 - (d_other * sum P_i r_i)^2`!
    let (r_num, d_other) = Poly::rational_from_expr(&rhs_lifted.0, limits).ok()?;
    let rhs_side_poly = d_other.mul(&sum_pr_poly, limits).ok()?;
    let target_poly = r_num.sub(&rhs_side_poly, limits).ok()?;
    let conj_poly = r_num.add(&rhs_side_poly, limits).ok()?;
    let expected_prod = conj_poly.mul(&target_poly, limits).ok()?;

    // Handle RHS radical substitution (`dr * r_rhs^2 - nr = 0`) if `R` had a `sqrt`.
    let (final_sq_step, rhs_ideal, extra_dr_pos) =
        if let Some((pr, dr_rad, r_eq, is_div_sqrt)) = rhs_lifted.1 {
            if is_div_sqrt {
                // `other_side = num / sqrt(d)`, so `r_num = num`, `d_other = r_rhs`,
                // `expected_prod = num^2 - r_rhs^2 * (sum P_i r_i)^2`,
                // `sq_diff_r = num^2 - d * (sum P_i r_i)^2`,
                // `expected_prod = sq_diff_r + (-(sum P_i r_i)^2) * (r_rhs^2 - d)`!
                let neg_sum_sq = sum_pr_poly.pow(2, limits).ok()?.neg();
                (sq_diff_step, vec![(neg_sum_sq.to_expr(), r_eq)], None)
            } else {
                // `r_sq_expr = pr^2 * nr / dr_rad`, and `rhs_lifted.0 = pr * r_rhs` has rational form
                // `r_num / d_other` (where `d_other` may be a positive rational constant, e.g. `3` for `(1/3)*sqrt(3)`!).
                // `expected_prod = r_num^2 - d_other^2 * (sum P_i r_i)^2`
                // `= d_other^2 * (pr^2 * r_rhs^2 - (sum P_i r_i)^2)`.
                if dr_r != dr_rad {
                    return None;
                }
                let d_other_c = d_other.as_constant()?;
                if !d_other_c.is_positive() {
                    return None;
                }
                let d2 = &d_other_c * &d_other_c;
                let scaled_sq_step = if d2.is_one() {
                    sq_diff_step
                } else {
                    let d2_pos = builder.push_step(L0Rule::ConstPos(d2.clone()));
                    builder.push_step(L0Rule::MulNonNeg(d2_pos, sq_diff_step))
                };
                let pr2 = pr.pow(2, limits).ok()?.scale(&d2);
                let dr_pos = if dr_rad == Poly::one() {
                    None
                } else {
                    Some(builder.prove_pos(&dr_rad.to_expr())?)
                };
                (scaled_sq_step, vec![(pr2.to_expr(), r_eq)], dr_pos)
            }
        } else {
            (sq_diff_step, vec![], None)
        };

    let prod_target = if let Some((_, dr_rad, _)) = &rhs_rad.as_ref().map(|(p, _, _, d)| (p, d, 0))
        && extra_dr_pos.is_some()
    {
        dr_rad.mul(&expected_prod, limits).ok()?
    } else {
        expected_prod.clone()
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: prod_target.to_expr(),
        base: Some(final_sq_step),
        ideal_terms: rhs_ideal,
    });
    let unscaled_prod_step = if let Some(dp) = extra_dr_pos {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: dp,
            quotient: expected_prod.to_expr(),
        })
    } else {
        prod_step
    };

    // Close with `DivPosFactor` if `conj_poly > 0`, otherwise `NonNegSquareDiff`!
    let concl = if let Some(conj_pos) = builder.prove_pos(&conj_poly.to_expr()) {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: unscaled_prod_step,
            pos_factor_step: conj_pos,
            quotient: target_poly.to_expr(),
        })
    } else {
        let lhs_nn = builder.prove_nonneg(&r_num.to_expr())?;
        let rhs_nn = builder.prove_nonneg(&rhs_side_poly.to_expr())?;
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff: unscaled_prod_step,
        })
    };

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

fn flatten_mul(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// If `rad_expr` is a product of factors and one factor equals `divisor`, return the product of the remaining factors.
fn exact_mul_quotient(rad_expr: &Expr, divisor: &Poly, limits: PolyLimits) -> Option<Poly> {
    let mut factors = Vec::new();
    flatten_mul(rad_expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut removed = false;
    let mut quot = Poly::one();
    for f in &factors {
        let fp = Poly::from_expr(f, limits).ok()?;
        if !removed && fp == *divisor {
            removed = true;
        } else {
            quot = quot.mul(&fp, limits).ok()?;
        }
    }
    if removed { Some(quot) } else { None }
}

/// Extract `(P, raw_rad_expr, A, B)` from `P * sqrt(A / B)` where `P, A, B` are polynomials (`B > 0`).
fn extract_poly_sqrt_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr, Poly, Poly)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            let (a, b) = Poly::rational_from_expr(&args[0], limits).ok()?;
            Some((Poly::one(), args[0].clone(), a, b))
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && a.denominators().iter().all(|d| d.free_vars().is_empty())
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, rad, na, nb));
            }
            if !b.has_radicals()
                && b.denominators().iter().all(|d| d.free_vars().is_empty())
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, rad, na, nb));
            }
            None
        }
        Expr::Div(num, den) => {
            if !den.has_radicals()
                && let Ok(c) = den.eval_rational(&BTreeMap::new())
                && c.is_positive()
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(num, limits)
            {
                return Some((p.scale(&(BigRational::one() / c)), rad, na, nb));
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
    if reduced_cert.homogenization.is_some() || !reduced_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_cauchy_case_split(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_reverse_amgm_leaf(leaf_prob, &terms, other_side, is_strict, leaf_cert, limits)
    })
}

fn assemble_reverse_amgm_leaf(
    problem: &Problem,
    terms: &[(Poly, Poly, BigRational, BigRational, String, u32, u32)],
    other_side: &Expr,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if reduced_cert.homogenization.is_some() || !reduced_cert.radical_lifts.is_empty() {
        return None;
    }
    let k = terms.len();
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

    for (n_p, d_p, c, d, var, deg_k, deg_m) in terms {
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
        L0Rule::NonNegSquareDiff {
            lhs_nonneg,
            rhs_nonneg,
            sq_diff,
        } => L0Rule::NonNegSquareDiff {
            lhs_nonneg: remap[*lhs_nonneg],
            rhs_nonneg: remap[*rhs_nonneg],
            sq_diff: remap[*sq_diff],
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
        Expr::Mul(a, b) if a.eval_rational(&BTreeMap::new()).is_ok_and(|c| c.is_one()) => {
            flatten_add(b, out);
        }
        Expr::Mul(a, b) if b.eval_rational(&BTreeMap::new()).is_ok_and(|c| c.is_one()) => {
            flatten_add(a, out);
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
        L0Rule::NonNegSquareDiff {
            lhs_nonneg,
            rhs_nonneg,
            sq_diff,
        } => L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nonneg + offset,
            rhs_nonneg: rhs_nonneg + offset,
            sq_diff: sq_diff + offset,
        },
        L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(*i),
        L0Rule::RadicalEq(i) => L0Rule::RadicalEq(*i),
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    }
}

/// Detect a pair of equal-coefficient positive power terms `c*(x^p + y^p)` (`p in {3, 4, 5}`)
/// inside denominator `d_poly`, returning `(d_lower, c, var_x, var_y, p)` where `d_poly >= d_lower`.
fn detect_denom_pow_pair(
    d_poly: &Poly,
    vars: &[String],
    limits: PolyLimits,
) -> Option<(Poly, BigRational, String, String, u32)> {
    for p in [3u32, 4u32, 5u32] {
        let mut candidates: Vec<(String, BigRational)> = Vec::new();
        for (m, c) in d_poly.terms() {
            if c.is_positive()
                && m.powers().len() == 1
                && let Some((v, &e)) = m.powers().iter().next()
                && e == p
                && vars.contains(v)
            {
                candidates.push((v.clone(), c.clone()));
            }
        }
        for i in 0..candidates.len() {
            for j in (i + 1)..candidates.len() {
                if candidates[i].1 == candidates[j].1 {
                    let c = candidates[i].1.clone();
                    let vx = &candidates[i].0;
                    let vy = &candidates[j].0;
                    let px = Poly::var(vx);
                    let py = Poly::var(vy);
                    let orig_pair = px
                        .pow(p, limits)
                        .ok()?
                        .add(&py.pow(p, limits).ok()?, limits)
                        .ok()?
                        .scale(&c);
                    let lb_pair = match p {
                        3 => px
                            .mul(&py, limits)
                            .ok()?
                            .mul(&px.add(&py, limits).ok()?, limits)
                            .ok()?
                            .scale(&c),
                        4 => {
                            let x2_y2 = px
                                .pow(2, limits)
                                .ok()?
                                .add(&py.pow(2, limits).ok()?, limits)
                                .ok()?;
                            px.mul(&py, limits)
                                .ok()?
                                .mul(&x2_y2, limits)
                                .ok()?
                                .scale(&c)
                        }
                        5 => px
                            .pow(2, limits)
                            .ok()?
                            .mul(&py.pow(2, limits).ok()?, limits)
                            .ok()?
                            .mul(&px.add(&py, limits).ok()?, limits)
                            .ok()?
                            .scale(&c),
                        _ => unreachable!(),
                    };
                    let d_lower = d_poly
                        .sub(&orig_pair, limits)
                        .ok()?
                        .add(&lb_pair, limits)
                        .ok()?;
                    return Some((d_lower, c, vx.clone(), vy.clone(), p));
                }
            }
        }
    }
    None
}

/// Pure-L0 Termwise Denominator Power-Sum AM-GM Bounding for upper-bound rational sums
/// `sum_i (N_i / D_i) <= R` (or `< R`, or `R >= sum ...`):
/// Replaces `c*(x^3 + y^3) >= c*xy(x+y)`, `c*(x^4 + y^4) >= c*xy(x^2+y^2)`, or
/// `c*(x^5 + y^5) >= c*x^2*y^2*(x+y)` inside each denominator `D_i`, solves the simplified
/// upper-bound inequality, and inline-expands the exact L0 gap proof!
pub fn prove_via_denom_pow_amgm(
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
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    type TermInfo = (Poly, Poly, Poly, Option<(BigRational, String, String, u32)>);
    let mut terms: Vec<TermInfo> = Vec::with_capacity(k);
    let mut lowered_any = false;
    let mut red_exprs: Vec<Expr> = Vec::with_capacity(k);

    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if let Some((d_low, c, vx, vy, p)) = detect_denom_pow_pair(&d_p, &problem.variables, limits)
        {
            lowered_any = true;
            red_exprs.push(Expr::mk_div(n_p.to_expr(), d_low.to_expr()));
            terms.push((n_p, d_p, d_low, Some((c, vx, vy, p))));
        } else {
            red_exprs.push(t.clone());
            terms.push((n_p, d_p.clone(), d_p, None));
        }
    }
    if !lowered_any {
        return None;
    }

    let red_sum = red_exprs.into_iter().reduce(Expr::mk_add)?;
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: red_sum,
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: red_sum,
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
        prove_via_complement_titu(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })
    .or_else(|| {
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if !reduced_cert.radical_lifts.is_empty() || reduced_cert.case_split.is_some() {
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

    let mut d_orig_pos = Vec::with_capacity(k);
    let mut d_low_pos = Vec::with_capacity(k);
    let mut d_orig_prod_pos: Option<usize> = None;
    let mut d_low_prod = Poly::one();
    let mut d_low_prod_pos: Option<usize> = None;
    for (_, d_orig, d_low, _) in &terms {
        let dop = builder.prove_pos(&d_orig.to_expr())?;
        let dlp = builder.prove_pos(&d_low.to_expr())?;
        d_orig_pos.push(dop);
        d_low_pos.push(dlp);
        d_orig_prod_pos = Some(match d_orig_prod_pos {
            None => dop,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dop)),
        });
        d_low_prod = d_low_prod.mul(d_low, limits).ok()?;
        d_low_prod_pos = Some(match d_low_prod_pos {
            None => dlp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dlp)),
        });
    }
    let d_orig_prod_pos = d_orig_prod_pos?;
    let d_low_prod_pos = d_low_prod_pos?;

    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Emit each termwise gap `N_i * (D_i - D_i') * d_other * prod_{j != i} (D_j * D_j') >= 0`!
    let mut total_gap: Option<usize> = None;
    for (i, (n_p, _, _, info)) in terms.iter().enumerate() {
        let Some((c, vx, vy, p)) = info else {
            continue;
        };
        let n_nn = builder.prove_nonneg(&n_p.to_expr())?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(vx.clone()),
            Expr::Var(vy.clone()),
        )));
        let c_pos = builder.push_step(L0Rule::ConstPos(c.clone()));
        let mut gap_i = builder.push_step(L0Rule::MulNonNeg(c_pos, sq));
        match p {
            3 => {
                let x_plus_y = builder
                    .prove_nonneg(&Expr::mk_add(Expr::Var(vx.clone()), Expr::Var(vy.clone())))?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, x_plus_y));
            }
            4 => {
                let q = Expr::mk_add(
                    Expr::mk_add(
                        Expr::mk_pow(Expr::Var(vx.clone()), Expr::int(2)),
                        Expr::mk_mul(Expr::Var(vx.clone()), Expr::Var(vy.clone())),
                    ),
                    Expr::mk_pow(Expr::Var(vy.clone()), Expr::int(2)),
                );
                let q_nn = builder.prove_nonneg(&q)?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, q_nn));
            }
            5 => {
                let x_plus_y = builder
                    .prove_nonneg(&Expr::mk_add(Expr::Var(vx.clone()), Expr::Var(vy.clone())))?;
                let q = Expr::mk_add(
                    Expr::mk_add(
                        Expr::mk_pow(Expr::Var(vx.clone()), Expr::int(2)),
                        Expr::mk_mul(Expr::Var(vx.clone()), Expr::Var(vy.clone())),
                    ),
                    Expr::mk_pow(Expr::Var(vy.clone()), Expr::int(2)),
                );
                let q_nn = builder.prove_nonneg(&q)?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, x_plus_y));
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, q_nn));
            }
            _ => return None,
        }
        gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, n_nn));
        if let Some(do_pos) = d_other_pos {
            gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, do_pos));
        }
        for j in 0..k {
            if j != i {
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, d_orig_pos[j]));
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, d_low_pos[j]));
            }
        }
        total_gap = Some(match total_gap {
            None => gap_i,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, gap_i)),
        });
    }

    // Splice `reduced_cert` and multiply by `prod_i D_i > 0`!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let red_concl = reduced_cert.conclusion + offset;
    let scaled_red = if is_strict {
        builder.push_step(L0Rule::MulPos(red_concl, d_orig_prod_pos))
    } else {
        builder.push_step(L0Rule::MulNonNeg(red_concl, d_orig_prod_pos))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_red, total_gap?));

    // Match `d_low_prod * target_poly` and divide by `d_low_prod > 0`!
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
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: d_low_prod.mul(&target_poly, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: d_low_prod_pos,
        quotient: target_poly.to_expr(),
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Ultra-fast (< 1 ms, zero-SDP) pure-L0 proof for degree-7 cyclic reciprocal-pair sums
/// (`sum_{cyc} 1/(a*(1+b)) >= 3/(1+a*b*c)` and its algebraic equivalents such as
/// `3 + sum a + sum 1/a + sum a/b >= 3*(a+1)(b+1)(c+1)/(1+a*b*c)`), using the exact 3-term SOS identity:
///   `b*c*(1+c)*(1 - a*b)^2 + c*a*(1+a)*(1 - b*c)^2 + a*b*(1+b)*(1 - c*a)^2 >= 0`.
pub fn prove_via_cyclic_recip_pair(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    if !matches!(target.degree(), 7 | 10 | 13) {
        return None;
    }

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let abc = Poly::var(v0)
        .mul(&Poly::var(v1), limits)
        .ok()?
        .mul(&Poly::var(v2), limits)
        .ok()?;
    for perm in [[v0, v1, v2], [v0, v2, v1]] {
        let pa = Poly::var(perm[0]);
        let pb = Poly::var(perm[1]);
        let pc = Poly::var(perm[2]);
        let one = Poly::one();
        let t1 = pb
            .mul(&pc, limits)
            .ok()?
            .mul(&one.add(&pc, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pa.mul(&pb, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let t2 = pc
            .mul(&pa, limits)
            .ok()?
            .mul(&one.add(&pa, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pb.mul(&pc, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let t3 = pa
            .mul(&pb, limits)
            .ok()?
            .mul(&one.add(&pb, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pc.mul(&pa, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let p_base = t1.add(&t2, limits).ok()?.add(&t3, limits).ok()?;
        let abc_pow = if target == p_base {
            0u32
        } else if target == abc.mul(&p_base, limits).ok()? {
            1u32
        } else if target == abc.pow(2, limits).ok()?.mul(&p_base, limits).ok()? {
            2u32
        } else {
            continue;
        };

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        if !builder.guard_all_denominators(&problem.goal.lhs)
            || !builder.guard_all_denominators(&problem.goal.rhs)
        {
            return None;
        }
        let w1 = builder.prove_pos(
            &pb.mul(&pc, limits)
                .ok()?
                .mul(&one.add(&pc, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let w2 = builder.prove_pos(
            &pc.mul(&pa, limits)
                .ok()?
                .mul(&one.add(&pa, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let w3 = builder.prove_pos(
            &pa.mul(&pb, limits)
                .ok()?
                .mul(&one.add(&pb, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pa.mul(&pb, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pb.mul(&pc, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let sq3 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pc.mul(&pa, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let m1 = builder.push_step(L0Rule::MulNonNeg(w1, sq1));
        let m2 = builder.push_step(L0Rule::MulNonNeg(w2, sq2));
        let m3 = builder.push_step(L0Rule::MulNonNeg(w3, sq3));
        let s12 = builder.push_step(L0Rule::AddNonNeg(m1, m2));
        let mut s_all = builder.push_step(L0Rule::AddNonNeg(s12, m3));
        if abc_pow > 0 {
            let abc_pos = builder.prove_pos(&abc.to_expr())?;
            for _ in 0..abc_pow {
                s_all = builder.push_step(L0Rule::MulNonNeg(s_all, abc_pos));
            }
        }
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(s_all),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Denominator Quadratic-Lower + Complement Cauchy-Schwarz (`a^2+b^2+c^2 = 3 |- sum a/(a^2+2b+3) <= 1/2`):
/// 1. `a^2 + 2*b + 3 - 2*(a + b + 1) = (a - 1)^2 >= 0` -> `a/(a^2+2b+3) <= a/(2*(a+b+1))`.
/// 2. `1/2 - sum a/(2*(a+b+1)) = (1/2) * (sum (b+1)/(a+b+1) - 2) >= 0` via Cauchy-Schwarz
///    `(sum (b+1)/(a+b+1)) * (sum (b+1)*(a+b+1)) >= (a+b+c+3)^2 = 2 * sum (b+1)*(a+b+1)` (mod `a^2+b^2+c^2 = 3`)!
pub fn prove_denom_quad_lower_cauchy(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::new(
            num_bigint::BigInt::from(1),
            num_bigint::BigInt::from(2),
        ))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s2_m_3 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s2_m_3 {
                Some((idx, 1i64))
            } else if n == s2_m_3.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let exp_den = pv[i]
                .pow(2, limits)
                .ok()?
                .add(&pv[j].scale(&c_int(2)), limits)
                .ok()?
                .add(&Poly::constant(c_int(3)), limits)
                .ok()?;
            if np == pv[i] && dp == exp_den && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Step 1: `D_i = v_i^2 + 2*v_j + 3 > 0`, `L_i = v_i + v_j + 1 > 0`, `D_i - 2*L_i = (v_i - 1)^2 >= 0`!
    // Step 2: Cauchy-Schwarz on `sum (v_j + 1) / L_i >= 2`!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos = Vec::with_capacity(3);
    let mut l_polys = Vec::with_capacity(3);
    let mut l_pos = Vec::with_capacity(3);
    let mut w_polys = Vec::with_capacity(3); // `v_j + 1`
    let mut w_pos = Vec::with_capacity(3);
    let mut gap_steps = Vec::with_capacity(3); // `v_i * (D_i - 2*L_i) >= 0`
    for i in 0..3 {
        let j = (i + 1) % 3;
        let di = pv[i]
            .pow(2, limits)
            .ok()?
            .add(&pv[j].scale(&c_int(2)), limits)
            .ok()?
            .add(&Poly::constant(c_int(3)), limits)
            .ok()?;
        let li = pv[i]
            .add(&pv[j], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?;
        let wi = pv[j].add(&Poly::one(), limits).ok()?;
        let di_p = builder.prove_pos(&di.to_expr())?;
        let li_p = builder.prove_pos(&li.to_expr())?;
        let wi_p = builder.prove_pos(&wi.to_expr())?;
        let vi_p = builder.prove_pos(&pv[i].to_expr())?;
        let sq_i = builder.push_step(L0Rule::SquareNonNeg(
            pv[i].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let gap_i = builder.push_step(L0Rule::MulNonNeg(vi_p, sq_i));
        d_polys.push(di);
        d_pos.push(di_p);
        l_polys.push(li);
        l_pos.push(li_p);
        w_polys.push(wi);
        w_pos.push(wi_p);
        gap_steps.push(gap_i);
    }

    // Cauchy-Schwarz: `(sum w_i / L_i) * (sum w_i * L_i) - (sum w_i)^2 = sum_{i<j} w_i*w_j*(L_i - L_j)^2 / (L_i*L_j) >= 0`!
    // Multiply by `L_0*L_1*L_2`:
    let mut cs_acc: Option<usize> = None;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let diff_ij = l_polys[i].sub(&l_polys[j], limits).ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let ww = builder.push_step(L0Rule::MulPos(w_pos[i], w_pos[j]));
            let wwl = builder.push_step(L0Rule::MulPos(ww, l_pos[k]));
            let term = builder.push_step(L0Rule::MulNonNeg(wwl, sq_ij));
            cs_acc = Some(match cs_acc {
                None => term,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
    }
    let cs_s = cs_acc?;
    let mut sum_wl = Poly::zero();
    for i in 0..3 {
        sum_wl = sum_wl
            .add(&w_polys[i].mul(&l_polys[i], limits).ok()?, limits)
            .ok()?;
    }
    let sum_wl_pos = builder.prove_pos(&sum_wl.to_expr())?;
    let prod_l = l_polys[0]
        .mul(&l_polys[1], limits)
        .ok()?
        .mul(&l_polys[2], limits)
        .ok()?;
    let prod_l_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(l_pos[0], l_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, l_pos[2]))
    };
    let prod_d_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(d_pos[0], d_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, d_pos[2]))
    };

    // `(sum w_i/L_i - 2) * prod_l * sum_wl = cs_s + prod_l * (s2 - 3)` (since `(sum w_i)^2 - 2*sum_wl = s2 - 3`!)
    // And `(sum w_i/L_i - 2) * prod_l = (1 - sum v_i/L_i) * prod_l`!
    let mut sum_v_over_l_num = Poly::zero();
    for (i, pvi) in pv.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        sum_v_over_l_num = sum_v_over_l_num
            .add(
                &pvi.mul(&l_polys[j], limits)
                    .ok()?
                    .mul(&l_polys[k], limits)
                    .ok()?,
                limits,
            )
            .ok()?;
    }
    let red_target = prod_l.sub(&sum_v_over_l_num, limits).ok()?;
    let red_prod_s = builder.push_step(L0Rule::PolyIdentity {
        target: sum_wl.mul(&red_target, limits).ok()?.to_expr(),
        base: Some(cs_s),
        ideal_terms: vec![(prod_l.scale(&c_int(-eq_sign)).to_expr(), eq_step)],
    });
    let red_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: red_prod_s,
        pos_factor_step: sum_wl_pos,
        quotient: red_target.to_expr(),
    });

    // Combine `prod_d * red_s + sum_i gap_i * prod_{j!=i} (D_j * L_j) = prod_l * (prod_d - 2 * sum v_i * prod_{j!=i} D_j)`!
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, red_s));
    for (i, &gi) in gap_steps.iter().enumerate() {
        let mut t = gi;
        for j in 0..3 {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, d_pos[j]));
                t = builder.push_step(L0Rule::MulNonNeg(t, l_pos[j]));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    // Handle both `Expr::Div(1, 2)` (`gdr = 2`, `goal_target = prod_d - 2*sum`) and
    // `Expr::Num(1/2)` (`gdr = 1`, `goal_target = (1/2)*(prod_d - 2*sum)` from `solve_bound`!).
    let rhs_den_c = if problem.goal.op == RelOp::Le {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(2);
    let scaled_total = if scale_rat == c_int(1) {
        total
    } else {
        let sc_s = builder.push_step(L0Rule::ConstPos(scale_rat));
        builder.push_step(L0Rule::MulNonNeg(sc_s, total))
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: prod_l.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_l_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `sum 1/(a+b+1) >= 1 |- a+b+c >= ab+bc+ca` Engine:
/// 1. `2 - sum (a+b)/(a+b+1) = sum 1/(a+b+1) - 1 >= 0`.
/// 2. Cauchy-Schwarz: `(sum (a+b)/(a+b+1)) * (sum (a+b)*(a+b+1)) >= (2*(a+b+c))^2`.
/// 3. Combine: `2 * sum (a+b)*(a+b+1) - 4*(a+b+c)^2 = 4*(a+b+c - (ab+bc+ca)) >= 0`!
pub fn prove_recip_sum_ge_1_cauchy(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let e2 = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let exp_goal = s1.sub(&e2, limits).ok()?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };
    if goal_target != exp_goal {
        return None;
    }

    // Match `1/(a+b+1) + 1/(b+c+1) + 1/(c+a+1) >= 1`!
    let l_polys = [
        pv[0]
            .add(&pv[1], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
        pv[1]
            .add(&pv[2], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
        pv[2]
            .add(&pv[0], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
    ];
    let w_polys = [
        pv[0].add(&pv[1], limits).ok()?,
        pv[1].add(&pv[2], limits).ok()?,
        pv[2].add(&pv[0], limits).ok()?,
    ];
    let prod_l = l_polys[0]
        .mul(&l_polys[1], limits)
        .ok()?
        .mul(&l_polys[2], limits)
        .ok()?;
    let assump_target = l_polys[1]
        .mul(&l_polys[2], limits)
        .ok()?
        .add(&l_polys[2].mul(&l_polys[0], limits).ok()?, limits)
        .ok()?
        .add(&l_polys[0].mul(&l_polys[1], limits).ok()?, limits)
        .ok()?
        .sub(&prod_l, limits)
        .ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            let raw = nl
                .mul(&dr, limits)
                .ok()?
                .sub(&nr.mul(&dl, limits).ok()?, limits)
                .ok()?;
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => return None,
            };
            (d == assump_target).then_some(idx)
        })?;

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let a_step = builder.push_step(L0Rule::Assume(assump_idx));

    let mut l_pos = Vec::with_capacity(3);
    let mut w_pos = Vec::with_capacity(3);
    let mut sum_wl = Poly::zero();
    for i in 0..3 {
        l_pos.push(builder.prove_pos(&l_polys[i].to_expr())?);
        w_pos.push(builder.prove_pos(&w_polys[i].to_expr())?);
        sum_wl = sum_wl
            .add(&w_polys[i].mul(&l_polys[i], limits).ok()?, limits)
            .ok()?;
    }
    let sum_wl_pos = builder.prove_pos(&sum_wl.to_expr())?;
    let prod_l_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(l_pos[0], l_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, l_pos[2]))
    };

    // Cauchy-Schwarz: `prod_l * ((sum w_i/L_i) * sum_wl - (sum w_i)^2) = sum_{i<j} w_i*w_j*(L_i - L_j)^2 * L_k >= 0`!
    let mut cs_acc: Option<usize> = None;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(
                l_polys[i].sub(&l_polys[j], limits).ok()?.to_expr(),
            ));
            let ww = builder.push_step(L0Rule::MulPos(w_pos[i], w_pos[j]));
            let wwl = builder.push_step(L0Rule::MulPos(ww, l_pos[k]));
            let t = builder.push_step(L0Rule::MulNonNeg(wwl, sq_ij));
            cs_acc = Some(match cs_acc {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_s = cs_acc?;
    // Combine `sum_wl * a_step + cs_s = prod_l * (2*sum_wl - 4*s1^2) = 4 * prod_l * (s1 - e2)`!
    let sw_a = builder.push_step(L0Rule::MulNonNeg(sum_wl_pos, a_step));
    let total = builder.push_step(L0Rule::AddNonNeg(sw_a, cs_s));
    let four_prod_l = prod_l.scale(&c_int(4));
    let c4 = builder.push_step(L0Rule::ConstPos(c_int(4)));
    let four_prod_l_pos = builder.push_step(L0Rule::MulPos(c4, prod_l_pos));
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: four_prod_l.mul(&exp_goal, limits).ok()?.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: four_prod_l_pos,
        quotient: exp_goal.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Shifted Weighted Nesbitt (`sum w_i*a_i/(b_i+c_i) >= (1/2)*(sum sqrt(w_i))^2 - sum w_i`):
/// Adds `sum w_i` to both sides and proves `(sum w_i/X_i) * (sum X_i) >= (sum sqrt(w_i))^2` via
/// 3-term exact Cauchy-Schwarz `sum_{i<j} (sqrt(w_i)*X_j - sqrt(w_j)*X_i)^2 * X_k >= 0`!
pub fn prove_shifted_weighted_nesbitt(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if !problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if !problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let x_polys = [
        pv[1].add(&pv[2], limits).ok()?,
        pv[2].add(&pv[0], limits).ok()?,
        pv[0].add(&pv[1], limits).ok()?,
    ];

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut weights: [Option<BigRational>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            if dp == x_polys[i] && np.num_terms() == 1 && weights[i].is_none() {
                let (m, c) = np.terms().iter().next()?;
                if m.powers().len() == 1
                    && m.powers().get(&problem.variables[i]) == Some(&1)
                    && c.is_positive()
                {
                    weights[i] = Some(c.clone());
                    ok = true;
                    break;
                }
            }
        }
        if !ok {
            return None;
        }
    }
    let ws = [
        weights[0].clone()?,
        weights[1].clone()?,
        weights[2].clone()?,
    ];

    // Lift all unique `sqrt(...)` radicands in `rhs_side` (plus any `sqrt(w_i)` if not already present).
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut rad_map: Vec<(Expr, Poly, String, usize)> = Vec::new(); // (rad_expr, rad_poly, var, eq_step)
    let mut ensure_sqrt = |b: &mut CertBuilder, rad_e: &Expr| -> Option<(Poly, usize)> {
        let rp = Poly::from_expr(rad_e, limits).ok()?;
        for (_, ep, v, eq_s) in &rad_map {
            if ep == &rp {
                return Some((Poly::var(v), *eq_s));
            }
        }
        let rad_pos = b.prove_pos(&rp.to_expr())?;
        let rv = format!("__swn{}", rad_map.len());
        let li = b.radical_lifts.len();
        b.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_e.clone(),
            nonneg_step: rad_pos,
            degree: 2,
        });
        let r_pos = b.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = b.push_step(L0Rule::RadicalEq(li));
        let v_poly = Poly::var(&rv);
        b.pos_steps.insert(v_poly.clone(), r_pos);
        rad_map.push((rad_e.clone(), rp, rv, r_eq));
        Some((v_poly, r_eq))
    };

    for rad in rhs_side.sqrt_radicands() {
        ensure_sqrt(&mut builder, &rad)?;
    }
    let mut rw_polys = Vec::with_capacity(3);
    for w in &ws {
        let (rw, _) = ensure_sqrt(&mut builder, &Expr::Num(w.clone()))?;
        rw_polys.push(rw);
    }

    let mut rhs_lifted = rhs_side.clone();
    for lift in &builder.radical_lifts {
        rhs_lifted = rhs_lifted.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if rhs_lifted.has_radicals() {
        return None;
    }

    // Build Cauchy-Schwarz: `sum_{i<j} (rw_i * X_j - rw_j * X_i)^2 * X_k >= 0`!
    let x_pos = [
        builder.prove_pos(&x_polys[0].to_expr())?,
        builder.prove_pos(&x_polys[1].to_expr())?,
        builder.prove_pos(&x_polys[2].to_expr())?,
    ];
    let mut cs_acc: Option<usize> = None;
    let mut cs_poly = Poly::zero();
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let diff = rw_polys[i]
                .mul(&x_polys[j], limits)
                .ok()?
                .sub(&rw_polys[j].mul(&x_polys[i], limits).ok()?, limits)
                .ok()?;
            let sq = builder.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
            let t = builder.push_step(L0Rule::MulNonNeg(x_pos[k], sq));
            cs_poly = cs_poly
                .add(
                    &x_polys[k].mul(&diff.pow(2, limits).ok()?, limits).ok()?,
                    limits,
                )
                .ok()?;
            cs_acc = Some(match cs_acc {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_s = cs_acc?;

    // Target: `goal_target * (2*(a+b+c))` should match `cs_poly` modulo `r_k^2 - c_k = 0` (up to positive constant)!
    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    // `goal_target` cleared by `2 * X_0 * X_1 * X_2` is ALREADY `(X_0+X_1+X_2)*sum w_i*X_j*X_k - (sum rw_i)^2 * X_0*X_1*X_2 == cs_poly`
    // (up to `gdr/2` constant factor, modulo `r_m^2 - c_m = 0`)!
    let k_scale = if problem.goal.op == RelOp::Ge {
        gdr.as_constant()?.clone() / c_int(2)
    } else {
        gdl.as_constant()?.clone() / c_int(2)
    };
    if !k_scale.is_positive() {
        return None;
    }
    let k_pos = builder.push_step(L0Rule::ConstPos(k_scale.clone()));
    let scaled_cs = builder.push_step(L0Rule::MulNonNeg(k_pos, cs_s));
    let mut rem = goal_target.sub(&cs_poly.scale(&k_scale), limits).ok()?;
    let mut ideal_terms = Vec::new();
    for (_, rp, rv, eq_s) in &rad_map {
        let eq_p = Poly::var(rv).pow(2, limits).ok()?.sub(rp, limits).ok()?;
        let mut q_acc = Poly::zero();
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(rv).copied().unwrap_or(0);
                if e >= 2 {
                    let mut np = m.powers().clone();
                    if e == 2 {
                        np.remove(rv);
                    } else {
                        np.insert(rv.clone(), e - 2);
                    }
                    let mut term = Poly::constant(c.clone());
                    for (v, &pe) in &np {
                        term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                    }
                    step_q = step_q.add(&term, limits).ok()?;
                }
            }
            if step_q.is_zero() {
                break;
            }
            q_acc = q_acc.add(&step_q, limits).ok()?;
            rem = rem.sub(&step_q.mul(&eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_acc.is_zero() {
            ideal_terms.push((q_acc.to_expr(), *eq_s));
        }
    }
    if !rem.is_zero() {
        return None;
    }
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled_cs),
        ideal_terms,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-Var Cyclic Cubic-Denom Engine (`a+b+c+d = 4 |- sum a/(1 + b^2*c) >= 2`):
/// Zero-sqrt reverse AM-GM: `(1 + b^2*c)*(c + 1) - 4*b*c = (b*c - 1)^2 + c*(b - 1)^2 >= 0`
/// gives `a/(1 + b^2*c) >= a - a*b*(c + 1)/4`, and under `a+b+c+d = 4`:
/// `sum a*b*(c + 1) = (a+c)*(b+d) + a*c*(b+d) + b*d*(a+c) <= 4 + 4 = 8`!
pub fn prove_4var_cyclic_cubic_denom(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 4 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(2))
    {
        return None;
    }

    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let s1 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?;
    let s1_m_4 = s1.sub(&Poly::constant(c_int(4)), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s1_m_4 {
                Some((idx, 1i64))
            } else if n == s1_m_4.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let mut matched = [false; 4];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..4 {
            let j = (i + 1) % 4;
            let k = (i + 2) % 4;
            let exp_den = Poly::one()
                .add(
                    &pv[j].pow(2, limits).ok()?.mul(&pv[k], limits).ok()?,
                    limits,
                )
                .ok()?;
            if np == pv[i] && dp == exp_den && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Step 1: `D_i = 1 + v_j^2*v_k > 0`, and `4*(v_i - (v_i - v_i*v_j*(v_k+1)/4)*D_i) = v_i*v_j*((v_j*v_k - 1)^2 + v_k*(v_j - 1)^2) >= 0`!
    let mut d_polys = Vec::with_capacity(4);
    let mut d_pos = Vec::with_capacity(4);
    let mut local_steps = Vec::with_capacity(4);
    for i in 0..4 {
        let j = (i + 1) % 4;
        let k = (i + 2) % 4;
        let di = Poly::one()
            .add(
                &pv[j].pow(2, limits).ok()?.mul(&pv[k], limits).ok()?,
                limits,
            )
            .ok()?;
        let di_p = builder.prove_pos(&di.to_expr())?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            pv[j]
                .mul(&pv[k], limits)
                .ok()?
                .sub(&Poly::one(), limits)
                .ok()?
                .to_expr(),
        ));
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let vk_p = builder.prove_pos(&pv[k].to_expr())?;
        let vk_sq2 = builder.push_step(L0Rule::MulNonNeg(vk_p, sq2));
        let inner = builder.push_step(L0Rule::AddNonNeg(sq1, vk_sq2));
        let vivj_p = builder.prove_pos(&pv[i].mul(&pv[j], limits).ok()?.to_expr())?;
        let loc_i = builder.push_step(L0Rule::MulNonNeg(vivj_p, inner));
        d_polys.push(di);
        d_pos.push(di_p);
        local_steps.push(loc_i);
    }

    // Step 2: `4*(a+b+c+d - 2) - sum a*b*(c+1) = 4*(4 - 2) - ((a+c)(b+d) + ac(b+d) + bd(a+c)) >= 0`!
    // Exact identity mod `a+b+c+d = 4`:
    //   `4*(2 - sum a*b*(c+1)/4) = 8 - (a+c)(b+d) - ac(b+d) - bd(a+c)`
    //   `= 2*(4 - (a+c)(b+d)) + (1/4)*(b+d)*(a-c)^2 + (1/4)*(a+c)*(b-d)^2 - (1/4)*(a+c)*(b+d)*(a+b+c+d - 4)`
    //   and `4 - (a+c)(b+d) = (1/4)*((a+c) - (b+d))^2 - (1/4)*(a+b+c+d + 4)*(a+b+c+d - 4)`!
    let ac_sum = pv[0].add(&pv[2], limits).ok()?;
    let bd_sum = pv[1].add(&pv[3], limits).ok()?;
    let ac_pos = builder.prove_pos(&ac_sum.to_expr())?;
    let bd_pos = builder.prove_pos(&bd_sum.to_expr())?;
    let sq_diff_pair = builder.push_step(L0Rule::SquareNonNeg(
        ac_sum.sub(&bd_sum, limits).ok()?.to_expr(),
    ));
    let sq_ac = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq_bd = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[3], limits).ok()?.to_expr(),
    ));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let qtr = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(4),
    )));
    let p1 = builder.push_step(L0Rule::MulNonNeg(half, sq_diff_pair));
    let p2a = builder.push_step(L0Rule::MulNonNeg(bd_pos, sq_ac));
    let p2 = builder.push_step(L0Rule::MulNonNeg(qtr, p2a));
    let p3a = builder.push_step(L0Rule::MulNonNeg(ac_pos, sq_bd));
    let p3 = builder.push_step(L0Rule::MulNonNeg(qtr, p3a));
    let p12 = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let p123 = builder.push_step(L0Rule::AddNonNeg(p12, p3));

    // Exact polynomial `poly_top = 4*(a+b+c+d - 2) - sum a*b*(c+1)`:
    let mut sum_abc1 = Poly::zero();
    for i in 0..4 {
        let j = (i + 1) % 4;
        let k = (i + 2) % 4;
        sum_abc1 = sum_abc1
            .add(
                &pv[i]
                    .mul(&pv[j], limits)
                    .ok()?
                    .mul(&pv[k].add(&Poly::one(), limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
    }
    let poly_top = s1
        .sub(&Poly::constant(c_int(2)), limits)
        .ok()?
        .scale(&c_int(4))
        .sub(&sum_abc1, limits)
        .ok()?;
    // `poly_top - ( (1/2)*((a+c)-(b+d))^2 + (1/4)*(b+d)*(a-c)^2 + (1/4)*(a+c)*(b-d)^2 )`
    // is divisible by `a+b+c+d - 4`! Compute exact quotient `q_s1`:
    // `q_s1 = 4 - (1/2)*(s1 + 4) - (1/4)*(a+c)*(b+d) = 2 - (1/2)*s1 - (1/4)*(a+c)*(b+d)`!
    let q_s1 = Poly::constant(c_int(2))
        .sub(
            &s1.scale(&BigRational::new(
                num_bigint::BigInt::from(1),
                num_bigint::BigInt::from(2),
            )),
            limits,
        )
        .ok()?
        .sub(
            &ac_sum.mul(&bd_sum, limits).ok()?.scale(&BigRational::new(
                num_bigint::BigInt::from(1),
                num_bigint::BigInt::from(4),
            )),
            limits,
        )
        .ok()?
        .scale(&c_int(eq_sign));
    let top_s = builder.push_step(L0Rule::PolyIdentity {
        target: poly_top.to_expr(),
        base: Some(p123),
        ideal_terms: vec![(q_s1.to_expr(), eq_step)],
    });

    // Combine `prod_d * top_s + sum_i local_steps[i] * prod_{j!=i} D_j = 4 * goal_target`!
    let mut prod_d_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    for &dp in &d_pos {
        prod_d_pos = builder.push_step(L0Rule::MulPos(prod_d_pos, dp));
    }
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, top_s));
    for (i, &ls) in local_steps.iter().enumerate() {
        let mut t = ls;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }
    let scaled_total = builder.push_step(L0Rule::MulNonNeg(qtr, total));
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 5-Var Cyclic Unit-Product Cauchy (`abcde = 1 |- sum (a + abc)/(1 + ab + abcd) >= 10/3`):
/// Define `u = [1, a, ab, abc, abcd]`, `S = sum u_i`, `B_i = u_i + u_{i+2} + u_{i+4}`.
/// Under `abcde = 1`, each term `i` equals `(S - B_i) / B_i`, and `sum B_i = 3*S`, so
/// `3*(sum term_i - 10/3) = (sum 1/B_i)*(sum B_i) - 25 = sum_{i<j} (B_i - B_j)^2 / (B_i*B_j) >= 0`!
pub fn prove_5var_cyclic_unit_prod_cauchy(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 5 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let ten_third = BigRational::new(num_bigint::BigInt::from(10), num_bigint::BigInt::from(3));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(ten_third)
    {
        return None;
    }

    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let mut prod5 = Poly::one();
    for p in &pv {
        prod5 = prod5.mul(p, limits).ok()?;
    }
    let eq_target = prod5.sub(&Poly::one(), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == eq_target {
                Some((idx, 1i64))
            } else if n == eq_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    // Check 5 cyclic terms `(v_i + v_i*v_{i+1}*v_{i+2}) / (1 + v_i*v_{i+1} + v_i*v_{i+1}*v_{i+2}*v_{i+3})`.
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 5 {
        return None;
    }
    let mut d_polys = vec![Poly::zero(); 5];
    let mut matched = [false; 5];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..5 {
            let p1 = &pv[i];
            let p2 = p1.mul(&pv[(i + 1) % 5], limits).ok()?;
            let p3 = p2.mul(&pv[(i + 2) % 5], limits).ok()?;
            let p4 = p3.mul(&pv[(i + 3) % 5], limits).ok()?;
            let exp_n = p1.add(&p3, limits).ok()?;
            let exp_d = Poly::one().add(&p2, limits).ok()?.add(&p4, limits).ok()?;
            if np == exp_n && dp == exp_d && !matched[i] {
                matched[i] = true;
                d_polys[i] = dp;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Define prefix monomials `u = [1, a, ab, abc, abcd]` and `B_i = u_i + u_{i+2} + u_{i+4}`!
    let mut u = Vec::with_capacity(5);
    let mut cur = Poly::one();
    for p in pv.iter().take(5) {
        u.push(cur.clone());
        cur = cur.mul(p, limits).ok()?;
    }
    let mut b_polys = Vec::with_capacity(5);
    let mut b_pos = Vec::with_capacity(5);
    for i in 0..5 {
        let bi = u[i]
            .add(&u[(i + 2) % 5], limits)
            .ok()?
            .add(&u[(i + 4) % 5], limits)
            .ok()?;
        b_pos.push(builder.prove_pos(&bi.to_expr())?);
        b_polys.push(bi);
    }

    // 5-term Cauchy-Schwarz: `sum_{i<j} (B_i - B_j)^2 * prod_{k!=i,j} B_k >= 0`!
    // Notice `u_i * D_i - B_i` is divisible by `(abcde - 1)`!
    let mut cs_acc: Option<usize> = None;
    let mut cs_poly = Poly::zero();
    for i in 0..5 {
        for j in (i + 1)..5 {
            let diff_ij = b_polys[i].sub(&b_polys[j], limits).ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let mut w_s = builder.push_step(L0Rule::ConstPos(c_int(1)));
            let mut w_p = Poly::one();
            for k in 0..5 {
                if k != i && k != j {
                    w_s = builder.push_step(L0Rule::MulPos(w_s, b_pos[k]));
                    w_p = w_p.mul(&b_polys[k], limits).ok()?;
                }
            }
            let term_s = builder.push_step(L0Rule::MulNonNeg(w_s, sq_ij));
            cs_poly = cs_poly
                .add(
                    &w_p.mul(&diff_ij.pow(2, limits).ok()?, limits).ok()?,
                    limits,
                )
                .ok()?;
            cs_acc = Some(match cs_acc {
                None => term_s,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_s)),
            });
        }
    }
    let cs_s = cs_acc?;

    // Target: `prod(u_i) * (3 * goal_target_unscaled)` = `cs_poly` mod `(abcde - 1)`!
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let rhs_den_c = if problem.goal.op == RelOp::Ge {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(3);
    let scaled_cs = if scale_rat == c_int(1) {
        cs_s
    } else {
        let sc = builder.push_step(L0Rule::ConstPos(scale_rat.clone()));
        builder.push_step(L0Rule::MulNonNeg(sc, cs_s))
    };

    // Multiply `goal_target` by `prod_u = u_0*u_1*u_2*u_3*u_4 = a^4*b^3*c^2*d`:
    let mut prod_u = Poly::one();
    for ui in &u {
        prod_u = prod_u.mul(ui, limits).ok()?;
    }
    let prod_u_pos = builder.prove_pos(&prod_u.to_expr())?;
    let lhs_lifted = prod_u.mul(&goal_target, limits).ok()?;
    let mut rem = lhs_lifted.sub(&cs_poly.scale(&scale_rat), limits).ok()?;

    // Exact monomial division of `rem` by `abcde - 1`!
    let mut q_acc = Poly::zero();
    for _ in 0..32 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let min_e = problem
                .variables
                .iter()
                .map(|v| m.powers().get(v).copied().unwrap_or(0))
                .min()
                .unwrap_or(0);
            if min_e >= 1 {
                let mut np = m.powers().clone();
                for v in &problem.variables {
                    let e = np[v];
                    if e == 1 {
                        np.remove(v);
                    } else {
                        np.insert(v.clone(), e - 1);
                    }
                }
                let mut term = Poly::constant(c.clone());
                for (v, &pe) in &np {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        q_acc = q_acc.add(&step_q, limits).ok()?;
        rem = rem
            .sub(&step_q.mul(&eq_target, limits).ok()?, limits)
            .ok()?;
    }
    if !rem.is_zero() {
        return None;
    }
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lhs_lifted.to_expr(),
        base: Some(scaled_cs),
        ideal_terms: vec![(q_acc.scale(&c_int(eq_sign)).to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_u_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `abc >= 1 |- sum 1/(a^4 + b^3 + c^2) <= 1` Engine:
/// 1. Exact 3-term Cauchy-Schwarz: `(a^4 + b^3 + c^2)*(1 + b + c^2) - (a^2 + b^2 + c^2)^2 = b*(a^2 - b)^2 + c^2*(a^2 - 1)^2 + b*c^2*(b - 1)^2 >= 0`.
/// 2. Sum over cyclic: `sum 1/(a^4 + b^3 + c^2) <= (3 + s_1 + S_2) / S_2^2`.
/// 3. Under `abc >= 1`: `S_2 >= 3` (3-term AM-GM + cubic `NonNegSquareDiff`) and `S_2 >= s_1`,
///    so `S_2^2 - S_2 - s_1 - 3 = (S_2 - 3)*(S_2 + 1) + (S_2 - s_1) >= 0`!
pub fn prove_abc_ge_1_recip_pow432(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(1))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let abc_m_1 = abc.sub(&Poly::one(), limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            (d == abc_m_1).then_some(idx)
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        if Poly::from_expr(num, limits).ok()? != Poly::one() {
            return None;
        }
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_d = pv[i]
                .pow(4, limits)
                .ok()?
                .add(&pv[j].pow(3, limits).ok()?, limits)
                .ok()?
                .add(&pv[k].pow(2, limits).ok()?, limits)
                .ok()?;
            if dp == exp_d && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let a2 = pv[0].pow(2, limits).ok()?;
    let b2 = pv[1].pow(2, limits).ok()?;
    let c2 = pv[2].pow(2, limits).ok()?;
    let s2 = a2.add(&b2, limits).ok()?.add(&c2, limits).ok()?;
    let s2_pos = builder.prove_pos(&s2.to_expr())?;
    let s2_sq = s2.pow(2, limits).ok()?;
    let s2_sq_pos = builder.push_step(L0Rule::MulPos(s2_pos, s2_pos));

    // Step 1: Prove `S_2 - 3 >= 0` via `S_2^3 - 27 = (1/2)*S_2*sum(a^2-b^2)^2 + 3*sum a^2*(b^2-c^2)^2 + 27*(abc-1)*(abc+1) >= 0`!
    let sq_a2b2 = builder.push_step(L0Rule::SquareNonNeg(a2.sub(&b2, limits).ok()?.to_expr()));
    let sq_b2c2 = builder.push_step(L0Rule::SquareNonNeg(b2.sub(&c2, limits).ok()?.to_expr()));
    let sq_c2a2 = builder.push_step(L0Rule::SquareNonNeg(c2.sub(&a2, limits).ok()?.to_expr()));
    let sq2_12 = builder.push_step(L0Rule::AddNonNeg(sq_a2b2, sq_b2c2));
    let sq2_all = builder.push_step(L0Rule::AddNonNeg(sq2_12, sq_c2a2));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let half_s2 = builder.push_step(L0Rule::MulPos(half, s2_pos));
    let p_am1 = builder.push_step(L0Rule::MulNonNeg(half_s2, sq2_all));
    let a2_p = builder.prove_pos(&a2.to_expr())?;
    let b2_p = builder.prove_pos(&b2.to_expr())?;
    let c2_p = builder.prove_pos(&c2.to_expr())?;
    let wa1 = builder.push_step(L0Rule::MulNonNeg(a2_p, sq_b2c2));
    let wa2 = builder.push_step(L0Rule::MulNonNeg(b2_p, sq_c2a2));
    let wa3 = builder.push_step(L0Rule::MulNonNeg(c2_p, sq_a2b2));
    let wa12 = builder.push_step(L0Rule::AddNonNeg(wa1, wa2));
    let w_am2 = builder.push_step(L0Rule::AddNonNeg(wa12, wa3));
    let c3 = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let p_am2 = builder.push_step(L0Rule::MulNonNeg(c3, w_am2));
    let c27 = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let abc_p_1_pos = builder.prove_pos(&abc.add(&Poly::one(), limits).ok()?.to_expr())?;
    let c27_abc = builder.push_step(L0Rule::MulPos(c27, abc_p_1_pos));
    let p_abc = builder.push_step(L0Rule::MulNonNeg(c27_abc, abc_ge_1));
    let p_am12 = builder.push_step(L0Rule::AddNonNeg(p_am1, p_am2));
    let cube_sum = builder.push_step(L0Rule::AddNonNeg(p_am12, p_abc));
    let s2_cube_diff = builder.push_step(L0Rule::PolyIdentity {
        target: s2
            .pow(3, limits)
            .ok()?
            .sub(&Poly::constant(c_int(27)), limits)
            .ok()?
            .to_expr(),
        base: Some(cube_sum),
        ideal_terms: vec![],
    });
    let s2_ge_3 = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s2_pos,
        rhs_nonneg: c3,
        sq_diff: s2_cube_diff,
    });

    // Step 2: Prove `S_2 - s_1 >= 0` via `S_2^2 - s_1^2 = S_2*(S_2 - 3) + ((a-b)^2+(b-c)^2+(c-a)^2) >= 0`!
    let sq01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq1_12 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq1_all = builder.push_step(L0Rule::AddNonNeg(sq1_12, sq20));
    let s2_m3_mul = builder.push_step(L0Rule::MulNonNeg(s2_pos, s2_ge_3));
    let s2_sq_s1 = builder.push_step(L0Rule::AddNonNeg(s2_m3_mul, sq1_all));
    let s2_sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: s2_sq.sub(&s1.pow(2, limits).ok()?, limits).ok()?.to_expr(),
        base: Some(s2_sq_s1),
        ideal_terms: vec![],
    });
    let s1_pos = builder.prove_pos(&s1.to_expr())?;
    let s2_ge_s1 = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s2_pos,
        rhs_nonneg: s1_pos,
        sq_diff: s2_sq_diff,
    });

    // Step 3: `S_2^2 - S_2 - s_1 - 3 = (S_2 - 3)*(S_2 + 1) + (S_2 - s_1) >= 0`!
    let s2_p_1_pos = builder.prove_pos(&s2.add(&Poly::one(), limits).ok()?.to_expr())?;
    let s2_m3_p1 = builder.push_step(L0Rule::MulNonNeg(s2_ge_3, s2_p_1_pos));
    let top_raw = builder.push_step(L0Rule::AddNonNeg(s2_m3_p1, s2_ge_s1));
    let top_p = s2_sq
        .sub(&s2, limits)
        .ok()?
        .sub(&s1, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?;
    let top_s = builder.push_step(L0Rule::PolyIdentity {
        target: top_p.to_expr(),
        base: Some(top_raw),
        ideal_terms: vec![],
    });

    // Step 4: For each `i`, `D_i*(1 + v_j + v_k^2) - S_2^2 = v_j*(v_i^2 - v_j)^2 + v_k^2*(v_i^2 - 1)^2 + v_j*v_k^2*(v_j - 1)^2 >= 0`!
    let mut d_pos = Vec::with_capacity(3);
    let mut loc_s = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let di = pv[i]
            .pow(4, limits)
            .ok()?
            .add(&pv[j].pow(3, limits).ok()?, limits)
            .ok()?
            .add(&pv[k].pow(2, limits).ok()?, limits)
            .ok()?;
        d_pos.push(builder.prove_pos(&di.to_expr())?);
        let vj_p = builder.prove_pos(&pv[j].to_expr())?;
        let vk2_p = builder.prove_pos(&pv[k].pow(2, limits).ok()?.to_expr())?;
        let sq_sa = builder.push_step(L0Rule::SquareNonNeg(
            pv[i]
                .pow(2, limits)
                .ok()?
                .sub(&pv[j], limits)
                .ok()?
                .to_expr(),
        ));
        let s_a = builder.push_step(L0Rule::MulNonNeg(vj_p, sq_sa));
        let sq_sb = builder.push_step(L0Rule::SquareNonNeg(
            pv[i]
                .pow(2, limits)
                .ok()?
                .sub(&Poly::one(), limits)
                .ok()?
                .to_expr(),
        ));
        let s_b = builder.push_step(L0Rule::MulNonNeg(vk2_p, sq_sb));
        let vj_vk2 = builder.push_step(L0Rule::MulPos(vj_p, vk2_p));
        let sq_sc = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let s_c = builder.push_step(L0Rule::MulNonNeg(vj_vk2, sq_sc));
        let s_ab = builder.push_step(L0Rule::AddNonNeg(s_a, s_b));
        loc_s.push(builder.push_step(L0Rule::AddNonNeg(s_ab, s_c)));
    }

    // Combine: `prod(D) * top_s + sum_i loc_s[i] * prod_{j!=i} D_j = S_2^2 * (prod(D) - sum D_j*D_k)`!
    let prod_d_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(d_pos[0], d_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, d_pos[2]))
    };
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, top_s));
    for (i, &li) in loc_s.iter().enumerate() {
        let mut t = li;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: s2_sq.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: s2_sq_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `ab+bc+ca = 3 |- sum 1/(1 + a^2*(b+c)) <= 1/(a*b*c)` Engine:
/// 1. `1 - abc >= 0` from `(ab+bc+ca)^3 - 27*(abc)^2 >= 0` -> `1 - (abc)^2 >= 0` -> `1 - abc >= 0`.
/// 2. `1 + a^2*(b+c) - 3*a = (1 - abc) + a*(ab+bc+ca - 3) >= 0` -> `1/(1 + a^2*(b+c)) <= 1/(3*a)`.
/// 3. `sum 1/(3*a) = (ab+bc+ca)/(3*abc) = 1/(abc)`!
pub fn prove_e2_3_recip_quad_sum(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let abc = ab.mul(&pv[2], limits).ok()?;
    let e2_m_3 = e2.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == e2_m_3 {
                Some((idx, 1i64))
            } else if n == e2_m_3.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (rn, rd) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rn != Poly::one() || rd != abc {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        if Poly::from_expr(num, limits).ok()? != Poly::one() {
            return None;
        }
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_d = Poly::one()
                .add(
                    &pv[i]
                        .pow(2, limits)
                        .ok()?
                        .mul(&pv[j].add(&pv[k], limits).ok()?, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            if dp == exp_d && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Step 1: `1 - abc >= 0` from `e2^3 - 27*(abc)^2 >= 0`!
    let sq1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq_12, sq3));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let half_e2 = builder.push_step(L0Rule::MulPos(half, e2_pos));
    let p1 = builder.push_step(L0Rule::MulNonNeg(half_e2, sq_all));
    let ab_p = builder.prove_pos(&ab.to_expr())?;
    let bc_p = builder.prove_pos(&bc.to_expr())?;
    let ca_p = builder.prove_pos(&ca.to_expr())?;
    let c3_s = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let q1 = builder.push_step(L0Rule::MulNonNeg(ab_p, sq2));
    let q2 = builder.push_step(L0Rule::MulNonNeg(bc_p, sq3));
    let q3 = builder.push_step(L0Rule::MulNonNeg(ca_p, sq1));
    let q12 = builder.push_step(L0Rule::AddNonNeg(q1, q2));
    let q123 = builder.push_step(L0Rule::AddNonNeg(q12, q3));
    let p2 = builder.push_step(L0Rule::MulNonNeg(c3_s, q123));
    let am_e2 = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let q_e2 = e2
        .pow(2, limits)
        .ok()?
        .add(&e2.scale(&c_int(3)), limits)
        .ok()?
        .add(&Poly::constant(c_int(9)), limits)
        .ok()?
        .scale(&c_int(-eq_sign));
    let one_m_abc2 = Poly::one().sub(&abc.pow(2, limits).ok()?, limits).ok()?;
    let prod27 = builder.push_step(L0Rule::PolyIdentity {
        target: one_m_abc2.scale(&c_int(27)).to_expr(),
        base: Some(am_e2),
        ideal_terms: vec![(q_e2.to_expr(), eq_step)],
    });
    let c27_pos = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let sq_diff = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod27,
        pos_factor_step: c27_pos,
        quotient: one_m_abc2.to_expr(),
    });
    let one_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    let abc_pos = builder.prove_pos(&abc.to_expr())?;
    let one_ge_abc = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: one_pos,
        rhs_nonneg: abc_pos,
        sq_diff,
    });

    // Step 2: `D_i - 3*v_i = (1 - abc) + v_i*(e2 - 3) >= 0`!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos = Vec::with_capacity(3);
    let mut loc_s = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let di = Poly::one()
            .add(
                &pv[i]
                    .pow(2, limits)
                    .ok()?
                    .mul(&pv[j].add(&pv[k], limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        d_pos.push(builder.prove_pos(&di.to_expr())?);
        let gap_i = builder.push_step(L0Rule::PolyIdentity {
            target: di.sub(&pv[i].scale(&c_int(3)), limits).ok()?.to_expr(),
            base: Some(one_ge_abc),
            ideal_terms: vec![(pv[i].scale(&c_int(eq_sign)).to_expr(), eq_step)],
        });
        // Multiply by `v_j*v_k`:
        let vjk_pos = builder.prove_pos(&pv[j].mul(&pv[k], limits).ok()?.to_expr())?;
        loc_s.push(builder.push_step(L0Rule::MulNonNeg(vjk_pos, gap_i)));
        d_polys.push(di);
    }

    // Combine: `sum_i loc_s[i] * prod_{j!=i} D_j - prod(D) * (e2 - 3) = 3 * goal_target`!
    let mut total: Option<usize> = None;
    for (i, &li) in loc_s.iter().enumerate() {
        let mut t = li;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = Some(match total {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let total_s = total?;
    let prod_d = d_polys[0]
        .mul(&d_polys[1], limits)
        .ok()?
        .mul(&d_polys[2], limits)
        .ok()?;
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.scale(&c_int(3)).to_expr(),
        base: Some(total_s),
        ideal_terms: vec![(prod_d.scale(&c_int(-eq_sign)).to_expr(), eq_step)],
    });
    let c3_pos = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: c3_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ---------------------------------------------------------------------------
// StepEnv Composable Subgoal & Pure-L0 Replay Exports
// ---------------------------------------------------------------------------

type TituStepPlan = (
    Problem,
    Problem,
    Vec<(Poly, Poly)>,
    Vec<(Poly, Poly, Poly)>,
    Expr,
    bool,
    bool,
);

pub(crate) fn step_build_titu(
    problem: &Problem,
    weights: Option<&[String]>,
    complement: bool,
    limits: PolyLimits,
) -> Option<TituStepPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let work_prob = if complement {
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
            comp_terms.push(Expr::mk_div(comp_p.to_expr(), d_p.to_expr()));
        }
        if non_unit_dens < 2 {
            return None;
        }
        let comp_lhs = comp_terms.into_iter().reduce(Expr::mk_add)?;
        let comp_rhs = Expr::mk_sub(Expr::int(k as i64), other_side.clone());
        Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: comp_lhs,
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: comp_rhs,
            },
        }
    } else {
        problem.clone()
    };

    let is_strict = matches!(work_prob.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side, sum_on_lhs) = match work_prob.goal.op {
        RelOp::Ge | RelOp::Gt => (&work_prob.goal.lhs, &work_prob.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&work_prob.goal.rhs, &work_prob.goal.lhs, false),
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

    // Check denominator distinctness requirement (`sum_den == prod_d`) upfront so `compose` never fails on duplicate denoms.
    let (_, dl) = Poly::rational_from_expr(&work_prob.goal.lhs, limits).ok()?;
    let (_, dr) = Poly::rational_from_expr(&work_prob.goal.rhs, limits).ok()?;
    let mut prod_d = Poly::one();
    for (_, d_i) in &fracs {
        prod_d = prod_d.mul(d_i, limits).ok()?;
    }
    let sum_den = if sum_on_lhs { &dl } else { &dr };
    if *sum_den != prod_d {
        return None;
    }

    let cand: Vec<(Poly, Poly, Poly)> = if let Some(ws) = weights {
        if ws.len() != k {
            return None;
        }
        let mut custom = Vec::with_capacity(k);
        for (i, (n_p, d_p)) in fracs.iter().enumerate() {
            let w_expr = expr::parse(&ws[i]).ok()?;
            let w_p = Poly::from_expr(&w_expr, limits).ok()?;
            if w_p.is_zero() {
                return None;
            }
            if let Ok(nw) = n_p.mul(&w_p, limits)
                && let Some(root_nw) = exact_poly_sqrt(&nw, limits)
            {
                let q_p = w_p.mul(d_p, limits).ok()?;
                custom.push((root_nw, q_p, w_p));
            } else if let Some(root_n) = exact_poly_sqrt(n_p, limits) {
                let p_i = root_n.mul(&w_p, limits).ok()?;
                let w2 = w_p.pow(2, limits).ok()?;
                let q_p = w2.mul(d_p, limits).ok()?;
                custom.push((p_i, q_p, w2));
            } else {
                let p_i = n_p.mul(&w_p, limits).ok()?;
                let w2 = w_p.pow(2, limits).ok()?;
                let extra = n_p.mul(&w2, limits).ok()?;
                let q_p = extra.mul(d_p, limits).ok()?;
                custom.push((p_i, q_p, extra));
            }
        }
        custom
    } else {
        // Build ordered default Titu candidates and pick the first passing `quick_numeric_check` (or first valid).
        let mut cands: Vec<Vec<(Poly, Poly, Poly)>> = Vec::new();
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
            cands.push(sq_cand);
        } else {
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
                cands.push(min_sq_cand);
            }
        }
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
                cands.push(engel_cand);
            }
        }
        if all_sq && k == work_prob.variables.len() && k <= 4 {
            let mut w_cand = Vec::with_capacity(k);
            let mut ok = true;
            for (i, (n_p, d_p)) in fracs.iter().enumerate() {
                if let Some(root_p) = exact_poly_sqrt(n_p, limits)
                    && let Ok(w_p) = Poly::var(&work_prob.variables[i]).mul(&root_p, limits)
                    && let Ok(w_sq) = Poly::var(&work_prob.variables[i]).pow(2, limits)
                    && let Ok(q_p) = d_p.mul(&w_sq, limits)
                {
                    w_cand.push((w_p, q_p, w_sq));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                cands.push(w_cand);
            }
        }
        if cands.is_empty() {
            return None;
        }
        let mut selected = None;
        for c in &cands {
            if let Some(rp) =
                build_titu_reduced_prob(&work_prob, c, other_side, sum_on_lhs, is_strict, limits)
                && quick_numeric_check(&rp)
            {
                selected = Some(c.clone());
                break;
            }
        }
        match selected {
            Some(c) => c,
            None => cands.into_iter().next()?,
        }
    };

    let reduced_prob =
        build_titu_reduced_prob(&work_prob, &cand, other_side, sum_on_lhs, is_strict, limits)?;
    Some((
        reduced_prob,
        work_prob.clone(),
        fracs,
        cand,
        other_side.clone(),
        sum_on_lhs,
        is_strict,
    ))
}

fn build_titu_reduced_prob(
    work_prob: &Problem,
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<Problem> {
    let mut sum_p = Poly::zero();
    let mut sum_q = Poly::zero();
    for (p_i, q_i, _) in cand {
        sum_p = sum_p.add(p_i, limits).ok()?;
        sum_q = sum_q.add(q_i, limits).ok()?;
    }
    if sum_p.is_zero() || sum_q.is_zero() {
        return None;
    }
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
    Some(Problem {
        variables: work_prob.variables.clone(),
        assumptions: work_prob.assumptions.clone(),
        goal: reduced_goal,
    })
}

pub(crate) fn step_compose_titu(
    problem: &Problem,
    weights: Option<&[String]>,
    complement: bool,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (_, work_prob, fracs, cand, other_side, sum_on_lhs, is_strict) =
        step_build_titu(problem, weights, complement, limits)?;
    let cert = lift_cauchy_case_split(&work_prob, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_titu_leaf(
            leaf_prob,
            &fracs,
            &cand,
            &other_side,
            sum_on_lhs,
            is_strict,
            leaf_cert,
            limits,
        )
    })?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

type RadCauchyStepPlan = (
    Problem,
    Vec<(Poly, Expr, Poly, Poly)>,
    Vec<Poly>,
    Poly,
    Expr,
    Expr,
    Expr,
    Option<(Poly, Expr, Poly, Poly)>,
    bool,
    bool,
);

pub(crate) fn step_build_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RadCauchyStepPlan> {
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

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }
    let mut rad_terms = Vec::with_capacity(k);
    for t in &raw_terms {
        rad_terms.push(extract_poly_sqrt_term(t, limits)?);
    }

    let (r_sq_expr, rhs_rad): (Expr, Option<(Poly, Expr, Poly, Poly)>) =
        if !other_side.has_radicals() {
            (Expr::mk_pow(other_side.clone(), Expr::int(2)), None)
        } else if let Some((pr, rad_r, nr, dr)) = extract_poly_sqrt_term(other_side, limits) {
            let pr2 = pr.pow(2, limits).ok()?;
            let sq_e = if dr == Poly::one() {
                Expr::mk_mul(pr2.to_expr(), nr.to_expr())
            } else {
                Expr::mk_div(Expr::mk_mul(pr2.to_expr(), nr.to_expr()), dr.to_expr())
            };
            (sq_e, Some((pr, rad_r, nr, dr)))
        } else if let Expr::Div(num, den) = other_side
            && !num.has_radicals()
            && let Expr::Call(fn_name, args) = den.as_ref()
            && fn_name == "sqrt"
            && args.len() == 1
            && !args[0].has_radicals()
            && let (Ok(np), Ok(dp)) = (
                Poly::from_expr(num, limits),
                Poly::from_expr(&args[0], limits),
            )
            && let Some(dc) = dp.as_constant()
            && dc.is_positive()
        {
            let pr = np.scale(&dc.recip());
            let sq_e = Expr::mk_div(
                Expr::mk_pow(num.as_ref().clone(), Expr::int(2)),
                args[0].clone(),
            );
            (sq_e, Some((pr, args[0].clone(), dp, Poly::one())))
        } else {
            return None;
        };

    let weight_cands: Vec<Vec<Poly>> = if let Some(ws) = weights {
        if ws.len() != k {
            return None;
        }
        let mut custom = Vec::with_capacity(k);
        for w_str in ws {
            let e = expr::parse(w_str).ok()?;
            let p = Poly::from_expr(&e, limits).ok()?;
            if p.is_zero() {
                return None;
            }
            custom.push(p);
        }
        vec![custom]
    } else {
        let mut cands: Vec<Vec<Poly>> = Vec::new();
        let all_const_p = rad_terms.iter().all(|(p, _, _, _)| p.degree() == 0);
        if all_const_p {
            if let Some(ws) = rad_terms
                .iter()
                .map(|(p, _, _, _)| p.pow(2, limits).ok())
                .collect::<Option<Vec<_>>>()
            {
                cands.push(ws);
            }
        } else {
            cands.push(rad_terms.iter().map(|(p, _, _, _)| p.clone()).collect());
            if let Some(ws) = rad_terms
                .iter()
                .map(|(p, _, _, _)| p.pow(2, limits).ok())
                .collect::<Option<Vec<_>>>()
            {
                cands.push(ws);
            }
            cands.push(vec![Poly::one(); k]);
        }
        if k == 3 && problem.variables.len() == 3 {
            let v0 = Poly::var(&problem.variables[0]);
            let v1 = Poly::var(&problem.variables[1]);
            let v2 = Poly::var(&problem.variables[2]);
            cands.push(vec![v0.clone(), v1.clone(), v2.clone()]);
            if let (Ok(s01), Ok(s12), Ok(s20)) = (
                v0.add(&v1, limits),
                v1.add(&v2, limits),
                v2.add(&v0, limits),
            ) {
                cands.push(vec![s20.clone(), s01.clone(), s12.clone()]);
                cands.push(vec![s12.clone(), s20.clone(), s01.clone()]);
                cands.push(vec![s01, s12, s20]);
            }
        }
        cands
    };

    if weight_cands.is_empty() {
        return None;
    }

    let build_one = |ws: &[Poly]| -> Option<(Problem, Poly, Expr)> {
        let mut w_sum = Poly::zero();
        for w in ws {
            w_sum = w_sum.add(w, limits).ok()?;
        }
        if w_sum.is_zero() {
            return None;
        }
        let sum_terms_expr = if k == 3
            && ws[0] == rad_terms[2].3
            && ws[1] == rad_terms[0].3
            && ws[2] == rad_terms[1].3
            && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
        {
            let mut combined_num = Poly::zero();
            for i in 0..3 {
                let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
                let term_num = p_i_sq
                    .mul(&rad_terms[i].2, limits)
                    .ok()?
                    .mul(&rad_terms[(i + 1) % 3].3, limits)
                    .ok()?;
                combined_num = combined_num.add(&term_num, limits).ok()?;
            }
            let b_all = rad_terms[0]
                .3
                .mul(&rad_terms[1].3, limits)
                .ok()?
                .mul(&rad_terms[2].3, limits)
                .ok()?;
            Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
        } else if k == 3
            && ws[0] == rad_terms[1].3
            && ws[1] == rad_terms[2].3
            && ws[2] == rad_terms[0].3
            && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
        {
            let mut combined_num = Poly::zero();
            for i in 0..3 {
                let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
                let term_num = p_i_sq
                    .mul(&rad_terms[i].2, limits)
                    .ok()?
                    .mul(&rad_terms[(i + 2) % 3].3, limits)
                    .ok()?;
                combined_num = combined_num.add(&term_num, limits).ok()?;
            }
            let b_all = rad_terms[0]
                .3
                .mul(&rad_terms[1].3, limits)
                .ok()?
                .mul(&rad_terms[2].3, limits)
                .ok()?;
            Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
        } else {
            let mut term_exprs = Vec::with_capacity(k);
            for (i, (p_i, raw_rad, a_i, b_i)) in rad_terms.iter().enumerate() {
                let p_i_sq = p_i.pow(2, limits).ok()?;
                let (num_p, den_p) = if ws[i] == p_i_sq {
                    (a_i.clone(), b_i.clone())
                } else if ws[i] == *p_i {
                    (p_i.mul(a_i, limits).ok()?, b_i.clone())
                } else if let Some(a_quot) = exact_mul_quotient(raw_rad, &ws[i], limits)
                    && b_i == &Poly::one()
                {
                    (p_i_sq.mul(&a_quot, limits).ok()?, Poly::one())
                } else {
                    (p_i_sq.mul(a_i, limits).ok()?, ws[i].mul(b_i, limits).ok()?)
                };
                let term_e = if den_p == Poly::one() {
                    num_p.to_expr()
                } else {
                    Expr::mk_div(num_p.to_expr(), den_p.to_expr())
                };
                term_exprs.push(term_e);
            }
            term_exprs.into_iter().reduce(Expr::mk_add)?
        };
        let lhs_reduced = if w_sum == Poly::one() {
            sum_terms_expr
        } else {
            Expr::mk_mul(w_sum.to_expr(), sum_terms_expr)
        };
        let reduced_goal = if rad_on_lhs {
            Relation {
                lhs: lhs_reduced.clone(),
                op: if is_strict { RelOp::Lt } else { RelOp::Le },
                rhs: r_sq_expr.clone(),
            }
        } else {
            Relation {
                lhs: r_sq_expr.clone(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: lhs_reduced.clone(),
            }
        };
        Some((
            Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: reduced_goal,
            },
            w_sum,
            lhs_reduced,
        ))
    };

    let mut chosen = None;
    for ws in &weight_cands {
        if let Some((rp, w_sum, lhs_red)) = build_one(ws)
            && (weights.is_some() || quick_numeric_check(&rp))
        {
            chosen = Some((ws.clone(), rp, w_sum, lhs_red));
            break;
        }
    }
    let (chosen_ws, reduced_prob, w_sum, lhs_reduced) = match chosen {
        Some(t) => t,
        None => {
            let ws = weight_cands.into_iter().next()?;
            let (rp, w_sum, lhs_red) = build_one(&ws)?;
            (ws, rp, w_sum, lhs_red)
        }
    };

    Some((
        reduced_prob,
        rad_terms,
        chosen_ws,
        w_sum,
        lhs_reduced,
        other_side.clone(),
        r_sq_expr,
        rhs_rad,
        rad_on_lhs,
        is_strict,
    ))
}

pub(crate) fn step_compose_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (
        reduced_prob,
        rad_terms,
        chosen_ws,
        w_sum,
        lhs_reduced,
        other_side,
        r_sq_expr,
        rhs_rad,
        rad_on_lhs,
        is_strict,
    ) = step_build_radical_cauchy(problem, weights, limits)?;
    lift_cauchy_case_split(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_weighted_radical_cauchy_leaf(
            leaf_prob,
            &rad_terms,
            &chosen_ws,
            &w_sum,
            &lhs_reduced,
            &other_side,
            &r_sq_expr,
            rhs_rad.as_ref(),
            rad_on_lhs,
            is_strict,
            &reduced_prob,
            leaf_cert,
            limits,
        )
    })
}

type RevAmgmTerm = (Poly, Poly, BigRational, BigRational, String, u32, u32);

pub(crate) fn step_build_reverse_amgm(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<(Problem, Vec<RevAmgmTerm>, Expr, bool)> {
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

    let mut terms: Vec<RevAmgmTerm> = Vec::with_capacity(k);
    let mut lower_poly = Poly::zero();
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        let (c, d, var, deg_k, deg_m) = detect_amgm_denom(&d_p)?;
        let sum_cd = &c + &d;
        let x_rem = Poly::var(&var).pow(deg_k - deg_m, limits).ok()?;
        let part1 = n_p.scale(&(BigRational::one() / &c));
        let part2 = n_p.mul(&x_rem, limits).ok()?.scale(&(&d / (&c * &sum_cd)));
        let lb_i = part1.sub(&part2, limits).ok()?;
        lower_poly = lower_poly.add(&lb_i, limits).ok()?;
        terms.push((n_p, d_p, c, d, var, deg_k, deg_m));
    }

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
    Some((reduced_prob, terms, other_side.clone(), is_strict))
}

pub(crate) fn step_compose_reverse_amgm(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (_, terms, other_side, is_strict) = step_build_reverse_amgm(problem, limits)?;
    lift_cauchy_case_split(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_reverse_amgm_leaf(leaf_prob, &terms, &other_side, is_strict, leaf_cert, limits)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;

    #[test]
    fn test_weighted_radical_cauchy_targets() -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        let p137 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("sqrt((2*a)/(a+b))+sqrt((2*b)/(b+c))+sqrt((2*c)/(c+a)) <= 3")?,
        };
        let c137 = prove_radical_sum_via_cauchy(&p137, 2, 8, 4, limits);
        assert!(c137.is_some());

        let p52 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("a < 1")?,
                parse_relation("b > 0")?,
                parse_relation("b < 1")?,
                parse_relation("c > 0")?,
                parse_relation("c < 1")?,
            ],
            goal: parse_relation("sqrt(a*b*c)+sqrt((1-a)*(1-b)*(1-c)) < 1")?,
        };
        let c52 = prove_radical_sum_via_cauchy(&p52, 2, 8, 4, limits);
        assert!(c52.is_some());
        Ok(())
    }
}
