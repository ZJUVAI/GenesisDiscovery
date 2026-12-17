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
use num_traits::Signed;
use verify::{L0Rule, Problem, ProofCert, verify_proof};

/// Attempt to prove a rational sum inequality `sum_i (N_i / D_i) >= R` (or `<=`) via
/// pure-L0 Titu / Cauchy-Schwarz Engel reduction.
pub fn prove_via_titu_cauchy(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }

    // Identify the sum side (`sum_side >= other_side`).
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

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

    for cand in candidates {
        if let Some(cert) = try_titu_candidate(
            problem,
            &fracs,
            &cand,
            other_side,
            sum_on_lhs,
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
fn try_titu_candidate(
    problem: &Problem,
    fracs: &[(Poly, Poly)],
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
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

    // Build reduced single-denominator problem: `(sum P_i)^2 / (sum Q_i) >= other_side`.
    let sum_p_sq_expr = Expr::mk_pow(sum_p.to_expr(), Expr::int(2));
    let reduced_lhs = Expr::mk_div(sum_p_sq_expr, sum_q.to_expr());
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: reduced_lhs,
            op: RelOp::Ge,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: RelOp::Le,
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
    if reduced_cert.homogenization.is_some() || !reduced_cert.radical_lifts.is_empty() {
        return None;
    }

    // Build the combined 100% pure-L0 DAG certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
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

    // Prove `d_other > 0` (if `other_side` has a denominator).
    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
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

    // Splice `reduced_cert.steps` into `builder` (offsetting all step references by `offset`).
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;
    let scaled_reduced = builder.push_step(L0Rule::MulNonNeg(prod_q_pos, reduced_concl));

    // Combine: `titu_total + scaled_reduced >= 0` equals `(sum Q_i) * (prod extra_i) * target_poly`!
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

    // Compute exact `target_poly` of `problem.goal`.
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge => raw_diff,
        RelOp::Le => raw_diff.neg(),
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
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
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
