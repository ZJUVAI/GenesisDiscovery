//! L1 Lemma Application Engine with 100% Pure-L0 Inline Expansion.
//!
//! Uses leak-free discovered L1 radical bounds:
//! - `sqrt(A) <= (A + c^2) / (2*c)` for rational `c > 0` (L0 proof: `(r - c)^2 >= 0` + `r^2 - A = 0`),
//! - `sqrt(X * Y) <= (X + Y) / 2` for `X, Y >= 0` (L0 proof via conjugate or `(rx - ry)^2 >= 0`).
//!
//! Eliminates square roots on the upper-bounded side of an inequality, solves the reduced
//! radical-free inequality via pure-L0 SOS, and inline-expands every L1 step into a single
//! `verify::ProofCert` DAG verified by `verify::verify_proof`.

use crate::sos::prove_inequality_sos;
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Check if a non-negative `BigRational` is a perfect square `c^2` (`c > 0`), returning `Some(c)`.
fn exact_rational_sqrt(x: &BigRational) -> Option<BigRational> {
    if !x.is_positive() {
        return None;
    }
    let rn = x.numer().sqrt();
    let rd = x.denom().sqrt();
    if &rn * &rn == *x.numer() && &rd * &rd == *x.denom() {
        Some(BigRational::new(rn, rd))
    } else {
        None
    }
}

/// Find a canonical symmetric feasible rational point `pt` for `problem` (e.g., `(k/n, ..., k/n)` or `(1, ..., 1)`).
fn find_symmetric_point(problem: &Problem) -> Option<BTreeMap<String, BigRational>> {
    let n = problem.variables.len();
    if n == 0 {
        return None;
    }
    let n_i = n as i64;
    for (num, den) in [(1i64, n_i), (1, 1), (2, n_i), (3, n_i), (2, 1), (3, 1)] {
        let val = BigRational::new(BigInt::from(num), BigInt::from(den));
        let pt: BTreeMap<String, BigRational> = problem
            .variables
            .iter()
            .map(|v| (v.clone(), val.clone()))
            .collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Ok(lv), Ok(rv)) = (a.lhs.eval_rational(&pt), a.rhs.eval_rational(&pt)) else {
                return false;
            };
            match a.op {
                RelOp::Eq => lv == rv,
                RelOp::Ge => lv >= rv,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv,
                RelOp::Lt => lv < rv,
                RelOp::Ne => lv != rv,
            }
        });
        if feasible {
            return Some(pt);
        }
    }
    None
}

/// Apply discovered L1 radical upper-bound lemma `sqrt(A) <= (A + c^2)/(2*c)`
/// to an inequality where all `sqrt(...)` appear additively on the `<=` side
/// (i.e., `lhs <= rhs` with `sqrt` only in `lhs`, or `lhs >= rhs` with `sqrt` only in `rhs`).
pub fn prove_radical_sum_via_l1(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    // Identify which side has the radicals to upper-bound.
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    // Only apply when `rad_side` is a sum of positive-coefficient `sqrt(A_i)` terms (no denominators around sqrt).
    if !rad_side.denominators().is_empty() {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(rad_side, &mut terms);
    if terms.is_empty() {
        return None;
    }

    let sym_pt = find_symmetric_point(problem)?;

    // Parse each additive term in `rad_side`: either `sqrt(A)`, `k * sqrt(A)` (k > 0 rational), or polynomial `P`.
    struct RadTerm {
        coeff: BigRational,
        radicand: Expr,
        c_val: BigRational,
        fresh_var: String,
    }
    let mut rad_terms: Vec<RadTerm> = Vec::new();
    let mut replaced_terms: Vec<Expr> = Vec::new();
    let mut seen_rads: BTreeMap<Expr, String> = BTreeMap::new();
    let mut lift_counter = 0usize;

    for t in &terms {
        if !t.has_radicals() {
            replaced_terms.push(t.clone());
            continue;
        }
        let (coeff, rad) = extract_pos_coeff_sqrt(t)?;
        // Evaluate radicand at symmetric point `sym_pt` and check if it's a perfect square `c^2`!
        let rad_at_sym = rad.eval_rational(&sym_pt).ok()?;
        let c_val = exact_rational_sqrt(&rad_at_sym)?;
        let fresh_var = if let Some(existing) = seen_rads.get(&rad) {
            existing.clone()
        } else {
            let v = format!("__l1r{lift_counter}");
            lift_counter += 1;
            seen_rads.insert(rad.clone(), v.clone());
            v
        };
        // Upper bound: `coeff * (rad + c^2) / (2 * c)`.
        let two_c = &c_val * BigRational::from_integer(BigInt::from(2));
        let scale = &coeff / &two_c;
        let bound_expr = Expr::mk_mul(
            Expr::Num(scale),
            Expr::mk_add(rad.clone(), Expr::Num(&c_val * &c_val)),
        );
        replaced_terms.push(bound_expr);
        rad_terms.push(RadTerm {
            coeff,
            radicand: rad,
            c_val,
            fresh_var,
        });
    }

    if rad_terms.is_empty() {
        return None;
    }

    // Build reduced radical-free problem: `sum(bound_expr) <= other_side`.
    let reduced_rad_side = replaced_terms.into_iter().reduce(Expr::mk_add)?;
    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: reduced_rad_side,
            op: RelOp::Le,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: RelOp::Ge,
            rhs: reduced_rad_side,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };

    // Solve the reduced radical-free problem via pure-L0 SOS!
    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )?;
    if reduced_cert.homogenization.is_some() {
        return None;
    }

    // Now build the combined L0 DAG certificate:
    // 1. Copy all steps & denom_guards of `reduced_cert` (which proves `d_other * (other_side - reduced_rad_side) >= 0`).
    // 2. Prove `rad_i >= 0` via `CertBuilder`, lift `sqrt(rad_i)` -> `__l1r_k` (`RadicalEq`).
    // 3. For each `RadTerm`, inline-expand the L1 lemma `coeff * ((rad + c^2)/(2c) - r) = (coeff / (2c)) * ((r - c)^2 - (r^2 - rad)) >= 0`!
    // 4. Multiply the L1 sum by `d_other > 0` (if `other_side` has denominators), add to `reduced_cert.conclusion`,
    //    and finish with one `PolyIdentity` matching `problem.goal`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Ensure every radicand is provably non-negative.
    let mut rad_lift_map: BTreeMap<Expr, (usize, usize)> = BTreeMap::new(); // rad -> (lift_idx, rad_eq_step)
    let mut seen_order = BTreeSet::new();
    for rt in &rad_terms {
        if !seen_order.insert(rt.radicand.clone()) {
            continue;
        }
        let nonneg_step = builder.prove_nonneg(&rt.radicand)?;
        let lift_idx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rt.fresh_var.clone(),
            radicand: rt.radicand.clone(),
            nonneg_step,
            degree: 2,
        });
        let eq_step = builder.push_step(L0Rule::RadicalEq(lift_idx));
        rad_lift_map.insert(rt.radicand.clone(), (lift_idx, eq_step));
    }

    // Inline-expand L1 lemma for each `RadTerm`:
    // `coeff / (2*c) * ((r - c)^2 - (r^2 - rad)) = coeff * ((rad + c^2)/(2*c) - r) >= 0`.
    let mut l1_sum_step: Option<usize> = None;
    for rt in &rad_terms {
        let (_, rad_eq_step) = rad_lift_map[&rt.radicand];
        let two_c = &rt.c_val * BigRational::from_integer(BigInt::from(2));
        let factor = &rt.coeff / &two_c;
        let sq_step = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(rt.fresh_var.clone()),
            Expr::Num(rt.c_val.clone()),
        )));
        let scaled_sq = if factor.is_one() {
            sq_step
        } else {
            let f_pos = builder.push_step(L0Rule::ConstPos(factor.clone()));
            builder.push_step(L0Rule::MulNonNeg(f_pos, sq_step))
        };
        // diff_poly = factor * (r^2 - 2*c*r + c^2) - factor * (r^2 - rad) = factor * (rad + c^2 - 2*c*r)
        let target_term = Expr::mk_mul(
            Expr::Num(factor.clone()),
            Expr::mk_sub(
                Expr::mk_add(rt.radicand.clone(), Expr::Num(&rt.c_val * &rt.c_val)),
                Expr::mk_mul(Expr::Num(two_c), Expr::Var(rt.fresh_var.clone())),
            ),
        );
        let term_ge = builder.push_step(L0Rule::PolyIdentity {
            target: target_term,
            base: Some(scaled_sq),
            ideal_terms: vec![(Expr::Num(-factor), rad_eq_step)],
        });
        l1_sum_step = Some(match l1_sum_step {
            None => term_ge,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_ge)),
        });
    }
    let l1_total = l1_sum_step?;

    // Guard denominators of `other_side`.
    if !builder.guard_all_denominators(other_side) {
        return None;
    }

    // Splice `reduced_cert.steps` into `builder.steps` (offsetting all step references by `offset`).
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        let shifted = shift_rule(rule, offset);
        builder.push_step(shifted);
    }
    for (g_expr, g_step) in &reduced_cert.denom_guards {
        builder.denom_guards.push((g_expr.clone(), g_step + offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Multiply `l1_total` by `d_other > 0` so it matches the cleared denominator of `reduced_concl`!
    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let scaled_l1 = if d_other == Poly::one() {
        l1_total
    } else {
        let d_pos = builder.prove_pos(&d_other.to_expr())?;
        builder.push_step(L0Rule::MulNonNeg(d_pos, l1_total))
    };

    // Combine `reduced_concl + scaled_l1 >= 0` and match exact `problem.goal` via `PolyIdentity`!
    let combined = builder.push_step(L0Rule::AddNonNeg(reduced_concl, scaled_l1));

    let mut lifted_l = problem.goal.lhs.clone();
    let mut lifted_r = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
        lifted_l = lifted_l.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        lifted_r = lifted_r.replace_subtree(&target, &Expr::Var(lift.var.clone()));
    }
    let (nl, dl) = Poly::rational_from_expr(&lifted_l, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_r, limits).ok()?;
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

/// Apply discovered L1 reciprocal-radical lower-bound lemma `P / sqrt(A) >= 2*C*P / (A + C^2)`
/// (with homogeneous scale `C(x) = (c_0 / (sum sym)^k) * (sum x_i)^k` when `A` is homogeneous
/// of even degree `2k`, or constant `C = c_0` otherwise) to inequalities of the form
/// `sum_i (P_i / sqrt(A_i)) >= other_side` (or `other_side <= sum_i (P_i / sqrt(A_i))`).
/// Inline-expands every L1 step into a 100% pure-L0 `ProofCert` verified by `verify_proof`.
pub fn prove_recip_radical_sum_via_l1(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    // Identify which side has the reciprocal radicals to lower-bound (`rad_side >= other_side`).
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(rad_side, &mut terms);
    if terms.is_empty() {
        return None;
    }

    let sym_pt = find_symmetric_point(problem)?;
    let has_eq_assump = problem.assumptions.iter().any(|a| a.op == RelOp::Eq);
    let sym_sum: BigRational = sym_pt.values().cloned().sum();
    let var_sum_expr: Option<Expr> = problem
        .variables
        .iter()
        .map(|v| Expr::Var(v.clone()))
        .reduce(Expr::mk_add);

    struct RecipTerm {
        numer: Expr,
        radicand: Expr,
        scale_expr: Expr,
        fresh_var: String,
    }
    let mut recip_terms: Vec<RecipTerm> = Vec::new();
    let mut replaced_terms: Vec<Expr> = Vec::new();
    let mut seen_rads: BTreeMap<Expr, String> = BTreeMap::new();
    let mut lift_counter = 0usize;

    for t in &terms {
        if !t.has_radicals() {
            replaced_terms.push(t.clone());
            continue;
        }
        let (numer, rad) = extract_div_sqrt(t)?;
        let rad_at_sym = rad.eval_rational(&sym_pt).ok()?;
        let c0 = exact_rational_sqrt(&rad_at_sym)?;
        // Choose homogeneous scale `C(x)` when `rad` is homogeneous of even degree `2k` and no eq constraint.
        let scale_expr = if !has_eq_assump
            && !sym_sum.is_zero()
            && let Ok(rp) = Poly::from_expr(&rad, limits)
            && let Some(d) = rp.is_homogeneous()
            && d >= 2
            && d.is_multiple_of(2)
            && let Some(ref vsum) = var_sum_expr
        {
            let k = d / 2;
            let mut sym_pow = BigRational::one();
            for _ in 0..k {
                sym_pow *= &sym_sum;
            }
            let coeff = &c0 / &sym_pow;
            let vpow = if k == 1 {
                vsum.clone()
            } else {
                Expr::mk_pow(vsum.clone(), Expr::int(k as i64))
            };
            if coeff.is_one() {
                vpow
            } else {
                Expr::mk_mul(Expr::Num(coeff), vpow)
            }
        } else {
            Expr::Num(c0)
        };

        let fresh_var = if let Some(existing) = seen_rads.get(&rad) {
            existing.clone()
        } else {
            let v = format!("__l1d{lift_counter}");
            lift_counter += 1;
            seen_rads.insert(rad.clone(), v.clone());
            v
        };

        // Lower bound: `2 * C * P / (A + C^2)`.
        let c_sq = Expr::mk_mul(scale_expr.clone(), scale_expr.clone());
        let den_expr = Expr::mk_add(rad.clone(), c_sq);
        let num_expr = Expr::mk_mul(
            Expr::int(2),
            Expr::mk_mul(scale_expr.clone(), numer.clone()),
        );
        replaced_terms.push(Expr::mk_div(num_expr, den_expr));
        recip_terms.push(RecipTerm {
            numer,
            radicand: rad,
            scale_expr,
            fresh_var,
        });
    }

    if recip_terms.is_empty() {
        return None;
    }

    let reduced_rad_side = replaced_terms.into_iter().reduce(Expr::mk_add)?;
    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: reduced_rad_side,
            op: RelOp::Ge,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: RelOp::Le,
            rhs: reduced_rad_side,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };

    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )?;
    if reduced_cert.homogenization.is_some() {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift every radicand with STRICT positivity `A_i > 0` so `r_i > 0`!
    let mut rad_lift_map: BTreeMap<Expr, (usize, usize, usize)> = BTreeMap::new(); // rad -> (lift_idx, r_pos_step, r_eq_step)
    let mut seen_order = BTreeSet::new();
    for rt in &recip_terms {
        if !seen_order.insert(rt.radicand.clone()) {
            continue;
        }
        let pos_step = builder.prove_pos(&rt.radicand)?;
        let lift_idx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rt.fresh_var.clone(),
            radicand: rt.radicand.clone(),
            nonneg_step: pos_step,
            degree: 2,
        });
        let r_pos_step = builder.push_step(L0Rule::RadicalNonNeg(lift_idx));
        let r_eq_step = builder.push_step(L0Rule::RadicalEq(lift_idx));
        builder
            .pos_steps
            .insert(Poly::var(&rt.fresh_var), r_pos_step);
        builder
            .nonneg_steps
            .insert(Poly::var(&rt.fresh_var), r_pos_step);
        // Guard `sqrt(A_i)` as a denominator!
        builder
            .denom_guards
            .push((Expr::Var(rt.fresh_var.clone()), r_pos_step));
        rad_lift_map.insert(rt.radicand.clone(), (lift_idx, r_pos_step, r_eq_step));
    }

    if !builder.guard_all_denominators(other_side) {
        return None;
    }

    // Splice `reduced_cert` into `builder` (proves `D_red * D_other * (sum B_i - other_side) >= 0`).
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Build `Q_i = A_i + C_i^2 > 0` and `P_i * (Q_i - 2*C_i*r_i) >= 0` for each `RecipTerm`.
    let mut q_polys: Vec<(Poly, usize)> = Vec::new();
    let mut r_pos_steps: Vec<usize> = Vec::new();
    let mut l1_term_steps: Vec<usize> = Vec::new();
    for rt in &recip_terms {
        let (_, r_pos_step, r_eq_step) = rad_lift_map[&rt.radicand];
        r_pos_steps.push(r_pos_step);
        let c_sq = Expr::mk_mul(rt.scale_expr.clone(), rt.scale_expr.clone());
        let q_expr = Expr::mk_add(rt.radicand.clone(), c_sq.clone());
        let q_poly = Poly::from_expr(&q_expr, limits).ok()?;
        let a_pos = builder.prove_pos(&rt.radicand)?;
        let c_sq_nn = builder.push_step(L0Rule::SquareNonNeg(rt.scale_expr.clone()));
        let q_pos = builder.push_step(L0Rule::AddNonNeg(a_pos, c_sq_nn));
        let q_pos_id = builder.push_step(L0Rule::PolyIdentity {
            target: q_poly.to_expr(),
            base: Some(q_pos),
            ideal_terms: vec![],
        });
        q_polys.push((q_poly, q_pos_id));

        // Prove `P_i >= 0` and `P_i * ((r_i - C_i)^2 - (r_i^2 - A_i)) >= 0`.
        let p_nn = builder.prove_nonneg(&rt.numer)?;
        let sq_step = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(rt.fresh_var.clone()),
            rt.scale_expr.clone(),
        )));
        let inner_target = Expr::mk_sub(
            q_expr,
            Expr::mk_mul(
                Expr::int(2),
                Expr::mk_mul(rt.scale_expr.clone(), Expr::Var(rt.fresh_var.clone())),
            ),
        );
        let inner_ge = builder.push_step(L0Rule::PolyIdentity {
            target: inner_target,
            base: Some(sq_step),
            ideal_terms: vec![(Expr::int(-1), r_eq_step)],
        });
        let p_times_inner = builder.push_step(L0Rule::MulNonNeg(p_nn, inner_ge));
        l1_term_steps.push(p_times_inner);
    }

    // `D_other > 0` (from `other_side`).
    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Multiply `reduced_concl` by `R_all = prod_i r_i > 0`.
    let mut r_all_pos = r_pos_steps[0];
    for &rs in &r_pos_steps[1..] {
        r_all_pos = builder.push_step(L0Rule::MulPos(r_all_pos, rs));
    }
    let scaled_reduced = builder.push_step(L0Rule::MulNonNeg(r_all_pos, reduced_concl));

    // For each `i`, multiply `l1_term_steps[i]` by `D_other * prod_{j != i} (r_j * Q_j) > 0` and sum!
    let mut l1_sum: Option<usize> = None;
    for (i, &init_step) in l1_term_steps.iter().enumerate() {
        let mut cur = init_step;
        if let Some(dp) = d_other_pos {
            cur = builder.push_step(L0Rule::MulNonNeg(cur, dp));
        }
        for j in 0..recip_terms.len() {
            if i != j {
                cur = builder.push_step(L0Rule::MulNonNeg(cur, r_pos_steps[j]));
                cur = builder.push_step(L0Rule::MulNonNeg(cur, q_polys[j].1));
            }
        }
        l1_sum = Some(match l1_sum {
            None => cur,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, cur)),
        });
    }
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_reduced, l1_sum?));

    // Compute `Q_all = prod_i Q_i > 0` and `target_poly` of `problem.goal`, then divide out `Q_all`!
    let mut q_all_poly = q_polys[0].0.clone();
    let mut q_all_pos = q_polys[0].1;
    for (qp, qs) in &q_polys[1..] {
        q_all_poly = q_all_poly.mul(qp, limits).ok()?;
        q_all_pos = builder.push_step(L0Rule::MulPos(q_all_pos, *qs));
    }

    let mut lifted_l = problem.goal.lhs.clone();
    let mut lifted_r = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
        lifted_l = lifted_l.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        lifted_r = lifted_r.replace_subtree(&target, &Expr::Var(lift.var.clone()));
    }
    let (nl, dl) = Poly::rational_from_expr(&lifted_l, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_r, limits).ok()?;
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

    let expected_prod = q_all_poly.mul(&target_poly, limits).ok()?;
    let prod_id = builder.push_step(L0Rule::PolyIdentity {
        target: expected_prod.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_id,
        pos_factor_step: q_all_pos,
        quotient: target_poly.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn extract_div_sqrt(e: &Expr) -> Option<(Expr, Expr)> {
    match e {
        Expr::Div(num, den) if !num.has_radicals() => {
            if let Expr::Call(name, args) = den.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && !args[0].has_radicals()
            {
                return Some((num.as_ref().clone(), args[0].clone()));
            }
            None
        }
        _ => None,
    }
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

fn extract_pos_coeff_sqrt(e: &Expr) -> Option<(BigRational, Expr)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some((BigRational::one(), args[0].clone()))
        }
        Expr::Mul(a, b) => {
            let empty = BTreeMap::new();
            if let Ok(c) = a.eval_rational(&empty)
                && c.is_positive()
                && let Some((c2, rad)) = extract_pos_coeff_sqrt(b)
            {
                return Some((c * c2, rad));
            }
            if let Ok(c) = b.eval_rational(&empty)
                && c.is_positive()
                && let Some((c2, rad)) = extract_pos_coeff_sqrt(a)
            {
                return Some((c * c2, rad));
            }
            None
        }
        _ => None,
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
