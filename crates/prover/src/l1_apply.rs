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
        lifted_l = lifted_l.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_r = lifted_r.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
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
        degree: u32,
        scale_expr: Expr,
        fresh_var: String,
    }
    let mut recip_terms: Vec<RecipTerm> = Vec::new();
    let mut replaced_terms: Vec<Expr> = Vec::new();
    let mut seen_rads: BTreeMap<(Expr, u32), String> = BTreeMap::new();
    let mut lift_counter = 0usize;

    for t in &terms {
        if !t.has_radicals() {
            replaced_terms.push(t.clone());
            continue;
        }
        let (numer, rad, deg) = extract_div_kth_root(t)?;
        let rad_at_sym = rad.eval_rational(&sym_pt).ok()?;
        let c0 = exact_rational_kth_root(&rad_at_sym, deg)?;
        // Choose homogeneous scale `C(x)` when `rad` is homogeneous of degree `k * deg` and no eq constraint.
        let scale_expr = if !has_eq_assump
            && !sym_sum.is_zero()
            && let Ok(rp) = Poly::from_expr(&rad, limits)
            && let Some(d) = rp.is_homogeneous()
            && d >= deg
            && d.is_multiple_of(deg)
            && let Some(ref vsum) = var_sum_expr
        {
            let k = d / deg;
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

        let fresh_var = if let Some(existing) = seen_rads.get(&(rad.clone(), deg)) {
            existing.clone()
        } else {
            let v = format!("__l1d{lift_counter}");
            lift_counter += 1;
            seen_rads.insert((rad.clone(), deg), v.clone());
            v
        };

        // Lower bound: `deg * C^(deg-1) * P / (A + (deg-1) * C^deg)`.
        let c_pow_d = Expr::mk_pow(scale_expr.clone(), Expr::int(deg as i64));
        let c_pow_dm1 = if deg == 2 {
            scale_expr.clone()
        } else {
            Expr::mk_pow(scale_expr.clone(), Expr::int((deg - 1) as i64))
        };
        let den_expr = Expr::mk_add(
            rad.clone(),
            Expr::mk_mul(Expr::int((deg - 1) as i64), c_pow_d),
        );
        let num_expr = Expr::mk_mul(
            Expr::int(deg as i64),
            Expr::mk_mul(c_pow_dm1, numer.clone()),
        );
        replaced_terms.push(Expr::mk_div(num_expr, den_expr));
        recip_terms.push(RecipTerm {
            numer,
            radicand: rad,
            degree: deg,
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

    let reduced_cert = crate::cauchy::prove_via_titu_cauchy(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        prove_inequality_sos(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if reduced_cert.homogenization.is_some() || reduced_cert.case_split.is_some() {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift every radicand with STRICT positivity `A_i > 0` so `r_i > 0`!
    let mut rad_lift_map: BTreeMap<(Expr, u32), (usize, usize, usize)> = BTreeMap::new(); // (rad, deg) -> (lift_idx, r_pos_step, r_eq_step)
    let mut seen_order = BTreeSet::new();
    for rt in &recip_terms {
        if !seen_order.insert((rt.radicand.clone(), rt.degree)) {
            continue;
        }
        let pos_step = builder.prove_pos(&rt.radicand)?;
        let lift_idx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rt.fresh_var.clone(),
            radicand: rt.radicand.clone(),
            nonneg_step: pos_step,
            degree: rt.degree,
        });
        let r_pos_step = builder.push_step(L0Rule::RadicalNonNeg(lift_idx));
        let r_eq_step = builder.push_step(L0Rule::RadicalEq(lift_idx));
        builder
            .pos_steps
            .insert(Poly::var(&rt.fresh_var), r_pos_step);
        builder
            .nonneg_steps
            .insert(Poly::var(&rt.fresh_var), r_pos_step);
        // Guard `A_i^(1/deg)` as a denominator!
        builder
            .denom_guards
            .push((Expr::Var(rt.fresh_var.clone()), r_pos_step));
        rad_lift_map.insert(
            (rt.radicand.clone(), rt.degree),
            (lift_idx, r_pos_step, r_eq_step),
        );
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

    // Build `Q_i = A_i + (d-1)*C_i^d > 0` and `P_i * (Q_i - d*C_i^(d-1)*r_i) >= 0` for each `RecipTerm`.
    let mut q_polys: Vec<(Poly, usize)> = Vec::new();
    let mut r_pos_steps: Vec<usize> = Vec::new();
    let mut l1_term_steps: Vec<usize> = Vec::new();
    for rt in &recip_terms {
        let (_, r_pos_step, r_eq_step) = rad_lift_map[&(rt.radicand.clone(), rt.degree)];
        r_pos_steps.push(r_pos_step);
        let d = rt.degree;
        let c_pow_d = Expr::mk_pow(rt.scale_expr.clone(), Expr::int(d as i64));
        let c_pow_dm1 = if d == 2 {
            rt.scale_expr.clone()
        } else {
            Expr::mk_pow(rt.scale_expr.clone(), Expr::int((d - 1) as i64))
        };
        let q_expr = Expr::mk_add(
            rt.radicand.clone(),
            Expr::mk_mul(Expr::int((d - 1) as i64), c_pow_d),
        );
        let q_poly = Poly::from_expr(&q_expr, limits).ok()?;
        let a_pos = builder.prove_pos(&rt.radicand)?;
        let c_pos = builder.prove_pos(&rt.scale_expr)?;
        let mut c_pow_d_pos = c_pos;
        for _ in 1..d {
            c_pow_d_pos = builder.push_step(L0Rule::MulPos(c_pow_d_pos, c_pos));
        }
        let dm1_step = builder.prove_pos(&Expr::int((d - 1) as i64))?;
        let dm1_c_pos = builder.push_step(L0Rule::MulPos(dm1_step, c_pow_d_pos));
        let q_pos = builder.push_step(L0Rule::AddNonNeg(a_pos, dm1_c_pos));
        let q_pos_id = builder.push_step(L0Rule::PolyIdentity {
            target: q_poly.to_expr(),
            base: Some(q_pos),
            ideal_terms: vec![],
        });
        q_polys.push((q_poly, q_pos_id));

        // Prove `P_i >= 0` and `P_i * ((r_i - C_i)^2 * sum_{j=0}^{d-2} (j+1)*C_i^j*r_i^(d-2-j) - (r_i^d - A_i)) >= 0`.
        let p_nn = builder.prove_nonneg(&rt.numer)?;
        let sq_step = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(rt.fresh_var.clone()),
            rt.scale_expr.clone(),
        )));
        let base_step = if d == 2 {
            sq_step
        } else {
            let mut factor_sum: Option<usize> = None;
            for j in 0..=(d - 2) {
                let coeff_step = builder.prove_pos(&Expr::int((j + 1) as i64))?;
                let mut term_step = coeff_step;
                for _ in 0..j {
                    term_step = builder.push_step(L0Rule::MulNonNeg(term_step, c_pos));
                }
                for _ in 0..(d - 2 - j) {
                    term_step = builder.push_step(L0Rule::MulNonNeg(term_step, r_pos_step));
                }
                factor_sum = Some(match factor_sum {
                    None => term_step,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_step)),
                });
            }
            builder.push_step(L0Rule::MulNonNeg(sq_step, factor_sum?))
        };
        let inner_target = Expr::mk_sub(
            q_expr,
            Expr::mk_mul(
                Expr::int(d as i64),
                Expr::mk_mul(c_pow_dm1, Expr::Var(rt.fresh_var.clone())),
            ),
        );
        let inner_ge = builder.push_step(L0Rule::PolyIdentity {
            target: inner_target,
            base: Some(base_step),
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
        lifted_l = lifted_l.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_r = lifted_r.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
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

fn extract_div_kth_root(e: &Expr) -> Option<(Expr, Expr, u32)> {
    match e {
        Expr::Div(num, den) if !num.has_radicals() => {
            if let Expr::Call(name, args) = den.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && !args[0].has_radicals()
            {
                return Some((num.as_ref().clone(), args[0].clone(), 2));
            }
            if let Expr::Pow(base, exp) = den.as_ref()
                && !base.has_radicals()
                && let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r.numer() == &BigInt::from(1)
                && let Ok(d) = u32::try_from(r.denom())
                && (2..=4).contains(&d)
            {
                return Some((num.as_ref().clone(), base.as_ref().clone(), d));
            }
            None
        }
        _ => None,
    }
}

#[allow(dead_code)]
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

/// Exact rational `k`-th root (`k in 2..=4`) of a strictly positive `BigRational`.
fn exact_rational_kth_root(x: &BigRational, k: u32) -> Option<BigRational> {
    if !x.is_positive() {
        return None;
    }
    let root_int = |n: &BigInt, k: u32| -> Option<BigInt> {
        let r = n.nth_root(k);
        if r.pow(k) == *n { Some(r) } else { None }
    };
    let rn = root_int(x.numer(), k)?;
    let rd = root_int(x.denom(), k)?;
    Some(BigRational::new(rn, rd))
}

/// Extract `(P, A, k)` from `P * A^(1/k)` or `P * sqrt(A)` (`k in {2, 3, 4}`, `P` polynomial, `A` polynomial).
fn extract_poly_kth_root(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr, u32)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some((Poly::one(), args[0].clone(), 2))
        }
        Expr::Pow(base, exp) if !base.has_radicals() => {
            let r = exp.eval_rational(&BTreeMap::new()).ok()?;
            if r.numer() == &BigInt::from(1) {
                let d = u32::try_from(r.denom()).ok()?;
                if (2..=4).contains(&d) {
                    return Some((Poly::one(), (**base).clone(), d));
                }
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && a.denominators().is_empty()
                && let Some((p, rad, k)) = extract_poly_kth_root(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, rad, k));
            }
            if !b.has_radicals()
                && b.denominators().is_empty()
                && let Some((p, rad, k)) = extract_poly_kth_root(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, rad, k));
            }
            None
        }
        _ => None,
    }
}

/// Pure-L0 $k$-th Root Tangent Upper-Bound Engine (`k in {2, 3, 4}`):
/// For `sum_i P_i * A_i^(1/k) <= R` (with `P_i >= 0` polynomial, `R` radical-free),
/// finds rational `c_i > 0` with `c_i^k = A_i(sym_pt)`, applies the exact pure-L0 tangent identity
///   `A_i + (k-1)*c_i^k - k*c_i^(k-1)*r_i = (r_i - c_i)^2 * sum_{j=0}^{k-2} (j+1)*c_i^j*r_i^(k-2-j) - (r_i^k - A_i) >= 0`,
/// solves the reduced radical-free inequality via pure-L0 SOS, and inline-expands every step!
pub fn prove_kth_root_sum_via_l1(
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

    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    if raw_terms.is_empty() {
        return None;
    }

    // Try canonical symmetric points (including `2` for `a^2+b^2+c^2 = 12`!).
    let mut trial_pts: Vec<BTreeMap<String, BigRational>> = Vec::new();
    if let Some(pt) = find_symmetric_point(problem) {
        trial_pts.push(pt);
    }
    // Check if any term has a genuine `k >= 3` root or polynomial `P_i` (otherwise `prove_radical_sum_via_l1` already ran).
    let mut parsed: Vec<(Poly, Expr, u32)> = Vec::with_capacity(raw_terms.len());
    let mut has_new_feature = false;
    for t in &raw_terms {
        let (p, a, k) = extract_poly_kth_root(t, limits)?;
        // Allow constant denominators (e.g. `9/4`) inside `a`, reject variable denominators.
        if a.denominators().iter().any(|d| !matches!(d, Expr::Num(_))) {
            return None;
        }
        if k >= 3 || p.degree() >= 1 {
            has_new_feature = true;
        }
        parsed.push((p, a, k));
    }
    if !has_new_feature {
        return None;
    }

    let sym_pt = trial_pts.into_iter().next()?;
    let mut scales: Vec<BigRational> = Vec::with_capacity(parsed.len());
    let mut upper_terms: Vec<Expr> = Vec::with_capacity(parsed.len());
    for (p_i, a_i, k) in &parsed {
        let val_a = a_i.eval_rational(&sym_pt).ok()?;
        let c_i = exact_rational_kth_root(&val_a, *k)?;
        let k_rat = BigRational::from_integer(BigInt::from(*k as i64));
        let km1_rat = BigRational::from_integer(BigInt::from((*k - 1) as i64));
        let ck = c_i.pow(*k as i32);
        let ckm1 = c_i.pow((*k - 1) as i32);
        let denom_c = &k_rat * &ckm1;
        // Upper bound: `P_i * (A_i + (k-1)*c_i^k) / (k * c_i^(k-1))`.
        let lin_e = Expr::mk_mul(
            Expr::Num(BigRational::one() / denom_c),
            Expr::mk_add(a_i.clone(), Expr::Num(&km1_rat * &ck)),
        );
        let term_e = if *p_i == Poly::one() {
            lin_e
        } else {
            Expr::mk_mul(p_i.to_expr(), lin_e)
        };
        upper_terms.push(term_e);
        scales.push(c_i);
    }

    let reduced_sum = upper_terms.into_iter().reduce(Expr::mk_add)?;
    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: reduced_sum,
            op: RelOp::Le,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: RelOp::Ge,
            rhs: reduced_sum,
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
    if !reduced_cert.radical_lifts.is_empty()
        || reduced_cert.homogenization.is_some()
        || reduced_cert.case_split.is_some()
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

    let mut rad_lift_map: BTreeMap<(Expr, u32), (String, usize, usize)> = BTreeMap::new();
    let mut l_cnt = 0usize;
    for (_, a_i, k) in &parsed {
        let key = (a_i.clone(), *k);
        if rad_lift_map.contains_key(&key) {
            continue;
        }
        let nn_step = builder
            .prove_pos(a_i)
            .or_else(|| builder.prove_nonneg(a_i))?;
        let v = format!("__kr{l_cnt}");
        l_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: a_i.clone(),
            nonneg_step: nn_step,
            degree: *k,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), r_nn);
        rad_lift_map.insert(key, (v, r_nn, r_eq));
    }

    // Compute common denominator of `reduced_prob` vs `problem`!
    let (_, dr_red) = Poly::rational_from_expr(&reduced_prob.goal.rhs, limits).ok()?;
    let (_, dl_red) = Poly::rational_from_expr(&reduced_prob.goal.lhs, limits).ok()?;
    let d_red = dl_red.mul(&dr_red, limits).ok()?;
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (gln, gld) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let d_goal = gld.mul(&grd, limits).ok()?;
    let raw_goal = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge => raw_goal,
        RelOp::Le => raw_goal.neg(),
        _ => return None,
    };

    // Ratio `d_red / d_goal` must be a positive rational constant `scale_c`!
    let (m1, c1) = d_red.terms().iter().next()?;
    let (m2, c2) = d_goal.terms().iter().next()?;
    if m1 != m2 || c2.is_zero() {
        return None;
    }
    let scale_c = c1 / c2;
    if !scale_c.is_positive() || d_goal.scale(&scale_c) != d_red {
        return None;
    }

    // Emit pure-L0 tangent gap for each term:
    // `P_i * ((A_i + (k-1)*c^k)/(k*c^(k-1)) - r_i) >= 0` scaled by `d_goal`!
    let d_goal_pos = builder.prove_pos(&d_goal.to_expr())?;
    let mut gap_sum: Option<usize> = None;
    for (idx, (p_i, a_i, k)) in parsed.iter().enumerate() {
        let c = &scales[idx];
        let (rv, r_nn, r_eq) = &rad_lift_map[&(a_i.clone(), *k)];
        let k_rat = BigRational::from_integer(BigInt::from(*k as i64));
        let km1_rat = BigRational::from_integer(BigInt::from((*k - 1) as i64));
        let denom_c = &k_rat * c.pow((*k - 1) as i32);

        // Build `Q(r) = sum_{j=0}^{k-2} (j+1) * c^j * r^(k-2-j) >= 0`.
        let mut q_step: Option<usize> = None;
        for j in 0..=(*k - 2) {
            let coeff = BigRational::from_integer(BigInt::from((j + 1) as i64)) * c.pow(j as i32);
            let mut term = builder.push_step(L0Rule::ConstPos(coeff));
            for _ in 0..(*k - 2 - j) {
                term = builder.push_step(L0Rule::MulNonNeg(term, *r_nn));
            }
            q_step = Some(match q_step {
                None => term,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(rv.clone()),
            Expr::Num(c.clone()),
        )));
        let prod_sq_q = builder.push_step(L0Rule::MulNonNeg(sq, q_step?));
        // Subtract `(r^k - A_i)` via `PolyIdentity` to get `A_i + (k-1)*c^k - k*c^(k-1)*r >= 0`!
        let a_p = Poly::from_expr(a_i, limits).ok()?;
        let gap_poly = a_p
            .add(&Poly::constant(&km1_rat * c.pow(*k as i32)), limits)
            .ok()?
            .sub(&Poly::var(rv).scale(&denom_c), limits)
            .ok()?;
        let gap_ge = builder.push_step(L0Rule::PolyIdentity {
            target: gap_poly.to_expr(),
            base: Some(prod_sq_q),
            ideal_terms: vec![(Expr::int(-1), *r_eq)],
        });
        // Scale by `1 / denom_c > 0` and multiply by `P_i >= 0` and `d_goal > 0`!
        let inv_d = builder.push_step(L0Rule::ConstPos(BigRational::one() / &denom_c));
        let mut term_gap = builder.push_step(L0Rule::MulNonNeg(inv_d, gap_ge));
        if *p_i != Poly::one() {
            let p_nn = builder.prove_nonneg(&p_i.to_expr())?;
            term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, p_nn));
        }
        term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, d_goal_pos));
        gap_sum = Some(match gap_sum {
            None => term_gap,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_gap)),
        });
    }

    // Splice `reduced_cert` and scale by `1 / scale_c`!
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let red_concl = reduced_cert.conclusion + offset;
    let scaled_red = if scale_c.is_one() {
        red_concl
    } else {
        let inv_s = builder.push_step(L0Rule::ConstPos(BigRational::one() / &scale_c));
        builder.push_step(L0Rule::MulNonNeg(inv_s, red_concl))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_red, gap_sum?));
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

/// Extract exact cube `e^3` eliminating `^(1/3)` and `^(2/3)` in products/quotients!
fn cube_expr_elim_cbrt(e: &Expr) -> Option<Expr> {
    if !e.has_radicals() {
        return Some(Expr::mk_pow(e.clone(), Expr::int(3)));
    }
    match e {
        Expr::Pow(base, exp) if !base.has_radicals() => {
            let r = exp.eval_rational(&BTreeMap::new()).ok()?;
            let three_r = r * BigRational::from_integer(BigInt::from(3));
            if three_r.is_integer() && three_r.is_positive() {
                let p = i64::try_from(three_r.numer()).ok()?;
                if p == 1 {
                    return Some((**base).clone());
                } else if p <= 6 {
                    return Some(Expr::mk_pow((**base).clone(), Expr::int(p)));
                }
            }
            None
        }
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            cube_expr_elim_cbrt(a)?,
            cube_expr_elim_cbrt(b)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            cube_expr_elim_cbrt(a)?,
            cube_expr_elim_cbrt(b)?,
        )),
        _ => None,
    }
}

/// Pure-L0 Cube-Root Power-Mean Engine for `sum_{i=1}^m A_i^(1/3) <= R` (`m in {2, 3}`):
/// Uses the exact pure-L0 identities:
///   - `m = 2`: `4*(r1^3 + r2^3) - (r1 + r2)^3 = 3*(r1 + r2)*(r1 - r2)^2 >= 0`
///   - `m = 3`: `9*(r1^3 + r2^3 + r3^3) - (r1 + r2 + r3)^3 = 3*sum(ri+rj)(ri-rj)^2 + (r1+r2+r3)*sum(ri-rj)^2 >= 0`
///
/// Reduces to `m^2 * sum A_i <= R^3`, and closes `R^3 - S^3 >= 0 => R - S >= 0` via `DivPosFactor`
/// by `R^2 + R*S + S^2 > 0`!
pub fn prove_cuberoot_sum_via_power_mean(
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
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let m = raw_terms.len();
    if m != 2 && m != 3 {
        return None;
    }
    let mut rads: Vec<Expr> = Vec::with_capacity(m);
    for t in &raw_terms {
        let (p, a, k) = extract_poly_kth_root(t, limits)?;
        if k != 3 || p != Poly::one() || a.has_radicals() {
            return None;
        }
        rads.push(a);
    }

    let r_cube = cube_expr_elim_cbrt(other_side)?;
    if r_cube.has_radicals() {
        return None;
    }

    let m_sq = (m * m) as i64;
    let sum_a = rads.iter().cloned().reduce(Expr::mk_add)?;
    let lhs_red = Expr::mk_mul(Expr::int(m_sq), sum_a);
    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: lhs_red.clone(),
            op: RelOp::Le,
            rhs: r_cube.clone(),
        }
    } else {
        Relation {
            lhs: r_cube.clone(),
            op: RelOp::Ge,
            rhs: lhs_red.clone(),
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
    if !reduced_cert.radical_lifts.is_empty()
        || reduced_cert.homogenization.is_some()
        || reduced_cert.case_split.is_some()
    {
        return None;
    }

    // Build combined pure-L0 certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut r_vars: Vec<String> = Vec::with_capacity(m);
    let mut r_nns: Vec<usize> = Vec::with_capacity(m);
    let mut r_eqs: Vec<usize> = Vec::with_capacity(m);
    let mut rad_nums: Vec<Poly> = Vec::with_capacity(m);
    let mut rad_dens: Vec<Poly> = Vec::with_capacity(m);
    for (idx, a) in rads.iter().enumerate() {
        let (na, da) = Poly::rational_from_expr(a, limits).ok()?;
        let _da_pos = builder.prove_pos(&da.to_expr())?;
        let nn = builder
            .prove_pos(&na.to_expr())
            .or_else(|| builder.prove_nonneg(&na.to_expr()))?;
        let v = format!("__pm{idx}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: a.clone(),
            nonneg_step: nn,
            degree: 3,
        });
        let rnn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let req = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), rnn);
        r_vars.push(v);
        r_nns.push(rnn);
        r_eqs.push(req);
        rad_nums.push(na);
        rad_dens.push(da);
    }

    // Lift any cube roots in `other_side` (`R`), e.g. `2^(2/3) * (a+b)^(1/3)` or `3 * 2^(1/3)`.
    let mut rhs_lifted = other_side.clone();
    let mut rhs_eqs: Vec<(Poly, usize, u32)> = Vec::new();
    for (rhs_cnt, (rad, deg)) in other_side.frac_power_radicands().into_iter().enumerate() {
        if deg != 3 {
            return None;
        }
        let (nrad, drad) = Poly::rational_from_expr(&rad, limits).ok()?;
        let _drad_pos = builder.prove_pos(&drad.to_expr())?;
        let nn = builder
            .prove_pos(&nrad.to_expr())
            .or_else(|| builder.prove_nonneg(&nrad.to_expr()))?;
        let v = format!("__pmr{rhs_cnt}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: rad.clone(),
            nonneg_step: nn,
            degree: 3,
        });
        let rnn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let req = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), rnn);
        if builder.prove_pos(&nrad.to_expr()).is_some() {
            builder.pos_steps.insert(Poly::var(&v), rnn);
        }
        rhs_lifted = rhs_lifted.replace_frac_power(&rad, 3, &v);
        let eq_p = drad
            .mul(&Poly::var(&v).pow(3, limits).ok()?, limits)
            .ok()?
            .sub(&nrad, limits)
            .ok()?;
        rhs_eqs.push((eq_p, req, 3));
    }
    if rhs_lifted.has_radicals() {
        return None;
    }

    // Emit pure-L0 power-mean gap: `m^2 * sum(r_i^3) - (sum r_i)^3 >= 0`!
    let pm_sos = if m == 2 {
        let sum_01 = builder.push_step(L0Rule::AddNonNeg(r_nns[0], r_nns[1]));
        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(r_vars[0].clone()),
            Expr::Var(r_vars[1].clone()),
        )));
        let c3 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
        let t1 = builder.push_step(L0Rule::MulNonNeg(c3, sum_01));
        builder.push_step(L0Rule::MulNonNeg(t1, sq))
    } else {
        // `3*sum(ri+rj)(ri-rj)^2 + (r0+r1+r2)*sum(ri-rj)^2`
        let c3 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
        let mut pair_part: Option<usize> = None;
        let mut sq_sum: Option<usize> = None;
        for (i, j) in [(0usize, 1usize), (1, 2), (2, 0)] {
            let s_ij = builder.push_step(L0Rule::AddNonNeg(r_nns[i], r_nns[j]));
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::Var(r_vars[i].clone()),
                Expr::Var(r_vars[j].clone()),
            )));
            let p_ij = builder.push_step(L0Rule::MulNonNeg(s_ij, sq_ij));
            pair_part = Some(match pair_part {
                None => p_ij,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, p_ij)),
            });
            sq_sum = Some(match sq_sum {
                None => sq_ij,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, sq_ij)),
            });
        }
        let t_a = builder.push_step(L0Rule::MulNonNeg(c3, pair_part?));
        let s01 = builder.push_step(L0Rule::AddNonNeg(r_nns[0], r_nns[1]));
        let s012 = builder.push_step(L0Rule::AddNonNeg(s01, r_nns[2]));
        let t_b = builder.push_step(L0Rule::MulNonNeg(s012, sq_sum?));
        builder.push_step(L0Rule::AddNonNeg(t_a, t_b))
    };

    // Scale `pm_sos` by `d_prod = prod_i d_i > 0` and replace `d_i * r_i^3` with `n_i` via `r_eqs`!
    let mut d_prod = Poly::one();
    for da in &rad_dens {
        d_prod = d_prod.mul(da, limits).ok()?;
    }
    let pm_sos_scaled = if d_prod == Poly::one() {
        pm_sos
    } else {
        let dp_pos = builder.prove_pos(&d_prod.to_expr())?;
        builder.push_step(L0Rule::MulNonNeg(dp_pos, pm_sos))
    };

    let mut sum_r_poly = Poly::zero();
    let mut sum_q_n_poly = Poly::zero();
    let mut pm_ideal: Vec<(Expr, usize)> = Vec::with_capacity(m);
    for i in 0..m {
        sum_r_poly = sum_r_poly.add(&Poly::var(&r_vars[i]), limits).ok()?;
        let mut q_i = Poly::one();
        for (j, dj) in rad_dens.iter().enumerate() {
            if j != i {
                q_i = q_i.mul(dj, limits).ok()?;
            }
        }
        sum_q_n_poly = sum_q_n_poly
            .add(&q_i.mul(&rad_nums[i], limits).ok()?, limits)
            .ok()?;
        let coeff = q_i.scale(&BigRational::from_integer(BigInt::from(-m_sq)));
        pm_ideal.push((coeff.to_expr(), r_eqs[i]));
    }
    let pm_target = sum_q_n_poly
        .scale(&BigRational::from_integer(BigInt::from(m_sq)))
        .sub(
            &d_prod.mul(&sum_r_poly.pow(3, limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?;
    let pm_ge = builder.push_step(L0Rule::PolyIdentity {
        target: pm_target.to_expr(),
        base: Some(pm_sos_scaled),
        ideal_terms: pm_ideal,
    });

    // Splice `reduced_cert` (`n_r3 * d_l - n_l * d_r3 >= 0`) and combine with `pm_ge`!
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    for (g_expr, g_step) in &reduced_cert.denom_guards {
        builder.denom_guards.push((g_expr.clone(), g_step + offset));
    }
    let red_concl = reduced_cert.conclusion + offset;

    let (_, d_l) = Poly::rational_from_expr(&lhs_red, limits).ok()?;
    let (n_r3, d_r3) = Poly::rational_from_expr(&r_cube, limits).ok()?;
    let red_scaled = if d_prod == Poly::one() {
        red_concl
    } else {
        let dp_pos = builder.prove_pos(&d_prod.to_expr())?;
        builder.push_step(L0Rule::MulNonNeg(dp_pos, red_concl))
    };
    let dl_dr3 = d_l.mul(&d_r3, limits).ok()?;
    let pm_scaled = if dl_dr3 == Poly::one() {
        pm_ge
    } else {
        let dl_dr3_pos = builder.prove_pos(&dl_dr3.to_expr())?;
        builder.push_step(L0Rule::MulNonNeg(dl_dr3_pos, pm_ge))
    };
    let combined_raw = builder.push_step(L0Rule::AddNonNeg(red_scaled, pm_scaled));

    // Cancel `d_prod * d_l > 0` to get `n_r3 - d_r3 * (sum r_i)^3 >= 0`!
    let dp_dl = d_prod.mul(&d_l, limits).ok()?;
    let combined = if dp_dl == Poly::one() {
        combined_raw
    } else {
        let dp_dl_pos = builder.prove_pos(&dp_dl.to_expr())?;
        let quot_p = n_r3
            .sub(
                &d_r3.mul(&sum_r_poly.pow(3, limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        builder.push_step(L0Rule::DivPosFactor {
            product_step: combined_raw,
            pos_factor_step: dp_dl_pos,
            quotient: quot_p.to_expr(),
        })
    };

    // Link `n_r^3 - (d_r * sum r_i)^3` to `combined` modulo `rhs_eqs`!
    let (n_r, d_r) = Poly::rational_from_expr(&rhs_lifted, limits).ok()?;
    let d_r_sum_r = d_r.mul(&sum_r_poly, limits).ok()?;
    let target_poly = n_r.sub(&d_r_sum_r, limits).ok()?;
    let r_pos = builder.prove_pos(&n_r.to_expr())?;
    let d_r_pos = builder.prove_pos(&d_r.to_expr())?;
    let sum_r_nn = {
        let mut acc = r_nns[0];
        for &rn in &r_nns[1..] {
            acc = builder.push_step(L0Rule::AddNonNeg(acc, rn));
        }
        acc
    };
    let dr_sum_r_nn = if d_r == Poly::one() {
        sum_r_nn
    } else {
        builder.push_step(L0Rule::MulNonNeg(d_r_pos, sum_r_nn))
    };
    // Divisor `n_r^2 + n_r*(d_r*S) + (d_r*S)^2 > 0`!
    let r2_pos = builder.push_step(L0Rule::MulPos(r_pos, r_pos));
    let rs_nn = builder.push_step(L0Rule::MulNonNeg(r_pos, dr_sum_r_nn));
    let s2_nn = builder.push_step(L0Rule::MulNonNeg(dr_sum_r_nn, dr_sum_r_nn));
    let d1 = builder.push_step(L0Rule::AddNonNeg(r2_pos, rs_nn));
    let div_pos = builder.push_step(L0Rule::AddNonNeg(d1, s2_nn));

    let cube_diff = n_r
        .pow(3, limits)
        .ok()?
        .sub(&d_r_sum_r.pow(3, limits).ok()?, limits)
        .ok()?;
    let gap_rhs = n_r.pow(3, limits).ok()?.sub(&n_r3, limits).ok()?;
    let mut rhs_ideal: Vec<(Expr, usize)> = Vec::new();
    if !gap_rhs.is_zero() {
        if d_r != Poly::one() {
            return None;
        }
        // Reduce `gap_rhs` using `rhs_eqs` (supports 1 or 2 cube-root factors in `R`, e.g., `2^(2/3)*(a+b)^(1/3)`).
        let mut rem = gap_rhs;
        for (eq_p, req_step, _) in &rhs_eqs {
            let v_name = eq_p
                .terms()
                .keys()
                .find(|m| m.degree() == 3 && m.powers().len() == 1)
                .and_then(|m| m.powers().keys().next().cloned())?;
            let (q, next_rem) = div_rem_by_var_cube(&rem, eq_p, &v_name, limits)?;
            if !q.is_zero() {
                rhs_ideal.push((q.to_expr(), *req_step));
            }
            rem = next_rem;
        }
        if !rem.is_zero() {
            return None;
        }
    }

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: cube_diff.to_expr(),
        base: Some(combined),
        ideal_terms: rhs_ideal,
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

/// Divide polynomial `p` by `eq_p = v^3 - rad` in variable `v` (`deg_v(rem) < 3`).
fn div_rem_by_var_cube(p: &Poly, eq_p: &Poly, v: &str, limits: PolyLimits) -> Option<(Poly, Poly)> {
    let mut rem = p.clone();
    let mut quot = Poly::zero();
    for _ in 0..8 {
        let mut high_q = Poly::zero();
        for (m, c) in rem.terms() {
            let ev = m.powers().get(v).copied().unwrap_or(0);
            if ev >= 3 {
                let mut rest_p = Poly::constant(c.clone());
                for (var, &e) in m.powers() {
                    let ne = if var == v { e - 3 } else { e };
                    if ne > 0 {
                        rest_p = rest_p
                            .mul(&Poly::var(var).pow(ne, limits).ok()?, limits)
                            .ok()?;
                    }
                }
                high_q = high_q.add(&rest_p, limits).ok()?;
            }
        }
        if high_q.is_zero() {
            break;
        }
        quot = quot.add(&high_q, limits).ok()?;
        rem = rem.sub(&high_q.mul(eq_p, limits).ok()?, limits).ok()?;
    }
    Some((quot, rem))
}
