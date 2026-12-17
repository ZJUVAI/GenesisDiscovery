//! Automatic Local Tangent-Line Discovery & Additive Decomposition Prover (100% pure L0).
//!
//! For separable/symmetric constrained inequalities `sum_i f(x_i) >= C` (or `<= C`) under
//! `sum_i x_i = S` (or `sum_i x_i^2 = S`), discovers the exact rational tangent line
//! `a * x + b` (or `a * x^2 + b`) at the equality point `x_0`, proves the TINY 1-variable
//! inequality `f(t) >= a*t + b` via pure-L0 SOS, instantiates it for each variable `x_i`,
//! sums them via `AddNonNeg`, and cancels `sum_i (a*x_i + b) - C` via `PolyIdentity`.
//! Works for high-degree rational & radical expressions in 3, 4, 5+ variables!

use crate::counterexample::snap_rational;
use crate::sos::prove_inequality_sos;
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Split an `Add`/`Sub` expression into additive terms.
fn flatten_add(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// Check if `problem` has an additive constraint `sum(v_i) = S` or `sum(v_i^2) = S` (S > 0 rational)
/// and `goal` is `sum_i f(v_i) >= C` (or `<= C`) where each `f(v_i)` depends ONLY on `v_i`!
pub fn prove_via_tangent_line(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    // Determine whether goal is `sum f(v_i) >= C` (lower bound) or `sum f(v_i) <= C` (upper bound).
    let (sum_side, const_val, is_ge) = {
        let empty = BTreeMap::new();
        if let Ok(r_c) = problem.goal.rhs.eval_rational(&empty) {
            (&problem.goal.lhs, r_c, problem.goal.op == RelOp::Ge)
        } else if let Ok(l_c) = problem.goal.lhs.eval_rational(&empty) {
            (&problem.goal.rhs, l_c, problem.goal.op == RelOp::Le)
        } else {
            return None;
        }
    };

    // Split `sum_side` into exactly `n` univariate terms `f_i(v_i)`.
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() != n {
        return None;
    }

    // Match each term to its unique variable in `problem.variables`.
    let mut var_terms: Vec<(String, Expr)> = Vec::with_capacity(n);
    let mut used_vars = std::collections::BTreeSet::new();
    for term in &raw_terms {
        let fvs = term.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.into_iter().next()?;
        if !problem.variables.contains(&v) || !used_vars.insert(v.clone()) {
            return None;
        }
        var_terms.push((v, term.clone()));
    }

    // Check if all terms have the SAME univariate template `f(t)` (symmetric separable sum!).
    let template_f = {
        let mut sub = BTreeMap::new();
        sub.insert(var_terms[0].0.clone(), Expr::Var("t".to_string()));
        var_terms[0].1.substitute(&sub)
    };
    for (v, term) in &var_terms[1..] {
        let mut sub = BTreeMap::new();
        sub.insert(v.clone(), Expr::Var("t".to_string()));
        if term.substitute(&sub) != template_f {
            return None;
        }
    }

    // Find an additive equality assumption: either `sum(v_i) = S` (deg 1) or `sum(v_i^2) = S` (deg 2).
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut sum_linear = Poly::zero();
    let mut sum_sq = Poly::zero();
    for v in &problem.variables {
        sum_linear = sum_linear.add(&Poly::var(v), limits).ok()?;
        sum_sq = sum_sq
            .add(&Poly::var(v).pow(2, limits).ok()?, limits)
            .ok()?;
    }

    let mut matched_constraint: Option<(usize, u32, BigRational, BigRational)> = None;
    // (eq_step, power_deg 1 or 2, S > 0, eq_sign such that eq_poly = eq_sign * (sum(v^p) - S))
    for (eq_p, &eq_step) in &builder.eq_steps {
        for (p_deg, target_sum) in [(1u32, &sum_linear), (2u32, &sum_sq)] {
            if let Ok(diff_pos) = eq_p.sub(target_sum, limits)
                && let Some(c) = diff_pos.as_constant()
                && c.is_negative()
            {
                matched_constraint = Some((eq_step, p_deg, -c, BigRational::one()));
                break;
            }
            if let Ok(diff_neg) = eq_p.add(target_sum, limits)
                && let Some(c) = diff_neg.as_constant()
                && c.is_positive()
            {
                matched_constraint = Some((eq_step, p_deg, c, -BigRational::one()));
                break;
            }
        }
        if matched_constraint.is_some() {
            break;
        }
    }
    let (eq_step, p_deg, s_val, eq_sign) = matched_constraint?;

    // Determine univariate domain for `t` from problem assumptions.
    let all_pos = problem
        .variables
        .iter()
        .all(|v| builder.pos_steps.contains_key(&Poly::var(v)));
    let all_nonneg = problem
        .variables
        .iter()
        .all(|v| builder.nonneg_steps.contains_key(&Poly::var(v)));

    // Compute symmetric equality point `t0` where `n * t0^p_deg = S`.
    let n_rat = BigRational::from_integer(BigInt::from(n as i64));
    let t0_val: BigRational = if p_deg == 1 {
        &s_val / &n_rat
    } else {
        // Need rational sqrt(S / n).
        let ratio = &s_val / &n_rat;
        let rn = ratio.numer().sqrt();
        let rd = ratio.denom().sqrt();
        if &rn * &rn != *ratio.numer() || &rd * &rd != *ratio.denom() {
            return None;
        }
        BigRational::new(rn, rd)
    };
    let t0_f64 = t0_val.to_f64()?;
    if t0_f64 <= 0.0 && (all_pos || all_nonneg) {
        return None;
    }

    // Check that `n * f(t0) == const_val` (tight at symmetric point!).
    let mut t0_env = BTreeMap::new();
    t0_env.insert("t".to_string(), t0_f64);
    let f_t0 = template_f.eval_f64(&t0_env)?;
    let c_f64 = const_val.to_f64()?;
    if (f_t0 * (n as f64) - c_f64).abs() > 1e-6 {
        return None;
    }

    // Numerically estimate derivative at t0 with respect to `u = t^p_deg`!
    // f(t) >= f(t0) + slope * (t^p_deg - t0^p_deg)
    let h = 1e-6 * t0_f64.abs().max(1.0);
    let mut env_p = BTreeMap::new();
    env_p.insert("t".to_string(), t0_f64 + h);
    let mut env_m = BTreeMap::new();
    env_m.insert("t".to_string(), t0_f64 - h);
    let df_dt = (template_f.eval_f64(&env_p)? - template_f.eval_f64(&env_m)?) / (2.0 * h);
    let du_dt = if p_deg == 1 { 1.0 } else { 2.0 * t0_f64 };
    if du_dt.abs() < 1e-12 {
        return None;
    }
    let slope_f64 = df_dt / du_dt;
    let slope = snap_rational(slope_f64, 1000)?;

    // Exact intercept: `b = C/n - slope * (S/n)`, so `sum_i (slope * v_i^p + b) = slope * S + n * b = C`!
    let u0_rat = &s_val / &n_rat;
    let intercept = (&const_val / &n_rat) - (&slope * &u0_rat);

    // Quick f64 global sanity check of `f(t) >= slope * t^p_deg + intercept` on the univariate domain!
    for k in 1..=200 {
        let t_test = if all_pos || all_nonneg {
            (k as f64) * 0.05 * t0_f64.max(1.0)
        } else {
            ((k as f64) - 100.5) * 0.1
        };
        if all_pos && t_test <= 0.0 {
            continue;
        }
        let mut env = BTreeMap::new();
        env.insert("t".to_string(), t_test);
        let Some(fv) = template_f.eval_f64(&env) else {
            continue;
        };
        let u_val = if p_deg == 1 { t_test } else { t_test * t_test };
        let line_val = slope.to_f64()? * u_val + intercept.to_f64()?;
        if is_ge && fv < line_val - 1e-6 {
            return None;
        }
        if !is_ge && fv > line_val + 1e-6 {
            return None;
        }
    }

    // Build the 1-variable tangent inequality: `f(t) >= slope * t^p_deg + intercept` (or `<=`).
    let t_pow = if p_deg == 1 {
        Expr::Var("t".to_string())
    } else {
        Expr::mk_pow(Expr::Var("t".to_string()), Expr::int(2))
    };
    let line_t = Expr::mk_add(
        Expr::mk_mul(Expr::Num(slope.clone()), t_pow),
        Expr::Num(intercept.clone()),
    );
    let mut uni_assumps = Vec::new();
    if all_pos {
        uni_assumps.push(Relation {
            lhs: Expr::Var("t".to_string()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
    } else if all_nonneg {
        uni_assumps.push(Relation {
            lhs: Expr::Var("t".to_string()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
    }
    // Also add upper bound `t <= S` (for sum=S on nonneg) if helpful!
    let uni_op = if is_ge { RelOp::Ge } else { RelOp::Le };
    let uni_prob = Problem {
        variables: vec!["t".to_string()],
        assumptions: uni_assumps,
        goal: Relation {
            lhs: template_f.clone(),
            op: uni_op,
            rhs: line_t.clone(),
        },
    };

    // Prove the 1-variable inequality via pure-L0 SOS!
    let uni_cert = prove_inequality_sos(&uni_prob, 2, 10, 4, limits)?;
    // Must not use HomogUnit (univariate problem is inhomogeneous).
    if uni_cert.homogenization.is_some() {
        return None;
    }

    // Guard all denominators of the original multivariate goal.
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Now instantiate `uni_cert` `n` times (for each `v_i` in `var_terms`), lift radicals if any,
    // multiply each cleared numerator by the OTHER terms' denominators so they share the exact
    // common denominator of `sum_side`, sum via `AddNonNeg`, and finish with `PolyIdentity`!
    //
    // Wait: let's check denominator structure cleanly!
    // Suppose `template_f` is `N(t) / D(t)` (after radical lifting `r_i`).
    // Then `uni_cert` proves `sign * (N(t) - D(t) * line(t)) >= 0`, where `D(t) > 0`!
    // For variable `v_i`: let `Q_i = D(v_i) > 0`, and `P_i = sign * (N(v_i) - Q_i * line(v_i)) >= 0`.
    // Let `D_all = prod_j Q_j > 0`, and `M_i = prod_{j != i} Q_j > 0`.
    // Then `sum_i M_i * P_i = sign * (sum_i M_i * N(v_i) - D_all * sum_i line(v_i))`
    //                     = `sign * (cleared_num(sum_side) - D_all * C - D_all * slope * (sum(v_i^p) - S))`!
    // That matches `verify_proof`'s exact cleared-denominator goal polynomial in ONE `PolyIdentity`!

    let mut var_step_ids: Vec<usize> = Vec::with_capacity(n);
    let mut var_den_steps: Vec<(Poly, Option<usize>)> = Vec::with_capacity(n);

    // Map variable -> its assumption step (`v > 0` or `v >= 0`) in `builder`.
    let var_dom_step = |v: &str, b: &CertBuilder| -> Option<usize> {
        if all_pos {
            b.pos_steps.get(&Poly::var(v)).copied()
        } else if all_nonneg {
            b.nonneg_steps.get(&Poly::var(v)).copied()
        } else {
            None
        }
    };

    for (vi, (v, _)) in var_terms.iter().enumerate() {
        // Instantiate radical lifts of `uni_cert` with fresh names `__r_{vi}_{k}`.
        let mut sub_map = BTreeMap::new();
        sub_map.insert("t".to_string(), Expr::Var(v.clone()));
        let mut lift_offset = builder.radical_lifts.len();
        let mut rad_rename: BTreeMap<String, String> = BTreeMap::new();
        for (rk, lift) in uni_cert.radical_lifts.iter().enumerate() {
            let new_r = format!("__tr{vi}_{rk}");
            rad_rename.insert(lift.var.clone(), new_r.clone());
            sub_map.insert(lift.var.clone(), Expr::Var(new_r));
        }

        // Replay steps of `uni_cert` into `builder` with variable substitution `t -> v` and `r -> new_r`.
        let step_base = builder.steps.len();
        let mut step_remap: Vec<usize> = Vec::with_capacity(uni_cert.steps.len());

        // First push placeholder lifts? No — we must resolve `nonneg_step` after mapping!
        // Because `uni_cert.steps` are topologically ordered, we push lifts with mapped `nonneg_step`
        // right before we hit `RadicalNonNeg`/`RadicalEq`, or pre-register once we know the map.
        // Actually, `step_remap[old_id]` = `step_base + old_id` (1-to-1!) EXCEPT `Assume(0)` maps to `var_dom_step(v)`!
        // Let's track `step_remap` cleanly!
        let mut lift_registered: Vec<Option<usize>> = vec![None; uni_cert.radical_lifts.len()];

        for rule in &uni_cert.steps {
            let mapped_id = match rule {
                L0Rule::Assume(0) => var_dom_step(v, &builder)?,
                L0Rule::Assume(_) => return None,
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(a, b) => {
                    builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulNonNeg(a, b) => {
                    builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulPos(a, b) => {
                    builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b]))
                }
                L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|b| step_remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                        .collect(),
                }),
                L0Rule::InvertPos(a) => builder.push_step(L0Rule::InvertPos(step_remap[*a])),
                L0Rule::InvertNeg(a) => builder.push_step(L0Rule::InvertNeg(step_remap[*a])),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: step_remap[*product_step],
                    pos_factor_step: step_remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                L0Rule::RadicalNonNeg(ridx) => {
                    let new_lidx = if let Some(id) = lift_registered[*ridx] {
                        id
                    } else {
                        let old_lift = &uni_cert.radical_lifts[*ridx];
                        let id = lift_offset;
                        lift_offset += 1;
                        builder.radical_lifts.push(RadicalLift {
                            var: rad_rename[&old_lift.var].clone(),
                            radicand: old_lift.radicand.substitute(&sub_map),
                            nonneg_step: step_remap[old_lift.nonneg_step],
                        });
                        lift_registered[*ridx] = Some(id);
                        id
                    };
                    builder.push_step(L0Rule::RadicalNonNeg(new_lidx))
                }
                L0Rule::RadicalEq(ridx) => {
                    let new_lidx = if let Some(id) = lift_registered[*ridx] {
                        id
                    } else {
                        let old_lift = &uni_cert.radical_lifts[*ridx];
                        let id = lift_offset;
                        lift_offset += 1;
                        builder.radical_lifts.push(RadicalLift {
                            var: rad_rename[&old_lift.var].clone(),
                            radicand: old_lift.radicand.substitute(&sub_map),
                            nonneg_step: step_remap[old_lift.nonneg_step],
                        });
                        lift_registered[*ridx] = Some(id);
                        id
                    };
                    builder.push_step(L0Rule::RadicalEq(new_lidx))
                }
                L0Rule::HomogUnit => return None,
            };
            step_remap.push(mapped_id);
        }
        let _ = step_base;
        let concl_i = step_remap[uni_cert.conclusion];
        var_step_ids.push(concl_i);

        // Compute denominator polynomial of lifted `f(v_i)` and prove it is > 0 (if non-constant).
        let mut lifted_fi = template_f.substitute(&sub_map);
        for lift in &builder.radical_lifts {
            let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
            lifted_fi = lifted_fi.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        }
        let (_, den_i) = Poly::rational_from_expr(&lifted_fi, limits).ok()?;
        let den_step = if den_i == Poly::one() {
            None
        } else {
            Some(builder.prove_pos(&den_i.to_expr())?)
        };
        var_den_steps.push((den_i, den_step));
    }

    // Multiply each `P_i` by `prod_{j != i} D_j` so all terms share the common denominator `D_all = prod_j D_j`!
    let mut d_all = Poly::one();
    for (di, _) in &var_den_steps {
        d_all = d_all.mul(di, limits).ok()?;
    }

    let mut sum_step: Option<usize> = None;
    for (i, &init_step) in var_step_ids.iter().enumerate() {
        let mut term_step = init_step;
        for (j, (_, dj_step)) in var_den_steps.iter().enumerate() {
            if i != j
                && let Some(djs) = dj_step
            {
                term_step = builder.push_step(L0Rule::MulNonNeg(term_step, *djs));
            }
        }
        sum_step = Some(match sum_step {
            None => term_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_step)),
        });
    }
    let acc_step = sum_step?;

    // Compute the exact target polynomial of `problem.goal` (after radical lifts) and link via `PolyIdentity`!
    let mut goal_l = problem.goal.lhs.clone();
    let mut goal_r = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
        goal_l = goal_l.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        goal_r = goal_r.replace_subtree(&target, &Expr::Var(lift.var.clone()));
    }
    let (nl, dl) = Poly::rational_from_expr(&goal_l, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&goal_r, limits).ok()?;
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

    // Check constant scaling factor between `d_goal = dl * dr` and `d_all`
    // (e.g., if RHS is `3/2` parsed as `Div(3, 2)`, `d_goal = 2 * d_all`).
    let d_goal = dl.mul(&dr, limits).ok()?;
    let mut k_scale = BigRational::one();
    if d_goal != d_all
        && let (Some((m1, c1)), Some((m2, c2))) =
            (d_goal.terms().iter().next(), d_all.terms().iter().next())
        && m1 == m2
        && !c2.is_zero()
    {
        let ratio = c1 / c2;
        if ratio.is_positive() && d_all.scale(&ratio) == d_goal {
            k_scale = ratio;
        }
    }

    let scaled_acc = if k_scale.is_one() {
        acc_step
    } else {
        let c_step = builder.push_step(L0Rule::ConstPos(k_scale.clone()));
        builder.push_step(L0Rule::MulNonNeg(c_step, acc_step))
    };

    // Ideal multiplier for `eq_poly = eq_sign * (sum(v^p) - S)`:
    let scale_factor = if is_ge {
        slope.clone() * eq_sign.clone() * k_scale
    } else {
        -slope.clone() * eq_sign.clone() * k_scale
    };
    let h_poly = d_all.scale(&scale_factor);
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target_poly.to_expr(),
        base: Some(scaled_acc),
        ideal_terms: vec![(h_poly.to_expr(), eq_step)],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }

    None
}
