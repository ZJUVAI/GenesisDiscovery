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

/// Split an `Add` expression into additive terms (unwrapping `(1) * (...)` wrappers).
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

/// Check if `problem` has an additive constraint `sum(v_i) = S` or `sum(v_i^2) = S` (S > 0 rational)
/// and `goal` is `sum_i f(v_i) >= C` (or `<= C`) where each `f(v_i)` depends ONLY on `v_i`!
pub fn prove_via_tangent_line(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    // Determine whether goal is `sum f(v_i) >= C` (lower bound) or `sum f(v_i) <= C` (upper bound).
    let (sum_side, const_val, is_ge) = {
        let empty = BTreeMap::new();
        if let Ok(r_c) = problem.goal.rhs.eval_rational(&empty) {
            (
                &problem.goal.lhs,
                r_c,
                matches!(problem.goal.op, RelOp::Ge | RelOp::Gt),
            )
        } else if let Ok(l_c) = problem.goal.lhs.eval_rational(&empty) {
            (
                &problem.goal.rhs,
                l_c,
                matches!(problem.goal.op, RelOp::Le | RelOp::Lt),
            )
        } else {
            return prove_via_e2_tangent_line(problem, limits);
        }
    };

    // Split `sum_side` into univariate terms and group them by their unique variable `v`
    // (handles both `sum_i f(v_i)` and multi-term separable sums like `sum_i (sqrt(v_i) + c*v_i^2)`).
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() < n {
        return None;
    }

    let mut grouped: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    for term in &raw_terms {
        let fvs = term.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.into_iter().next()?;
        if !problem.variables.contains(&v) {
            return None;
        }
        grouped.entry(v).or_default().push(term.clone());
    }
    if grouped.len() != n {
        return None;
    }
    let var_terms: Vec<(String, Expr)> = problem
        .variables
        .iter()
        .map(|v| {
            let e = grouped.remove(v)?.into_iter().reduce(Expr::mk_add)?;
            Some((v.clone(), e))
        })
        .collect::<Option<Vec<_>>>()?;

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

    // Build candidate lines `(slope, intercept, slack)`:
    // 1. Tangent line at interior symmetric point `t0 = (S / n)^(1/p_deg)`.
    // 2. Boundary secant line connecting `t = 0` and `t_max = S^(1/p_deg)` (for boundary-tight
    //    separable inequalities like `a^2+b^2+c^2+d^2 = 4 |- a^3+b^3+c^3+d^3 <= 8`!).
    let mut line_cands: Vec<(BigRational, BigRational, BigRational)> = Vec::new();
    let mut t0_env = BTreeMap::new();
    t0_env.insert("t".to_string(), t0_f64);
    if let Some(f_t0_f64) = template_f.eval_f64(&t0_env) {
        let mut t0_rat_env = BTreeMap::new();
        t0_rat_env.insert("t".to_string(), t0_val.clone());
        if let Some(f_t0_rat) = template_f
            .eval_rational(&t0_rat_env)
            .ok()
            .or_else(|| snap_rational(f_t0_f64, 1000))
        {
            let n_f_t0 = &f_t0_rat * &n_rat;
            let slack = if is_ge {
                &n_f_t0 - &const_val
            } else {
                &const_val - &n_f_t0
            };
            if !slack.is_negative() && !(is_strict && slack.is_zero()) {
                let h = 1e-6 * t0_f64.abs().max(1.0);
                let mut env_p = BTreeMap::new();
                env_p.insert("t".to_string(), t0_f64 + h);
                let mut env_m = BTreeMap::new();
                env_m.insert("t".to_string(), t0_f64 - h);
                if let (Some(fp), Some(fm)) =
                    (template_f.eval_f64(&env_p), template_f.eval_f64(&env_m))
                {
                    let df_dt = (fp - fm) / (2.0 * h);
                    let du_dt = if p_deg == 1 { 1.0 } else { 2.0 * t0_f64 };
                    if du_dt.abs() >= 1e-12
                        && let Some(slope) = snap_rational(df_dt / du_dt, 1000)
                    {
                        let u0_rat = &s_val / &n_rat;
                        let intercept = &f_t0_rat - (&slope * &u0_rat);
                        line_cands.push((slope, intercept, slack));
                    }
                }
            }
        }
    }

    // Candidate 2: Secant line from `t = 0` to `t_max = S^(1/p_deg)` (works for `p_deg == 2` even on
    // unconstrained reals `[-sqrt(S), sqrt(S)]`, e.g. `a^2+b^2+c^2+d^2=4 |- a^3+b^3+c^3+d^3 <= 8`!).
    if all_pos || all_nonneg || p_deg == 2 {
        let tmax_opt = if p_deg == 1 {
            Some(s_val.clone())
        } else if s_val.is_positive() {
            let rn = s_val.numer().sqrt();
            let rd = s_val.denom().sqrt();
            if &rn * &rn == *s_val.numer() && &rd * &rd == *s_val.denom() {
                Some(BigRational::new(rn, rd))
            } else {
                None
            }
        } else {
            None
        };
        if let Some(tmax) = tmax_opt {
            let mut e0 = BTreeMap::new();
            e0.insert("t".to_string(), BigRational::zero());
            let mut em = BTreeMap::new();
            em.insert("t".to_string(), tmax);
            if let (Ok(f0), Ok(fm)) = (template_f.eval_rational(&e0), template_f.eval_rational(&em))
            {
                let slope = (&fm - &f0) / &s_val;
                let intercept = f0.clone();
                let sum_line = &fm + &f0 * BigRational::from_integer(BigInt::from((n - 1) as i64));
                let slack = if is_ge {
                    &sum_line - &const_val
                } else {
                    &const_val - &sum_line
                };
                if !slack.is_negative() && !(is_strict && slack.is_zero()) {
                    line_cands.push((slope, intercept, slack));
                }
            }
        }
    }

    // Pick the first candidate line that passes global f64 sanity check on the implied domain!
    let s_f64 = s_val.to_f64()?;
    let has_upper_bound = (p_deg == 1 && (all_pos || all_nonneg)) || p_deg == 2;
    let (dom_lo, dom_hi) = if p_deg == 2 {
        let r = s_f64.sqrt();
        if all_pos || all_nonneg {
            (0.0, r)
        } else {
            (-r, r)
        }
    } else if all_pos || all_nonneg {
        (0.0, s_f64)
    } else {
        (-10.0, 10.0)
    };
    let (slope, intercept, slack) = line_cands.into_iter().find(|(sl, ic, _)| {
        let (Some(sl_f), Some(ic_f)) = (sl.to_f64(), ic.to_f64()) else {
            return false;
        };
        for k in 1..=200 {
            let frac = (k as f64) / 201.0;
            let t_test = dom_lo + frac * (dom_hi - dom_lo);
            if all_pos && t_test <= 0.0 {
                continue;
            }
            let mut env = BTreeMap::new();
            env.insert("t".to_string(), t_test);
            let Some(fv) = template_f.eval_f64(&env) else {
                continue;
            };
            let u_val = if p_deg == 1 { t_test } else { t_test * t_test };
            let line_v = sl_f * u_val + ic_f;
            if is_ge && fv < line_v - 1e-6 {
                return false;
            }
            if !is_ge && fv > line_v + 1e-6 {
                return false;
            }
        }
        true
    })?;

    // Build the 1-variable tangent inequality: `f(t) >= slope * t^p_deg + intercept` (or `<=`).
    let t_pow = if p_deg == 1 {
        Expr::Var("t".to_string())
    } else {
        Expr::mk_pow(Expr::Var("t".to_string()), Expr::int(2))
    };
    let line_t = Expr::mk_add(
        Expr::mk_mul(Expr::Num(slope.clone()), t_pow.clone()),
        Expr::Num(intercept.clone()),
    );
    let mut uni_assumps = Vec::new();
    let mut dom_assump_idx: Option<usize> = None;
    let mut upper_assump_idx: Option<usize> = None;
    if all_pos {
        dom_assump_idx = Some(uni_assumps.len());
        uni_assumps.push(Relation {
            lhs: Expr::Var("t".to_string()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
    } else if all_nonneg {
        dom_assump_idx = Some(uni_assumps.len());
        uni_assumps.push(Relation {
            lhs: Expr::Var("t".to_string()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
    }
    if has_upper_bound {
        upper_assump_idx = Some(uni_assumps.len());
        uni_assumps.push(Relation {
            lhs: Expr::Num(s_val.clone()),
            op: RelOp::Ge,
            rhs: t_pow,
        });
    }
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

    // Guard any denominators on the constant side (sum_side denominators are inherited from `uni_cert`).
    let const_side = if std::ptr::eq(sum_side, &problem.goal.lhs) {
        &problem.goal.rhs
    } else {
        &problem.goal.lhs
    };
    if !builder.guard_all_denominators(const_side) {
        return None;
    }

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

    // Pre-derive `S - v_i^p_deg >= 0` in L0 for each variable when `upper_assump_idx.is_some()`.
    let mut upper_bound_steps: BTreeMap<String, usize> = BTreeMap::new();
    if upper_assump_idx.is_some() {
        for (vi, (v, _)) in var_terms.iter().enumerate() {
            let mut others_acc: Option<usize> = None;
            for (vj, (ov, _)) in var_terms.iter().enumerate() {
                if vi == vj {
                    continue;
                }
                let o_step = if p_deg == 2 {
                    builder.push_step(L0Rule::SquareNonNeg(Expr::Var(ov.clone())))
                } else {
                    var_dom_step(ov, &builder)?
                };
                others_acc = Some(match others_acc {
                    None => o_step,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, o_step)),
                });
            }
            let base_others = others_acc?;
            let v_pow = if p_deg == 1 {
                Expr::Var(v.clone())
            } else {
                Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2))
            };
            let ub_target = Expr::mk_sub(Expr::Num(s_val.clone()), v_pow);
            let ub_step = builder.push_step(L0Rule::PolyIdentity {
                target: ub_target,
                base: Some(base_others),
                ideal_terms: vec![(Expr::Num(-eq_sign.clone()), eq_step)],
            });
            upper_bound_steps.insert(v.clone(), ub_step);
        }
    }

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
        let mut step_remap: Vec<usize> = Vec::with_capacity(uni_cert.steps.len());
        let mut lift_registered: Vec<Option<usize>> = vec![None; uni_cert.radical_lifts.len()];

        for rule in &uni_cert.steps {
            let mapped_id = match rule {
                L0Rule::Assume(idx) => {
                    if Some(*idx) == dom_assump_idx {
                        var_dom_step(v, &builder)?
                    } else if Some(*idx) == upper_assump_idx {
                        *upper_bound_steps.get(v)?
                    } else {
                        return None;
                    }
                }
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
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg,
                    rhs_nonneg,
                    sq_diff,
                } => builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: step_remap[*lhs_nonneg],
                    rhs_nonneg: step_remap[*rhs_nonneg],
                    sq_diff: step_remap[*sq_diff],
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
                            degree: old_lift.degree,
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
                            degree: old_lift.degree,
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
        let concl_i = step_remap[uni_cert.conclusion];
        var_step_ids.push(concl_i);

        // Inherit mapped denominator guards from `uni_cert` into `builder`!
        let mut mapped_den_guard: Option<usize> = None;
        for (g_expr, g_step) in &uni_cert.denom_guards {
            let mapped_e = g_expr.substitute(&sub_map);
            let mapped_s = step_remap[*g_step];
            builder.denom_guards.push((mapped_e.clone(), mapped_s));
            if let Ok(gp) = Poly::from_expr(&mapped_e, limits) {
                builder.pos_steps.insert(gp, mapped_s);
            }
            mapped_den_guard = Some(mapped_s);
        }

        // Compute denominator polynomial of lifted `f(v_i)` and prove it is > 0 (if non-constant).
        let mut lifted_fi = template_f.substitute(&sub_map);
        for lift in &builder.radical_lifts {
            let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
            lifted_fi = lifted_fi.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        }
        let (_, den_i) = Poly::rational_from_expr(&lifted_fi, limits).ok()?;
        let den_step = if den_i == Poly::one() {
            None
        } else if let Some(&s) = builder.pos_steps.get(&den_i) {
            Some(s)
        } else if let Some(s) = builder.prove_pos(&den_i.to_expr()) {
            Some(s)
        } else {
            mapped_den_guard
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

    let mut scaled_acc = if k_scale.is_one() {
        acc_step
    } else {
        let c_step = builder.push_step(L0Rule::ConstPos(k_scale.clone()));
        builder.push_step(L0Rule::MulNonNeg(c_step, acc_step))
    };

    // If `slack > 0`, add `k_scale * slack * D_all > 0` via `MulPos` + `AddNonNeg`
    // (which also upgrades `scaled_acc` to strict `Gt` for `<` / `>` goals!).
    if slack.is_positive() {
        let mut d_all_pos: Option<usize> = None;
        for (_, d_step) in &var_den_steps {
            if let Some(ds) = d_step {
                d_all_pos = Some(match d_all_pos {
                    None => *ds,
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, *ds)),
                });
            }
        }
        let slack_pos = builder.push_step(L0Rule::ConstPos(&k_scale * &slack));
        let slack_term = match d_all_pos {
            None => slack_pos,
            Some(dp) => builder.push_step(L0Rule::MulPos(slack_pos, dp)),
        };
        scaled_acc = builder.push_step(L0Rule::AddNonNeg(scaled_acc, slack_term));
    }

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

/// Separable `e_2 = (S^2 - sum x_i^2) / 2` rewrite under `sum x_i = S`:
/// Handles inequalities of the form `sum_i f(x_i) >= c * e_2 + C_0` (or `<=`),
/// such as `x+y+z = 3 |- sqrt(x)+sqrt(y)+sqrt(z) >= xy+yz+zx`, by rewriting into
/// `sum_i (f(x_i) + (c/2) * x_i^2) >= C_0 + (c/2) * S^2`, proving via `prove_via_tangent_line`,
/// and linking back via exact `PolyIdentity` modulo `sum x_i - S = 0`.
fn prove_via_e2_tangent_line(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    // Build `sum_linear = sum v_i` and `e2 = sum_{i<j} v_i * v_j`.
    let mut sum_linear = Poly::zero();
    for v in &problem.variables {
        sum_linear = sum_linear.add(&Poly::var(v), limits).ok()?;
    }
    let mut e2_poly = Poly::zero();
    for i in 0..n {
        for j in (i + 1)..n {
            let pair = Poly::var(&problem.variables[i])
                .mul(&Poly::var(&problem.variables[j]), limits)
                .ok()?;
            e2_poly = e2_poly.add(&pair, limits).ok()?;
        }
    }

    // Find `sum v_i = S` (`S > 0` rational) in assumptions.
    let mut tmp_builder = CertBuilder::new(limits);
    tmp_builder.seed_assumptions(problem);
    let mut matched_sum: Option<(usize, BigRational, BigRational)> = None;
    for (eq_p, &eq_step) in &tmp_builder.eq_steps {
        if let Ok(diff_pos) = eq_p.sub(&sum_linear, limits)
            && let Some(c) = diff_pos.as_constant()
            && c.is_negative()
        {
            matched_sum = Some((eq_step, -c, BigRational::one()));
            break;
        }
        if let Ok(diff_neg) = eq_p.add(&sum_linear, limits)
            && let Some(c) = diff_neg.as_constant()
            && c.is_positive()
        {
            matched_sum = Some((eq_step, c, -BigRational::one()));
            break;
        }
    }
    let (eq_step, s_val, eq_sign) = matched_sum?;

    // Check if one side is `c * e_2 + C_0` (`c != 0`) and the other side is a sum of `n` univariate terms.
    let detect_c_e2 = |e: &Expr| -> Option<(BigRational, BigRational)> {
        if e.has_radicals() || !e.denominators().is_empty() {
            return None;
        }
        let p = Poly::from_expr(e, limits).ok()?;
        let c0 = p
            .terms()
            .iter()
            .find(|(m, _)| m.degree() == 0)
            .map(|(_, v)| v.clone())
            .unwrap_or_else(BigRational::zero);
        let p_no_const = p.sub(&Poly::constant(c0.clone()), limits).ok()?;
        let (m0, v0) = p_no_const.terms().iter().next()?;
        let e2_coeff = e2_poly.terms().get(m0)?;
        let c = v0 / e2_coeff;
        if c.is_zero() || e2_poly.scale(&c) != p_no_const {
            return None;
        }
        Some((c, c0))
    };

    let (sum_side, c_e2, c0, is_ge) = if let Some((c, c0)) = detect_c_e2(&problem.goal.rhs) {
        (
            &problem.goal.lhs,
            c,
            c0,
            matches!(problem.goal.op, RelOp::Ge | RelOp::Gt),
        )
    } else if let Some((c, c0)) = detect_c_e2(&problem.goal.lhs) {
        (
            &problem.goal.rhs,
            c,
            c0,
            matches!(problem.goal.op, RelOp::Le | RelOp::Lt),
        )
    } else {
        return None;
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() != n {
        return None;
    }

    let half_c = &c_e2 / BigRational::from_integer(BigInt::from(2));
    let mut new_terms = Vec::with_capacity(n);
    for t in &raw_terms {
        let fvs = t.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.into_iter().next()?;
        if !problem.variables.contains(&v) {
            return None;
        }
        let quad = Expr::mk_mul(
            Expr::Num(half_c.clone()),
            Expr::mk_pow(Expr::Var(v), Expr::int(2)),
        );
        new_terms.push(Expr::mk_add(t.clone(), quad));
    }
    let sep_lhs = new_terms.into_iter().reduce(Expr::mk_add)?;
    let sep_const = &c0 + &half_c * &s_val * &s_val;
    let sep_op = match (problem.goal.op, is_ge) {
        (RelOp::Ge | RelOp::Le, true) => RelOp::Ge,
        (RelOp::Gt | RelOp::Lt, true) => RelOp::Gt,
        (RelOp::Ge | RelOp::Le, false) => RelOp::Le,
        (RelOp::Gt | RelOp::Lt, false) => RelOp::Lt,
        _ => return None,
    };
    let sep_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: sep_lhs,
            op: sep_op,
            rhs: Expr::Num(sep_const),
        },
    };
    let mut cert = prove_via_tangent_line(&sep_prob, limits)?;

    // Recompute exact cleared polynomials for `sep_prob` and `problem` after `cert.radical_lifts`!
    let lift_expr = |e: &Expr| -> Expr {
        let mut out = e.clone();
        for lift in &cert.radical_lifts {
            let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
            out = out.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        }
        out
    };
    let (_, sdl) = Poly::rational_from_expr(&lift_expr(&sep_prob.goal.lhs), limits).ok()?;
    let (_, sdr) = Poly::rational_from_expr(&lift_expr(&sep_prob.goal.rhs), limits).ok()?;
    let sep_d = sdl.mul(&sdr, limits).ok()?;
    let (pnl, pdl) = Poly::rational_from_expr(&lift_expr(&problem.goal.lhs), limits).ok()?;
    let (pnr, pdr) = Poly::rational_from_expr(&lift_expr(&problem.goal.rhs), limits).ok()?;
    let prob_d = pdl.mul(&pdr, limits).ok()?;
    let prob_raw = pnl
        .mul(&pdr, limits)
        .ok()?
        .sub(&pnr.mul(&pdl, limits).ok()?, limits)
        .ok()?;
    let prob_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => prob_raw,
        RelOp::Le | RelOp::Lt => prob_raw.neg(),
        _ => return None,
    };

    // Ratio `prob_d / sep_d` is a positive rational constant!
    let (m1, c1) = prob_d.terms().iter().next()?;
    let (m2, c2) = sep_d.terms().iter().next()?;
    if m1 != m2 || c2.is_zero() {
        return None;
    }
    let scale = c1 / c2;
    if !scale.is_positive() || sep_d.scale(&scale) != prob_d {
        return None;
    }

    let base_step = if scale.is_one() {
        cert.conclusion
    } else {
        let c_step = cert.steps.len();
        cert.steps.push(L0Rule::ConstPos(scale.clone()));
        let mul_step = cert.steps.len();
        cert.steps.push(L0Rule::MulNonNeg(c_step, cert.conclusion));
        mul_step
    };

    // `prob_target - scale * sep_target == +/- prob_d * (c/2) * (sum v + S) * (sum v - S)`!
    let sum_plus_s = sum_linear.add(&Poly::constant(s_val), limits).ok()?;
    let sign_factor = if is_ge {
        -&half_c * &eq_sign
    } else {
        &half_c * &eq_sign
    };
    let h_e2 = prob_d.mul(&sum_plus_s, limits).ok()?.scale(&sign_factor);
    let final_step = cert.steps.len();
    cert.steps.push(L0Rule::PolyIdentity {
        target: prob_target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![(h_e2.to_expr(), eq_step)],
    });
    cert.conclusion = final_step;

    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
