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
    let Some((eq_step, p_deg, s_val, eq_sign)) = matched_constraint else {
        if n == 4 {
            return prove_via_prod_one_pairwise(
                problem,
                &template_f,
                &const_val,
                is_ge,
                is_strict,
                limits,
            );
        }
        return None;
    };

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

/// Pure-L0 4-variable `a*b*c*d = 1` pairwise decomposition:
/// For symmetric separable sums `f(a) + f(b) + f(c) + f(d) >= C` (or `<= C`) under `a*b*c*d = 1`,
/// proves the 2-variable lemma `f(u) + f(v) >= C / (1 + u*v)` (or `<=`) via pure-L0 SOS,
/// instantiates for `(a, b)` and `(c, d)`, sums them, cancels `C/(1+ab) + C/(1+cd) - C = C*(1 - abcd)/((1+ab)(1+cd))`
/// via `PolyIdentity`, and divides out `(1+ab)*(1+cd) > 0` via `DivPosFactor`!
fn prove_via_prod_one_pairwise(
    problem: &Problem,
    template_f: &Expr,
    const_val: &BigRational,
    is_ge: bool,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if is_strict || template_f.has_radicals() || !const_val.is_positive() {
        return None;
    }
    let vars = &problem.variables;
    if vars.len() != 4 {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut var_pos = Vec::with_capacity(4);
    let mut prod_p = Poly::one();
    for v in vars {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
        prod_p = prod_p.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_p.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_p, limits).ok()?;
    let (eq_step, eq_sign) = if let Some(&s) = builder.eq_steps.get(&eq_p_pos) {
        (s, BigRational::one())
    } else if let Some(&s) = builder.eq_steps.get(&eq_p_neg) {
        (s, -BigRational::one())
    } else {
        return None;
    };

    // Build 2-variable lemma: `u > 0, v > 0 |- f(u) + f(v) >= C / (1 + u*v)` (or `<=`).
    let mut sub_u = BTreeMap::new();
    sub_u.insert("t".to_string(), Expr::Var("u".to_string()));
    let mut sub_v = BTreeMap::new();
    sub_v.insert("t".to_string(), Expr::Var("v".to_string()));
    let fu = template_f.substitute(&sub_u);
    let fv = template_f.substitute(&sub_v);
    let pair_lhs = Expr::mk_add(fu, fv);
    let pair_rhs = Expr::mk_div(
        Expr::Num(const_val.clone()),
        Expr::mk_add(
            Expr::int(1),
            Expr::mk_mul(Expr::Var("u".to_string()), Expr::Var("v".to_string())),
        ),
    );
    let pair_prob = Problem {
        variables: vec!["u".to_string(), "v".to_string()],
        assumptions: vec![
            Relation {
                lhs: Expr::Var("u".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
            Relation {
                lhs: Expr::Var("v".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
        ],
        goal: Relation {
            lhs: pair_lhs,
            op: if is_ge { RelOp::Ge } else { RelOp::Le },
            rhs: pair_rhs,
        },
    };
    let pair_cert = prove_inequality_sos(&pair_prob, 2, 8, 2, limits)?;
    if pair_cert.homogenization.is_some()
        || !pair_cert.radical_lifts.is_empty()
        || pair_cert.case_split.is_some()
    {
        return None;
    }

    // Splice `pair_cert` for `(vars[0], vars[1])` and `(vars[2], vars[3])`!
    let mut pair_concls = Vec::with_capacity(2);
    let mut pair_dens = Vec::with_capacity(2);
    let mut pair_den_steps = Vec::with_capacity(2);
    for (idx_a, idx_b) in [(0usize, 1usize), (2usize, 3usize)] {
        let mut sub_map = BTreeMap::new();
        sub_map.insert("u".to_string(), Expr::Var(vars[idx_a].clone()));
        sub_map.insert("v".to_string(), Expr::Var(vars[idx_b].clone()));
        let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
        for rule in &pair_cert.steps {
            let new_id = match rule {
                L0Rule::Assume(0) => var_pos[idx_a],
                L0Rule::Assume(1) => var_pos[idx_b],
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
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg,
                    rhs_nonneg,
                    sq_diff,
                } => builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: step_remap[*lhs_nonneg],
                    rhs_nonneg: step_remap[*rhs_nonneg],
                    sq_diff: step_remap[*sq_diff],
                }),
                L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => return None,
            };
            step_remap.push(new_id);
        }
        pair_concls.push(step_remap[pair_cert.conclusion]);

        let lhs_sub = pair_prob.goal.lhs.substitute(&sub_map);
        let rhs_sub = pair_prob.goal.rhs.substitute(&sub_map);
        let (_, dl) = Poly::rational_from_expr(&lhs_sub, limits).ok()?;
        let (_, dr) = Poly::rational_from_expr(&rhs_sub, limits).ok()?;
        let dp = dl.mul(&dr, limits).ok()?;
        let dp_step = builder.prove_pos(&dp.to_expr())?;
        pair_dens.push(dp);
        pair_den_steps.push(dp_step);
    }

    // Cross-multiply and sum: `pair_dens[1] * pair_concls[0] + pair_dens[0] * pair_concls[1] >= 0`!
    let t0 = builder.push_step(L0Rule::MulNonNeg(pair_concls[0], pair_den_steps[1]));
    let t1 = builder.push_step(L0Rule::MulNonNeg(pair_concls[1], pair_den_steps[0]));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(t0, t1));

    // Compute exact goal polynomial `target_poly` and common factor `M = (1+ab)*(1+cd) > 0`!
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    let one_ab = Poly::one()
        .add(
            &Poly::var(&vars[0]).mul(&Poly::var(&vars[1]), limits).ok()?,
            limits,
        )
        .ok()?;
    let one_cd = Poly::one()
        .add(
            &Poly::var(&vars[2]).mul(&Poly::var(&vars[3]), limits).ok()?,
            limits,
        )
        .ok()?;
    let factor_m = one_ab.mul(&one_cd, limits).ok()?;
    let factor_m_pos = builder.prove_pos(&factor_m.to_expr())?;

    // Determine exact constant scaling `k_scale` between `pair_dens[0]*pair_dens[1]` and `gld*grd*factor_m`!
    let d_pair_prod = pair_dens[0].mul(&pair_dens[1], limits).ok()?;
    let d_goal_m = gld.mul(&grd, limits).ok()?.mul(&factor_m, limits).ok()?;
    let (m1, c1) = d_pair_prod.terms().iter().next()?;
    let (m2, c2) = d_goal_m.terms().iter().next()?;
    if m1 != m2 || c2.is_zero() {
        return None;
    }
    let ratio = c1 / c2;
    if !ratio.is_positive() || d_goal_m.scale(&ratio) != d_pair_prod {
        return None;
    }

    // Ideal multiplier for `eq_poly = eq_sign * (abcd - 1)`:
    // `sum_step` has `ratio * gld * grd * ( (1+ab)*(1+cd)*(sum f) - C*(2 + ab + cd) )`
    // `ratio * factor_m * target_poly` has `ratio * gld * grd * ( (1+ab)*(1+cd)*(sum f) - C*(1+ab)*(1+cd) )`
    // Difference = `+/- ratio * gld * grd * C * (1 - abcd)`!
    let ideal_coeff_scale = if is_ge {
        -&ratio * const_val * &eq_sign
    } else {
        &ratio * const_val * &eq_sign
    };
    let h_poly = gld.mul(&grd, limits).ok()?.scale(&ideal_coeff_scale);
    let scaled_target = factor_m.mul(&target_poly, limits).ok()?.scale(&ratio);
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: scaled_target.to_expr(),
        base: Some(sum_step),
        ideal_terms: vec![(h_poly.to_expr(), eq_step)],
    });
    let div_pos = if ratio.is_one() {
        factor_m_pos
    } else {
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        builder.push_step(L0Rule::MulPos(r_pos, factor_m_pos))
    };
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

/// Pure-L0 Cyclic Telescoping Tangent Engine:
/// For homogeneous cyclic sums `sum_{i=0}^{n-1} f(v_i, v_{(i+1)%n}) >= sum_{i=0}^{n-1} h(v_i, v_{(i+1)%n})`
/// (where `h` may depend on `v_i` alone or `(v_i, v_{(i+1)%n})`, e.g., `sum a^3/b^2 >= sum a^2/b`
/// or `sum a^4/b^3 >= sum a`), discovers the exact rational telescoping slope `c` such that
/// `g(u, v) = f(u, v) - h(u, v) >= c * (u^d - v^d)`, proves this tiny 2-variable inequality
/// via pure-L0 SOS, instantiates cyclically, sums, and cancels `sum c*(v_i^d - v_{i+1}^d) == 0`
/// via `PolyIdentity`!
pub fn prove_via_cyclic_telescoping(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let vars = &problem.variables;
    let n = vars.len();
    if !(3..=6).contains(&n) {
        return None;
    }

    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Flatten additions, distributing constant scalar factors `c * (A + B + ...)` -> `c*A, c*B, ...`.
    fn flatten_add_const_dist(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                flatten_add_const_dist(a, out);
                flatten_add_const_dist(b, out);
            }
            Expr::Mul(a, b) if a.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(b, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_mul((**a).clone(), t));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            Expr::Mul(a, b) if b.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(a, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_mul(t, (**b).clone()));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            Expr::Div(a, b) if b.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(a, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_div(t, (**b).clone()));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            other => out.push(other.clone()),
        }
    }

    let mut ge_terms = Vec::new();
    let mut le_terms = Vec::new();
    flatten_add_const_dist(ge_side, &mut ge_terms);
    flatten_add_const_dist(le_side, &mut le_terms);
    if ge_terms.len() != n || le_terms.len() != n {
        return None;
    }

    // Match cyclic pairs `(vars[i], vars[(i+1)%n])` to terms in `ge_terms` and `le_terms`.
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos = Vec::with_capacity(n);
    for v in vars {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    // Build cyclic templates: try both forward `(v_i, v_{i+1})` and backward `(v_i, v_{i-1})` orderings.
    for step_dir in [1usize, n - 1] {
        let mut pair_ge: Vec<Expr> = Vec::with_capacity(n);
        let mut pair_le: Vec<Expr> = Vec::with_capacity(n);
        let mut ok_match = true;
        let mut used_ge = vec![false; n];
        let mut used_le = vec![false; n];

        for i in 0..n {
            let vi = &vars[i];
            let vj = &vars[(i + step_dir) % n];
            let mut pair_set = std::collections::BTreeSet::new();
            pair_set.insert(vi.clone());
            pair_set.insert(vj.clone());

            let found_ge = ge_terms
                .iter()
                .enumerate()
                .find(|&(idx, t)| !used_ge[idx] && t.free_vars() == pair_set);
            let Some((gi, gt)) = found_ge else {
                ok_match = false;
                break;
            };
            used_ge[gi] = true;
            pair_ge.push(gt.clone());

            let found_le = le_terms.iter().enumerate().find(|&(idx, t)| {
                if used_le[idx] {
                    return false;
                }
                let fvs = t.free_vars();
                fvs == pair_set || (fvs.len() == 1 && fvs.contains(vi))
            });
            let Some((li, lt)) = found_le else {
                ok_match = false;
                break;
            };
            used_le[li] = true;
            pair_le.push(lt.clone());
        }
        if !ok_match {
            continue;
        }

        // Verify all `n` pairs share the exact same 2-variable template `g(u, v) = ge_i - le_i`!
        let to_uv = |e: &Expr, vi: &str, vj: &str| -> Expr {
            let mut sub = BTreeMap::new();
            sub.insert(vi.to_string(), Expr::Var("u".to_string()));
            sub.insert(vj.to_string(), Expr::Var("v".to_string()));
            e.substitute(&sub)
        };
        let tmpl_ge = to_uv(&pair_ge[0], &vars[0], &vars[step_dir % n]);
        let tmpl_le = to_uv(&pair_le[0], &vars[0], &vars[step_dir % n]);
        let mut all_same = true;
        for i in 1..n {
            let vi = &vars[i];
            let vj = &vars[(i + step_dir) % n];
            if to_uv(&pair_ge[i], vi, vj) != tmpl_ge || to_uv(&pair_le[i], vi, vj) != tmpl_le {
                all_same = false;
                break;
            }
        }
        if !all_same {
            continue;
        }

        let g_expr = Expr::mk_sub(tmpl_ge, tmpl_le);
        let (gn, gd) = match Poly::rational_from_expr(&g_expr, limits) {
            Ok(p) => p,
            Err(_) => continue,
        };
        let (Some(dn), Some(dd)) = (gn.is_homogeneous(), gd.is_homogeneous()) else {
            continue;
        };
        if dn <= dd || dn - dd > 3 {
            continue;
        }
        let d_hom = dn - dd;

        // Check `g(1, 1) == 0` and estimate telescoping slope `c = (dg/du)(1, 1) / d_hom`.
        let mut env11 = BTreeMap::new();
        env11.insert("u".to_string(), BigRational::one());
        env11.insert("v".to_string(), BigRational::one());
        if g_expr.eval_rational(&env11).ok() != Some(BigRational::zero()) {
            continue;
        }

        let h = 1e-6;
        let mut ep = BTreeMap::new();
        ep.insert("u".to_string(), 1.0 + h);
        ep.insert("v".to_string(), 1.0);
        let mut em = BTreeMap::new();
        em.insert("u".to_string(), 1.0 - h);
        em.insert("v".to_string(), 1.0);
        let (Some(gp), Some(gm)) = (g_expr.eval_f64(&ep), g_expr.eval_f64(&em)) else {
            continue;
        };
        let dg_du = (gp - gm) / (2.0 * h);
        let Some(slope) = snap_rational(dg_du / (d_hom as f64), 100) else {
            continue;
        };

        // Build 2-variable problem: `u > 0, v > 0 |- g(u, v) >= slope * (u^d - v^d)`.
        let tele_uv = Expr::mk_mul(
            Expr::Num(slope.clone()),
            Expr::mk_sub(
                Expr::mk_pow(Expr::Var("u".to_string()), Expr::int(d_hom as i64)),
                Expr::mk_pow(Expr::Var("v".to_string()), Expr::int(d_hom as i64)),
            ),
        );
        let pair_prob = Problem {
            variables: vec!["u".to_string(), "v".to_string()],
            assumptions: vec![
                Relation {
                    lhs: Expr::Var("u".to_string()),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
                Relation {
                    lhs: Expr::Var("v".to_string()),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            ],
            goal: Relation {
                lhs: g_expr.clone(),
                op: RelOp::Ge,
                rhs: tele_uv.clone(),
            },
        };
        let Some(pair_cert) = prove_inequality_sos(&pair_prob, 2, 10, 2, limits) else {
            continue;
        };
        if pair_cert.homogenization.is_some()
            || !pair_cert.radical_lifts.is_empty()
            || pair_cert.case_split.is_some()
        {
            continue;
        }

        // Guard denominators of `problem.goal` and instantiate `pair_cert` cyclically!
        let mut cert_builder = CertBuilder::new(limits);
        cert_builder.seed_assumptions(problem);
        if !cert_builder.guard_all_denominators(&problem.goal.lhs)
            || !cert_builder.guard_all_denominators(&problem.goal.rhs)
        {
            continue;
        }
        let mut v_pos = Vec::with_capacity(n);
        for v in vars {
            v_pos.push(*cert_builder.pos_steps.get(&Poly::var(v))?);
        }

        let mut inst_concls = Vec::with_capacity(n);
        let mut inst_dens = Vec::with_capacity(n);
        let mut inst_den_steps = Vec::with_capacity(n);
        let mut splice_ok = true;
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub_map = BTreeMap::new();
            sub_map.insert("u".to_string(), Expr::Var(vars[i].clone()));
            sub_map.insert("v".to_string(), Expr::Var(vars[j].clone()));
            let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
            for rule in &pair_cert.steps {
                let Some(new_id) = (match rule {
                    L0Rule::Assume(0) => Some(v_pos[i]),
                    L0Rule::Assume(1) => Some(v_pos[j]),
                    L0Rule::Assume(_) => None,
                    L0Rule::ConstPos(c) => {
                        Some(cert_builder.push_step(L0Rule::ConstPos(c.clone())))
                    }
                    L0Rule::ConstZero => Some(cert_builder.push_step(L0Rule::ConstZero)),
                    L0Rule::SquareNonNeg(e) => {
                        Some(cert_builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map))))
                    }
                    L0Rule::AddNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulPos(a, b) => {
                        Some(cert_builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b])))
                    }
                    L0Rule::WeakenGtToGe(a) => {
                        Some(cert_builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])))
                    }
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => Some(
                        cert_builder.push_step(L0Rule::PolyIdentity {
                            target: target.substitute(&sub_map),
                            base: base.map(|b| step_remap[b]),
                            ideal_terms: ideal_terms
                                .iter()
                                .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                                .collect(),
                        }),
                    ),
                    L0Rule::InvertPos(a) => {
                        Some(cert_builder.push_step(L0Rule::InvertPos(step_remap[*a])))
                    }
                    L0Rule::InvertNeg(a) => {
                        Some(cert_builder.push_step(L0Rule::InvertNeg(step_remap[*a])))
                    }
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => Some(cert_builder.push_step(L0Rule::DivPosFactor {
                        product_step: step_remap[*product_step],
                        pos_factor_step: step_remap[*pos_factor_step],
                        quotient: quotient.substitute(&sub_map),
                    })),
                    L0Rule::NonNegSquareDiff {
                        lhs_nonneg,
                        rhs_nonneg,
                        sq_diff,
                    } => Some(cert_builder.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: step_remap[*lhs_nonneg],
                        rhs_nonneg: step_remap[*rhs_nonneg],
                        sq_diff: step_remap[*sq_diff],
                    })),
                    L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => None,
                }) else {
                    splice_ok = false;
                    break;
                };
                step_remap.push(new_id);
            }
            if !splice_ok {
                break;
            }
            inst_concls.push(step_remap[pair_cert.conclusion]);
            let g_sub = g_expr.substitute(&sub_map);
            let t_sub = tele_uv.substitute(&sub_map);
            let (Ok((_, dg)), Ok((_, dt))) = (
                Poly::rational_from_expr(&g_sub, limits),
                Poly::rational_from_expr(&t_sub, limits),
            ) else {
                splice_ok = false;
                break;
            };
            let Ok(dp) = dg.mul(&dt, limits) else {
                splice_ok = false;
                break;
            };
            let Some(dp_step) = cert_builder.prove_pos(&dp.to_expr()) else {
                splice_ok = false;
                break;
            };
            inst_dens.push(dp);
            inst_den_steps.push(dp_step);
        }
        if !splice_ok {
            continue;
        }

        // Cross-multiply denominators and sum!
        let mut d_all = Poly::one();
        for d in &inst_dens {
            let Ok(nd) = d_all.mul(d, limits) else {
                splice_ok = false;
                break;
            };
            d_all = nd;
        }
        if !splice_ok {
            continue;
        }
        let mut sum_step: Option<usize> = None;
        for (i, &ic) in inst_concls.iter().enumerate() {
            let mut t = ic;
            for (j, &dj_s) in inst_den_steps.iter().enumerate() {
                if i != j {
                    t = cert_builder.push_step(L0Rule::MulNonNeg(t, dj_s));
                }
            }
            sum_step = Some(match sum_step {
                None => t,
                Some(prev) => cert_builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
        let Some(acc_step) = sum_step else {
            continue;
        };

        // Match exact `target_poly` of `problem.goal` (handling any constant scaling factor `d_all / d_goal`)!
        let (Ok((gln, gld)), Ok((grn, grd))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw_diff) = gln
            .mul(&grd, limits)
            .and_then(|a| grn.mul(&gld, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let target_poly = match problem.goal.op {
            RelOp::Ge => raw_diff,
            RelOp::Le => raw_diff.neg(),
            _ => continue,
        };
        let Ok(d_goal) = gld.mul(&grd, limits) else {
            continue;
        };
        let concl = if d_all == d_goal {
            cert_builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(acc_step),
                ideal_terms: vec![],
            })
        } else if let (Some((m1, c1)), Some((m2, c2))) =
            (d_all.terms().iter().next(), d_goal.terms().iter().next())
            && m1 == m2
            && !c2.is_zero()
            && (c1 / c2).is_positive()
            && d_goal.scale(&(c1 / c2)) == d_all
        {
            let inv_ratio = c2 / c1;
            let c_pos = cert_builder.push_step(L0Rule::ConstPos(inv_ratio));
            let scaled = cert_builder.push_step(L0Rule::MulNonNeg(c_pos, acc_step));
            cert_builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(scaled),
                ideal_terms: vec![],
            })
        } else {
            continue;
        };
        let cert = cert_builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 4-variable `a*b*c*d = 1` Pairwise Product Collapse:
/// For `a, b, c, d > 0`, `a*b*c*d = 1`, and `f(a) + f(b) + f(c) + f(d) >= C` (or `<= C`),
/// proves the 2-var lemma `f(u) + f(v) >= C / (1 + u*v)` (since `C/(1+a*b) + C/(1+c*d) == C`
/// identically modulo `a*b*c*d - 1 = 0`!), instantiates on `(a, b)` and `(c, d)`, and sums in pure L0!
/// Solves e.g. `1/(1+a)^2 + 1/(1+b)^2 + 1/(1+c)^2 + 1/(1+d)^2 >= 1` (`abcd = 1`).
pub fn prove_via_abcd_pairwise_collapse(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) || problem.variables.len() != 4 {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let vars = &problem.variables;
    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    for v in vars {
        base_b.pos_steps.get(&Poly::var(v))?;
    }
    let mut prod_p = Poly::one();
    for v in vars {
        prod_p = prod_p.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_p.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_p, limits).ok()?;
    let (eq_step, eq_sign) = if let Some(&s) = base_b.eq_steps.get(&eq_p_pos) {
        (s, BigRational::one())
    } else if let Some(&s) = base_b.eq_steps.get(&eq_p_neg) {
        (s, -BigRational::one())
    } else {
        return None;
    };

    let (sum_expr, const_val, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => {
            let c = Poly::from_expr(&problem.goal.rhs, limits)
                .ok()?
                .as_constant()?;
            (&problem.goal.lhs, c, true)
        }
        RelOp::Le => {
            let c = Poly::from_expr(&problem.goal.rhs, limits)
                .ok()?
                .as_constant()?;
            (&problem.goal.lhs, c, false)
        }
        _ => return None,
    };
    let mut terms = Vec::new();
    flatten_add(sum_expr, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    // Check that all 4 terms are `f(a), f(b), f(c), f(d)` for the same 1-var rational function `f(t)`!
    let mut by_var: Vec<Option<Expr>> = vec![None; 4];
    for t in &terms {
        let fvs = t.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.iter().next()?;
        let idx = vars.iter().position(|x| x == v)?;
        if by_var[idx].is_some() {
            return None;
        }
        by_var[idx] = Some(t.clone());
    }
    let f_t = by_var[0].as_ref()?.substitute(
        &[(vars[0].clone(), Expr::Var("__pt".to_string()))]
            .into_iter()
            .collect(),
    );
    let (fn_t, fd_t) = Poly::rational_from_expr(&f_t, limits).ok()?;
    for i in 1..4 {
        let exp_i = f_t.substitute(
            &[("__pt".to_string(), Expr::Var(vars[i].clone()))]
                .into_iter()
                .collect(),
        );
        let (en, ed) = Poly::rational_from_expr(&exp_i, limits).ok()?;
        let (an, ad) = Poly::rational_from_expr(by_var[i].as_ref()?, limits).ok()?;
        if an.mul(&ed, limits).ok()? != en.mul(&ad, limits).ok()? {
            return None;
        }
    }
    let _ = fn_t;

    // 2-var lemma: `f(__pu) + f(__pv) >= C / (1 + __pu * __pv)` (or `<=`)!
    let fu = f_t.substitute(
        &[("__pt".to_string(), Expr::Var("__pu".to_string()))]
            .into_iter()
            .collect(),
    );
    let fv = f_t.substitute(
        &[("__pt".to_string(), Expr::Var("__pv".to_string()))]
            .into_iter()
            .collect(),
    );
    let g_uv = Expr::mk_div(
        Expr::Num(const_val.clone()),
        Expr::mk_add(
            Expr::int(1),
            Expr::mk_mul(Expr::Var("__pu".to_string()), Expr::Var("__pv".to_string())),
        ),
    );
    let pair_prob = Problem {
        variables: vec!["__pu".to_string(), "__pv".to_string()],
        assumptions: vec![
            Relation {
                lhs: Expr::Var("__pu".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
            Relation {
                lhs: Expr::Var("__pv".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
        ],
        goal: Relation {
            lhs: Expr::mk_add(fu, fv),
            op: if is_ge_sum { RelOp::Ge } else { RelOp::Le },
            rhs: g_uv,
        },
    };
    let pair_cert_opt = prove_inequality_sos(&pair_prob, 2, 8, 2, limits);
    let (pair_cert, use_uv_assump) = if let Some(c) = pair_cert_opt {
        (c, false)
    } else {
        // Fallback on the cleared polynomial with single product assumption `__pu * __pv > 0`
        // (eliminates zero-weight `u, v` blocks and avoids unguarded `1 + u` denominators!).
        let (pnl, pdl) = Poly::rational_from_expr(&pair_prob.goal.lhs, limits).ok()?;
        let (pnr, pdr) = Poly::rational_from_expr(&pair_prob.goal.rhs, limits).ok()?;
        let praw = pnl
            .mul(&pdr, limits)
            .ok()?
            .sub(&pnr.mul(&pdl, limits).ok()?, limits)
            .ok()?;
        let ptarget = if is_ge_sum { praw } else { praw.neg() };
        let uv_prob = Problem {
            variables: vec!["__pu".to_string(), "__pv".to_string()],
            assumptions: vec![Relation {
                lhs: Expr::mk_mul(Expr::Var("__pu".to_string()), Expr::Var("__pv".to_string())),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            }],
            goal: Relation {
                lhs: ptarget.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        (prove_inequality_sos(&uv_prob, 0, 8, 2, limits)?, true)
    };
    if pair_cert.homogenization.is_some()
        || !pair_cert.radical_lifts.is_empty()
        || pair_cert.case_split.is_some()
    {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let v_pos: Vec<usize> = vars
        .iter()
        .map(|v| builder.pos_steps.get(&Poly::var(v)).copied())
        .collect::<Option<Vec<_>>>()?;

    let splice_pair = |i: usize, j: usize, b: &mut CertBuilder| -> Option<usize> {
        let mut sub_map = BTreeMap::new();
        sub_map.insert("__pu".to_string(), Expr::Var(vars[i].clone()));
        sub_map.insert("__pv".to_string(), Expr::Var(vars[j].clone()));
        let uv_pos = if use_uv_assump {
            Some(b.push_step(L0Rule::MulPos(v_pos[i], v_pos[j])))
        } else {
            None
        };
        let mut remap = Vec::with_capacity(pair_cert.steps.len());
        for rule in &pair_cert.steps {
            let nid = match rule {
                L0Rule::Assume(0) => {
                    if let Some(uv) = uv_pos {
                        uv
                    } else {
                        v_pos[i]
                    }
                }
                L0Rule::Assume(1) => v_pos[j],
                L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    b.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(x, y) => b.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
                L0Rule::MulNonNeg(x, y) => b.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
                L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => b.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|bs| remap[bs]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => b.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        Some(remap[pair_cert.conclusion])
    };

    let s_ab = splice_pair(0, 1, &mut builder)?;
    let s_cd = splice_pair(2, 3, &mut builder)?;
    let d_var = |i: usize| -> Option<Poly> {
        Poly::from_expr(
            &fd_t.to_expr().substitute(
                &[("__pt".to_string(), Expr::Var(vars[i].clone()))]
                    .into_iter()
                    .collect(),
            ),
            limits,
        )
        .ok()
    };
    let d0 = d_var(0)?;
    let d1 = d_var(1)?;
    let d2 = d_var(2)?;
    let d3 = d_var(3)?;
    let d_ab = d0.mul(&d1, limits).ok()?;
    let d_cd = d2.mul(&d3, limits).ok()?;
    let one_ab = Poly::one()
        .add(
            &Poly::var(&vars[0]).mul(&Poly::var(&vars[1]), limits).ok()?,
            limits,
        )
        .ok()?;
    let one_cd = Poly::one()
        .add(
            &Poly::var(&vars[2]).mul(&Poly::var(&vars[3]), limits).ok()?,
            limits,
        )
        .ok()?;
    let fac_for_ab = d_cd.mul(&one_cd, limits).ok()?;
    let fac_for_cd = d_ab.mul(&one_ab, limits).ok()?;
    let fac_ab_pos = builder.prove_pos(&fac_for_ab.to_expr())?;
    let fac_cd_pos = builder.prove_pos(&fac_for_cd.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(fac_ab_pos, s_ab));
    let t2 = builder.push_step(L0Rule::MulNonNeg(fac_cd_pos, s_cd));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(t1, t2));

    // Notice `(1+ab)*(1+cd)*d_all*(f(a)+f(b)+f(c)+f(d) - C) == sum_step + C * d_all * (abcd - 1)`!
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let prod_one = one_ab.mul(&one_cd, limits).ok()?;
    let prod_one_pos = builder.prove_pos(&prod_one.to_expr())?;
    let d_all = d_ab.mul(&d_cd, limits).ok()?;
    let d_goal = gld.mul(&grd, limits).ok()?;
    let scale = if d_all == d_goal {
        BigRational::one()
    } else if let (Some((m1, c1)), Some((m2, c2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !c2.is_zero()
        && (c1 / c2).is_positive()
        && d_goal.scale(&(c1 / c2)) == d_all
    {
        c2 / c1
    } else {
        return None;
    };
    let scaled_sum = if scale.is_one() {
        sum_step
    } else {
        let cp = builder.push_step(L0Rule::ConstPos(scale));
        builder.push_step(L0Rule::MulNonNeg(cp, sum_step))
    };
    let ideal_coeff = if is_ge_sum {
        -&const_val * &eq_sign
    } else {
        &const_val * &eq_sign
    };
    let lifted_target = prod_one.mul(&target, limits).ok()?;
    let lifted_step = builder.push_step(L0Rule::PolyIdentity {
        target: lifted_target.to_expr(),
        base: Some(scaled_sum),
        ideal_terms: vec![(d_goal.scale(&ideal_coeff).to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: lifted_step,
        pos_factor_step: prod_one_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Exact partial derivative of a multivariate polynomial `p` with respect to `var`.
fn poly_partial_deriv(p: &Poly, var: &str, limits: PolyLimits) -> Option<Poly> {
    let mut out = Poly::zero();
    for (m, c) in p.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0);
        if e == 0 {
            continue;
        }
        let mut term = Poly::constant(c * BigRational::from_integer(BigInt::from(e)));
        for (v, &pw) in m.powers() {
            let np = if v == var { pw - 1 } else { pw };
            if np > 0 {
                term = term.mul(&Poly::var(v).pow(np, limits).ok()?, limits).ok()?;
            }
        }
        out = out.add(&term, limits).ok()?;
    }
    Some(out)
}

/// Evaluate a polynomial `p` at `var -> val` for all variables in `env`.
fn poly_eval_rational(p: &Poly, env: &BTreeMap<String, BigRational>) -> Option<BigRational> {
    let mut acc = BigRational::zero();
    for (m, c) in p.terms() {
        let mut t = c.clone();
        for (v, &e) in m.powers() {
            let val = env.get(v)?;
            for _ in 0..e {
                t *= val;
            }
        }
        acc += t;
    }
    Some(acc)
}

/// Constrained 2-variable cyclic pairwise tangent engine (pure L0):
/// For `n in 3..=6`, `x_i > 0` (or `>= 0`), constraint `sum x_i^p = K` (`p in {1, 2}` with
/// rational symmetric point `t0 = (K / n)^(1/p)`), and cyclic rational sum
/// `sum_{i=0}^{n-1} f(x_i, x_{i+1}) >= C` (or `<= C`):
/// Computes the exact 2-var tangent plane in `(u^p, v^p)` at `(t0, t0)`:
/// `T(u, v) = (alpha / (p * t0^(p-1))) * (u^p - t0^p) + (beta / (p * t0^(p-1))) * (v^p - t0^p)`,
/// proves `h(u, v) >= T(u, v)` in 2 variables via pure-L0 SOS, and sums cyclically with
/// `sum T(x_i, x_{i+1}) == ((alpha + beta) / (p * t0^(p-1))) * (sum x_i^p - K) == 0`!
pub fn prove_via_constrained_pairwise_tangent(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let vars = &problem.variables;
    let n = vars.len();
    if !(3..=6).contains(&n) {
        return None;
    }

    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);
    let mut all_pos = true;
    for v in vars {
        if !base_builder.nonneg_steps.contains_key(&Poly::var(v)) {
            return None;
        }
        if !base_builder.pos_steps.contains_key(&Poly::var(v)) {
            all_pos = false;
        }
    }

    // Detect `sum x_i^p = K` (`p in {1, 2}`) with rational `t0 = (K / n)^(1/p)`.
    let mut found_constraint: Option<(u32, BigRational, BigRational, Poly, BigRational, usize)> =
        None;
    for p_deg in [1u32, 2u32] {
        let mut s_poly = Poly::zero();
        for v in vars {
            s_poly = s_poly
                .add(&Poly::var(v).pow(p_deg, limits).ok()?, limits)
                .ok()?;
        }
        for (eq_p, &eq_step) in &base_builder.eq_steps {
            // Check `eq_p == ±(s_poly - K)`!
            let c0 = eq_p
                .terms()
                .get(&expr::Monomial::one())
                .cloned()
                .unwrap_or_else(BigRational::zero);
            if c0.is_zero() {
                continue;
            }
            let (norm_s, k_val, eq_sign) = if c0.is_negative() {
                (
                    eq_p.add(&Poly::constant(-&c0), limits).ok()?,
                    -&c0,
                    BigRational::one(),
                )
            } else {
                (
                    eq_p.neg().add(&Poly::constant(c0.clone()), limits).ok()?,
                    c0,
                    -BigRational::one(),
                )
            };
            if norm_s != s_poly || !k_val.is_positive() {
                continue;
            }
            let ratio = &k_val / BigRational::from_integer(BigInt::from(n as i64));
            let t0 = if p_deg == 1 {
                ratio.clone()
            } else {
                // Exact rational square root of `ratio = num / den`.
                let num_sqrt = ratio.numer().sqrt();
                let den_sqrt = ratio.denom().sqrt();
                if &num_sqrt * &num_sqrt != *ratio.numer()
                    || &den_sqrt * &den_sqrt != *ratio.denom()
                {
                    continue;
                }
                BigRational::new(num_sqrt, den_sqrt)
            };
            found_constraint = Some((p_deg, k_val, t0, eq_p.clone(), eq_sign, eq_step));
            break;
        }
        if found_constraint.is_some() {
            break;
        }
    }
    let (p_deg, _k_val, t0, _eq_poly, eq_sign, eq_step) = found_constraint?;

    // Check `sum_{cyc} f(x_i, x_{i+step}) >= C` or `<= C` (with constant RHS/LHS).
    let (sum_expr, const_val, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => {
            if let Ok(cp) = Poly::from_expr(&problem.goal.rhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.lhs, c, true)
            } else if let Ok(cp) = Poly::from_expr(&problem.goal.lhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.rhs, c, false)
            } else {
                return None;
            }
        }
        RelOp::Le => {
            if let Ok(cp) = Poly::from_expr(&problem.goal.rhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.lhs, c, false)
            } else if let Ok(cp) = Poly::from_expr(&problem.goal.lhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.rhs, c, true)
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(sum_expr, &mut terms);
    if terms.len() != n {
        return None;
    }

    // Match cyclic 2-var template `f(u, v)` with `step_dir in [1, n - 1]`.
    let n_rat = BigRational::from_integer(BigInt::from(n as i64));
    let c_per_term = &const_val / &n_rat;
    for step_dir in [1usize, n - 1] {
        // Canonicalize `terms[0]` by mapping `vars[0] -> u`, `vars[step_dir] -> v`.
        let mut canon_map = BTreeMap::new();
        canon_map.insert(vars[0].clone(), Expr::Var("__tu".to_string()));
        canon_map.insert(vars[step_dir].clone(), Expr::Var("__tv".to_string()));
        let f_uv = terms[0].substitute(&canon_map);
        let Ok((fn_p, fd_p)) = Poly::rational_from_expr(&f_uv, limits) else {
            continue;
        };
        // Ensure `f_uv` only mentions `__tu` and `__tv`.
        let only_uv = |p: &Poly| {
            p.terms()
                .keys()
                .all(|m| m.powers().keys().all(|k| k == "__tu" || k == "__tv"))
        };
        if !only_uv(&fn_p) || !only_uv(&fd_p) {
            continue;
        }
        // Verify all `n` terms match `f(vars[i], vars[(i + step_dir) % n])` (as exact rational functions)!
        let mut all_match = true;
        let mut matched_terms = vec![false; n];
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub = BTreeMap::new();
            sub.insert("__tu".to_string(), Expr::Var(vars[i].clone()));
            sub.insert("__tv".to_string(), Expr::Var(vars[j].clone()));
            let expected_i = f_uv.substitute(&sub);
            let Ok((en, ed)) = Poly::rational_from_expr(&expected_i, limits) else {
                all_match = false;
                break;
            };
            let mut found_slot = false;
            for (ti, t_expr) in terms.iter().enumerate() {
                if matched_terms[ti] {
                    continue;
                }
                if let Ok((tn, td)) = Poly::rational_from_expr(t_expr, limits)
                    && let (Ok(lhs_c), Ok(rhs_c)) = (tn.mul(&ed, limits), en.mul(&td, limits))
                    && lhs_c == rhs_c
                {
                    matched_terms[ti] = true;
                    found_slot = true;
                    break;
                }
            }
            if !found_slot {
                all_match = false;
                break;
            }
        }
        if !all_match {
            continue;
        }

        // Build `h(u, v) = (f(u, v) - c_per_term)` if `is_ge_sum` else `(c_per_term - f(u, v))`.
        let h_num = if is_ge_sum {
            fn_p.sub(&fd_p.scale(&c_per_term), limits).ok()?
        } else {
            fd_p.scale(&c_per_term).sub(&fn_p, limits).ok()?
        };
        let mut eq_env = BTreeMap::new();
        eq_env.insert("__tu".to_string(), t0.clone());
        eq_env.insert("__tv".to_string(), t0.clone());
        let h_val = poly_eval_rational(&h_num, &eq_env)?;
        let d_val = poly_eval_rational(&fd_p, &eq_env)?;
        if !h_val.is_zero() || d_val.is_zero() {
            continue;
        }

        // Exact partial derivatives of `h = h_num / fd_p` at `(t0, t0)` (since `h_num(t0, t0) == 0`,
        // `dh/du = (dh_num/du) / fd_p` and `dh/dv = (dh_num/dv) / fd_p`!).
        let dh_du =
            poly_eval_rational(&poly_partial_deriv(&h_num, "__tu", limits)?, &eq_env)? / &d_val;
        let dh_dv =
            poly_eval_rational(&poly_partial_deriv(&h_num, "__tv", limits)?, &eq_env)? / &d_val;
        let p_denom = if p_deg == 1 {
            BigRational::one()
        } else {
            BigRational::from_integer(BigInt::from(2)) * &t0
        };
        let coeff_u = &dh_du / &p_denom;
        let coeff_v = &dh_dv / &p_denom;
        let t0_p = if p_deg == 1 { t0.clone() } else { &t0 * &t0 };

        // Tangent plane: `T(u, v) = coeff_u * (u^p - t0^p) + coeff_v * (v^p - t0^p)`.
        let up_minus = Poly::var("__tu")
            .pow(p_deg, limits)
            .ok()?
            .sub(&Poly::constant(t0_p.clone()), limits)
            .ok()?;
        let vp_minus = Poly::var("__tv")
            .pow(p_deg, limits)
            .ok()?
            .sub(&Poly::constant(t0_p), limits)
            .ok()?;
        let tang_poly = up_minus
            .scale(&coeff_u)
            .add(&vp_minus.scale(&coeff_v), limits)
            .ok()?;

        // Check `h_num(u, v) - fd_p(u, v) * tang_poly(u, v) >= 0` on `u, v > 0` (or `>= 0`)!
        let leaf_poly = h_num
            .sub(&fd_p.mul(&tang_poly, limits).ok()?, limits)
            .ok()?;
        if leaf_poly.degree() > 8 {
            continue;
        }
        let var_op = if all_pos { RelOp::Gt } else { RelOp::Ge };
        let pair_prob = Problem {
            variables: vec!["__tu".to_string(), "__tv".to_string()],
            assumptions: vec![
                Relation {
                    lhs: Expr::Var("__tu".to_string()),
                    op: var_op,
                    rhs: Expr::int(0),
                },
                Relation {
                    lhs: Expr::Var("__tv".to_string()),
                    op: var_op,
                    rhs: Expr::int(0),
                },
            ],
            goal: Relation {
                lhs: leaf_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let Some(pair_cert) = prove_inequality_sos(&pair_prob, 2, 8, 2, limits) else {
            continue;
        };
        if pair_cert.homogenization.is_some()
            || !pair_cert.radical_lifts.is_empty()
            || pair_cert.case_split.is_some()
        {
            continue;
        }

        // Assemble pure-L0 proof on `problem`:
        let mut cert_builder = CertBuilder::new(limits);
        cert_builder.seed_assumptions(problem);
        if !cert_builder.guard_all_denominators(&problem.goal.lhs)
            || !cert_builder.guard_all_denominators(&problem.goal.rhs)
        {
            continue;
        }
        let mut v_steps = Vec::with_capacity(n);
        for v in vars {
            let s = if all_pos {
                *cert_builder.pos_steps.get(&Poly::var(v))?
            } else {
                *cert_builder.nonneg_steps.get(&Poly::var(v))?
            };
            v_steps.push(s);
        }

        let mut inst_concls = Vec::with_capacity(n);
        let mut inst_den_steps = Vec::with_capacity(n);
        let mut d_all = Poly::one();
        let mut splice_ok = true;
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub_map = BTreeMap::new();
            sub_map.insert("__tu".to_string(), Expr::Var(vars[i].clone()));
            sub_map.insert("__tv".to_string(), Expr::Var(vars[j].clone()));
            let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
            for rule in &pair_cert.steps {
                let Some(new_id) = (match rule {
                    L0Rule::Assume(0) => Some(v_steps[i]),
                    L0Rule::Assume(1) => Some(v_steps[j]),
                    L0Rule::Assume(_) => None,
                    L0Rule::ConstPos(c) => {
                        Some(cert_builder.push_step(L0Rule::ConstPos(c.clone())))
                    }
                    L0Rule::ConstZero => Some(cert_builder.push_step(L0Rule::ConstZero)),
                    L0Rule::SquareNonNeg(e) => {
                        Some(cert_builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map))))
                    }
                    L0Rule::AddNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulPos(a, b) => {
                        Some(cert_builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b])))
                    }
                    L0Rule::WeakenGtToGe(a) => {
                        Some(cert_builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])))
                    }
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => Some(
                        cert_builder.push_step(L0Rule::PolyIdentity {
                            target: target.substitute(&sub_map),
                            base: base.map(|b| step_remap[b]),
                            ideal_terms: ideal_terms
                                .iter()
                                .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                                .collect(),
                        }),
                    ),
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => Some(cert_builder.push_step(L0Rule::DivPosFactor {
                        product_step: step_remap[*product_step],
                        pos_factor_step: step_remap[*pos_factor_step],
                        quotient: quotient.substitute(&sub_map),
                    })),
                    _ => None,
                }) else {
                    splice_ok = false;
                    break;
                };
                step_remap.push(new_id);
            }
            if !splice_ok {
                break;
            }
            let d_i_expr = fd_p.to_expr().substitute(&sub_map);
            let Some(d_i_step) = cert_builder.prove_pos(&d_i_expr) else {
                splice_ok = false;
                break;
            };
            let Ok(d_i_poly) = Poly::from_expr(&d_i_expr, limits) else {
                splice_ok = false;
                break;
            };
            let Ok(nd) = d_all.mul(&d_i_poly, limits) else {
                splice_ok = false;
                break;
            };
            d_all = nd;
            inst_concls.push(step_remap[pair_cert.conclusion]);
            inst_den_steps.push(d_i_step);
        }
        if !splice_ok {
            continue;
        }

        // Sum `leaf_poly(x_i, x_j) * prod_{k != i} fd_p(x_k, x_{k+1}) >= 0`:
        let mut sum_step: Option<usize> = None;
        for (i, &ic) in inst_concls.iter().enumerate() {
            let mut t = ic;
            for (j, &dj_s) in inst_den_steps.iter().enumerate() {
                if i != j {
                    t = cert_builder.push_step(L0Rule::MulNonNeg(t, dj_s));
                }
            }
            sum_step = Some(match sum_step {
                None => t,
                Some(prev) => cert_builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
        let Some(acc_step) = sum_step else {
            continue;
        };

        // Notice `sum_i (h_num_i - fd_i * T_i) * prod_{k != i} fd_k = D_all * (sum h_i - sum T_i)`
        // and `sum T_i = (coeff_u + coeff_v) * (sum x_i^p - K) = (coeff_u + coeff_v) * eq_sign * eq_poly`!
        let (Ok((gln, gld)), Ok((grn, grd))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw_diff) = gln
            .mul(&grd, limits)
            .and_then(|a| grn.mul(&gld, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let target_poly = match problem.goal.op {
            RelOp::Ge => raw_diff,
            RelOp::Le => raw_diff.neg(),
            _ => continue,
        };
        let Ok(d_goal) = gld.mul(&grd, limits) else {
            continue;
        };
        let scale_ratio = if d_all == d_goal {
            BigRational::one()
        } else if let (Some((m1, c1)), Some((m2, c2))) =
            (d_all.terms().iter().next(), d_goal.terms().iter().next())
            && m1 == m2
            && !c2.is_zero()
            && (c1 / c2).is_positive()
            && d_goal.scale(&(c1 / c2)) == d_all
        {
            c2 / c1
        } else {
            continue;
        };
        let base_step = if scale_ratio.is_one() {
            acc_step
        } else {
            let cp = cert_builder.push_step(L0Rule::ConstPos(scale_ratio.clone()));
            cert_builder.push_step(L0Rule::MulNonNeg(cp, acc_step))
        };
        // `target_poly == base_poly + (coeff_u + coeff_v) * eq_sign * d_goal * eq_poly`!
        let total_tang_coeff = (&coeff_u + &coeff_v) * &eq_sign;
        let ideal_terms = if total_tang_coeff.is_zero() {
            vec![]
        } else {
            vec![(d_goal.scale(&total_tang_coeff).to_expr(), eq_step)]
        };
        let concl = cert_builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(base_step),
            ideal_terms,
        });
        let cert = cert_builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
