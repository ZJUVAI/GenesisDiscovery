//! Pure-L0 Algebraic Variable Substitutions (Zero New Verifier Axioms).
//!
//! 1. **Even-Power Halving (`x_i^2 -> __e_i >= 0`)**:
//!    When every occurrence of every variable in `problem` has even exponent (e.g., Motzkin's
//!    degree-6 polynomial `x^4*y^2 + x^2*y^4 + z^6 - 3*x^2*y^2*z^2 >= 0`), substitutes
//!    `x_i^2 -> __e_i` with `__e_i >= 0`, cutting polynomial degree in HALF, solves via pure-L0
//!    SOS, and back-substitutes `__e_i -> x_i^2` (mapping `Assume(__e_i >= 0)` to
//!    `L0Rule::SquareNonNeg(x_i)`).
//!
//! 2. **Product-One Parametrization (`a_1 * ... * a_n = 1` -> `a_i = __u_i / __u_{(i+1)%n}`)**:
//!    For positive variables `a_i > 0` with `a_1 * ... * a_n = 1` (e.g. `a*b*c = 1` or `a*b*c*d = 1`),
//!    eliminates the product constraint completely into an unconstrained homogeneous problem in
//!    `__u_0, ..., __u_{n-1} > 0`, solves via pure-L0 SOS, and back-substitutes the polynomial map
//!    `__u_k -> prod_{j=k}^{n-2} a_j` (`__u_{n-1} -> 1`), linking to `problem.goal` via
//!    `PolyIdentity` + `DivPosFactor` in 100% pure L0!

use crate::buffalo::prove_via_buffalo_way;
use crate::cauchy::{prove_via_complement_titu, prove_via_titu_cauchy};
use crate::sos::prove_inequality_sos;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, verify_proof};

/// Try halving all even-power variables `v^2 -> __ev_i >= 0` (e.g., Motzkin's polynomial).
pub fn prove_via_even_power_subst(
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
    if !problem.assumptions.is_empty() {
        return None;
    }
    let n = problem.variables.len();
    if n == 0 || n > max_sos_vars {
        return None;
    }

    let var_map: BTreeMap<String, String> = problem
        .variables
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), format!("__ev{i}")))
        .collect();
    // Compute the exact per-variable exponent GCD across the goal so `x^8*y^4 + ...` reduces by
    // `x^4 -> __ev0 >= 0` (`SquareNonNeg(x^2)`) in one step instead of halving only by 2.
    let mut exp_gcds: BTreeMap<String, u32> = BTreeMap::new();
    let even_ok = collect_even_power_gcds(&problem.goal.lhs, &var_map, &mut exp_gcds).is_some()
        && collect_even_power_gcds(&problem.goal.rhs, &var_map, &mut exp_gcds).is_some();
    if !even_ok {
        // Fallback: check common ODD exponent GCD `g >= 3` across all variables (e.g.
        // `choi_lam_1977_4v_pow3`: `x^6*y^6 + ... - 4*x^3*y^3*z^3*w^3 >= 0` -> `u_i = v_i^3`)!
        return prove_via_odd_power_subst(problem, max_mult_deg, max_sos_deg, max_sos_vars, limits);
    }
    let mut var_divs: BTreeMap<String, u32> = BTreeMap::new();
    for v in &problem.variables {
        let g = exp_gcds.get(v).copied().unwrap_or(2);
        if g == 0 || !g.is_multiple_of(2) || g > 24 {
            return None;
        }
        var_divs.insert(v.clone(), g);
    }
    let new_lhs = replace_even_powers(&problem.goal.lhs, &var_map, &var_divs)?;
    let new_rhs = replace_even_powers(&problem.goal.rhs, &var_map, &var_divs)?;

    let new_vars: Vec<String> = (0..n).map(|i| format!("__ev{i}")).collect();
    let new_assumps: Vec<Relation> = new_vars
        .iter()
        .map(|v| Relation {
            lhs: Expr::Var(v.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        })
        .collect();
    let reduced_prob = Problem {
        variables: new_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };

    // Prefer non-homogenized proofs (Buffalo Way, SOS-Buffalo, no-homog SOS) FIRST so high-GCD
    // substitutions like `motzkin_pow4` (`g = 8`, deg 24) replay directly without exceeding
    // `PolyLimits::max_degree` via extra multipliers!
    let sub_cert = prove_via_buffalo_way(&reduced_prob, false, limits)
        .or_else(|| prove_via_buffalo_way(&reduced_prob, true, limits))
        .or_else(|| {
            crate::sos::prove_inequality_sos_no_homog(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })
        .or_else(|| {
            prove_inequality_sos(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })?;
    if !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    // Back-substitute `__ev{i} -> v_i^(2*k_i)` into every step of `sub_cert` (including `CaseSplitCert` trees!).
    let mut sub_map: BTreeMap<String, Expr> = BTreeMap::new();
    let mut half_pows: Vec<u32> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let d = var_divs.get(v).copied().unwrap_or(2);
        sub_map.insert(
            format!("__ev{i}"),
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(d as i64)),
        );
        half_pows.push(d / 2);
    }

    if let Some(cert) =
        replay_even_power_cert(problem, &sub_cert, &sub_map, &half_pows, &[], limits)
    {
        return Some(cert);
    }

    // When all variables share a common even divisor `2*k` (`k >= 2`) and `sub_cert` relied on
    // `Homogenization` (`sum __ev_i = 1`, which maps to degree `2*k > 2` and is not the unit
    // sphere `sum v_i^2 = 1`), prove `(sum __ev_i) * reduced_goal >= 0` without homogenization,
    // replay with `Homogenization { scale_sum: sum v_i^2, check_origin: true }`, prove
    // `sum v_i^(2*k) > 0` inductively via Cauchy-Schwarz from `sum v_i^2 = 1`, and cancel via
    // `DivPosFactor` in 100% pure L0!
    if let Some(&first_k) = half_pows.first()
        && first_k >= 2
        && half_pows.iter().all(|&k| k == first_k)
        && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        && problem.goal.lhs.denominators().is_empty()
        && problem.goal.rhs.denominators().is_empty()
        && let Some(cert) = prove_high_even_power_via_unit_sphere(
            problem,
            &reduced_prob,
            &sub_map,
            &half_pows,
            first_k,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    {
        return Some(cert);
    }

    // Fallback: if higher GCD `> 2` did not replay, retry standard halving by 2 so we never
    // lose any problem that `v_i^2 -> __ev_i` solves.
    if half_pows.iter().any(|&k| k > 1) {
        let two_divs: BTreeMap<String, u32> = problem
            .variables
            .iter()
            .map(|v| (v.clone(), 2u32))
            .collect();
        let lhs2 = replace_even_powers(&problem.goal.lhs, &var_map, &two_divs)?;
        let rhs2 = replace_even_powers(&problem.goal.rhs, &var_map, &two_divs)?;
        let prob2 = Problem {
            variables: new_vars,
            assumptions: reduced_prob.assumptions,
            goal: Relation {
                lhs: lhs2,
                op: problem.goal.op,
                rhs: rhs2,
            },
        };
        let sub2 = prove_via_buffalo_way(&prob2, false, limits)
            .or_else(|| {
                prove_inequality_sos(&prob2, max_mult_deg, max_sos_deg, max_sos_vars, limits)
            })
            .or_else(|| prove_via_buffalo_way(&prob2, true, limits))?;
        if sub2.radical_lifts.is_empty() {
            let mut sub_map2: BTreeMap<String, Expr> = BTreeMap::new();
            for (i, v) in problem.variables.iter().enumerate() {
                sub_map2.insert(
                    format!("__ev{i}"),
                    Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)),
                );
            }
            let ones = vec![1u32; n];
            return replay_even_power_cert(problem, &sub2, &sub_map2, &ones, &[], limits);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn prove_high_even_power_via_unit_sphere(
    problem: &Problem,
    reduced_prob: &Problem,
    sub_map: &BTreeMap<String, Expr>,
    half_pows: &[u32],
    k: u32,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    let sum_ev = reduced_prob
        .variables
        .iter()
        .map(|v| Expr::Var(v.clone()))
        .reduce(Expr::mk_add)?;
    let mut mul_res: Option<(ProofCert, u32)> = None;
    for mult_pow in 1..=2u32 {
        let mult_e = if mult_pow == 1 {
            sum_ev.clone()
        } else {
            Expr::mk_pow(sum_ev.clone(), Expr::int(mult_pow as i64))
        };
        let mul_prob = Problem {
            variables: reduced_prob.variables.clone(),
            assumptions: reduced_prob.assumptions.clone(),
            goal: Relation {
                lhs: Expr::mk_mul(mult_e.clone(), reduced_prob.goal.lhs.clone()),
                op: reduced_prob.goal.op,
                rhs: Expr::mk_mul(mult_e, reduced_prob.goal.rhs.clone()),
            },
        };
        if let Some(mc) = crate::sos::prove_inequality_sos_no_homog(
            &mul_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        ) && mc.radical_lifts.is_empty()
            && mc.homogenization.is_none()
            && mc.case_split.is_none()
        {
            mul_res = Some((mc, mult_pow));
            break;
        }
    }
    let (mul_cert, mult_pow) = mul_res?;

    let mut builder = CertBuilder::new(limits);
    let mut sq_steps: Vec<usize> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let half = half_pows.get(i).copied().unwrap_or(1);
        let root_expr = if half == 1 {
            Expr::Var(v.clone())
        } else {
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(half as i64))
        };
        sq_steps.push(builder.push_step(L0Rule::SquareNonNeg(root_expr)));
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(mul_cert.steps.len());
    for rule in &mul_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => *sq_steps.get(*idx)?,
            other => {
                let r = map_rule_exprs(other, sub_map, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let prod_concl = step_remap[mul_cert.conclusion];

    // Prove `S_k = sum_i v_i^(2*k) > 0` from `HomogUnit` (`sum_i v_i^2 - 1 = 0`).
    let sum_sq_expr = problem
        .variables
        .iter()
        .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)))
        .reduce(Expr::mk_add)?;
    let homog_unit = builder.push_step(L0Rule::HomogUnit);
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    let mut power_pos_steps: Vec<usize> = Vec::with_capacity(k as usize + 1);
    power_pos_steps.push(one_pos);
    let s1_pos = builder.push_step(L0Rule::PolyIdentity {
        target: sum_sq_expr.clone(),
        base: Some(one_pos),
        ideal_terms: vec![(Expr::int(1), homog_unit)],
    });
    power_pos_steps.push(s1_pos);

    // `S_2 = sum v_i^4`: `n * S_2 = S_1^2 + sum_{i<j} (v_i^2 - v_j^2)^2 > 0`.
    let s1_sq = builder.push_step(L0Rule::MulPos(s1_pos, s1_pos));
    let mut acc_s2 = s1_sq;
    for i in 0..n {
        for j in (i + 1)..n {
            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::mk_pow(Expr::Var(problem.variables[i].clone()), Expr::int(2)),
                Expr::mk_pow(Expr::Var(problem.variables[j].clone()), Expr::int(2)),
            )));
            acc_s2 = builder.push_step(L0Rule::AddNonNeg(acc_s2, sq));
        }
    }
    let inv_n = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::one(),
        BigInt::from(n),
    )));
    let s2_pos = builder.push_step(L0Rule::MulPos(inv_n, acc_s2));
    power_pos_steps.push(s2_pos);

    // Inductive Cauchy-Schwarz for `m = 3..=k`:
    // `S_{m-2} * S_m = S_{m-1}^2 + sum_{i<j} (v_i^(m-2)*v_j^m - v_j^(m-2)*v_i^m)^2 > 0`.
    for m in 3..=k {
        let prev = power_pos_steps[(m - 1) as usize];
        let prev2 = power_pos_steps[(m - 2) as usize];
        let mut acc = builder.push_step(L0Rule::MulPos(prev, prev));
        for i in 0..n {
            for j in (i + 1)..n {
                let vi_a = Expr::mk_pow(
                    Expr::Var(problem.variables[i].clone()),
                    Expr::int((m - 2) as i64),
                );
                let vj_b =
                    Expr::mk_pow(Expr::Var(problem.variables[j].clone()), Expr::int(m as i64));
                let vj_a = Expr::mk_pow(
                    Expr::Var(problem.variables[j].clone()),
                    Expr::int((m - 2) as i64),
                );
                let vi_b =
                    Expr::mk_pow(Expr::Var(problem.variables[i].clone()), Expr::int(m as i64));
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::mk_mul(vi_a, vj_b),
                    Expr::mk_mul(vj_a, vi_b),
                )));
                acc = builder.push_step(L0Rule::AddNonNeg(acc, sq));
            }
        }
        let sm_expr = problem
            .variables
            .iter()
            .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int((2 * m) as i64)))
            .reduce(Expr::mk_add)?;
        let sm_pos = builder.push_step(L0Rule::DivPosFactor {
            product_step: acc,
            pos_factor_step: prev2,
            quotient: sm_expr,
        });
        power_pos_steps.push(sm_pos);
    }

    let mut sk_pos = power_pos_steps[k as usize];
    for _ in 1..mult_pow {
        sk_pos = builder.push_step(L0Rule::MulPos(sk_pos, power_pos_steps[k as usize]));
    }
    let goal_diff_expr = match problem.goal.op {
        RelOp::Ge => Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone()),
        RelOp::Le => Expr::mk_sub(problem.goal.rhs.clone(), problem.goal.lhs.clone()),
        _ => return None,
    };
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_concl,
        pos_factor_step: sk_pos,
        quotient: goal_diff_expr,
    });
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: Some(verify::Homogenization {
            scale_sum: sum_sq_expr,
            pos_sum_step: None,
            check_origin: true,
        }),
        case_split: None,
        steps: builder.steps,
        denom_guards: vec![],
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn replay_even_power_cert(
    problem: &Problem,
    sub_cert: &ProofCert,
    sub_map: &BTreeMap<String, Expr>,
    half_pows: &[u32],
    extra_assump_orig_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(sub_map);
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_assump_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_even_power_cert(
            &nonneg_prob,
            &cs.nonneg_branch,
            sub_map,
            half_pows,
            &next_extra,
            limits,
        )?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_even_power_cert(
            &nonpos_prob,
            &cs.nonpos_branch,
            sub_map,
            half_pows,
            &next_extra,
            limits,
        )?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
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

    let mut builder = CertBuilder::new(limits);
    let mut sq_steps: Vec<usize> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let half = half_pows.get(i).copied().unwrap_or(1);
        let root_expr = if half == 1 {
            Expr::Var(v.clone())
        } else {
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(half as i64))
        };
        sq_steps.push(builder.push_step(L0Rule::SquareNonNeg(root_expr)));
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n {
                    sq_steps[*idx]
                } else {
                    let orig_idx = *extra_assump_orig_indices.get(*idx - n)?;
                    builder.push_step(L0Rule::Assume(orig_idx))
                }
            }
            other => {
                let r = map_rule_exprs(other, sub_map, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let mut denom_guards = Vec::new();
    for (g_expr, g_step) in &sub_cert.denom_guards {
        denom_guards.push((g_expr.substitute(sub_map), step_remap[*g_step]));
    }
    let homogenization = sub_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.substitute(sub_map),
            pos_sum_step: h.pos_sum_step.map(|s| step_remap[s]),
            check_origin: h.check_origin,
        });
    let concl = step_remap[sub_cert.conclusion];
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards,
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn collect_even_power_gcds(
    e: &Expr,
    var_map: &BTreeMap<String, String>,
    gcds: &mut BTreeMap<String, u32>,
) -> Option<()> {
    match e {
        Expr::Num(_) => Some(()),
        Expr::Var(_) => None,
        Expr::Neg(a) => collect_even_power_gcds(a, var_map, gcds),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            collect_even_power_gcds(a, var_map, gcds)?;
            collect_even_power_gcds(b, var_map, gcds)
        }
        Expr::Pow(base, exp) => {
            if let Expr::Var(v) = base.as_ref()
                && var_map.contains_key(v)
                && let Expr::Num(r) = exp.as_ref()
                && r.is_integer()
                && r.is_positive()
            {
                let k = r.numer().to_u32()?;
                if !k.is_multiple_of(2) {
                    return None;
                }
                let entry = gcds.entry(v.clone()).or_insert(k);
                *entry = gcd_u32(*entry, k);
                return Some(());
            }
            collect_even_power_gcds(base, var_map, gcds)?;
            collect_even_power_gcds(exp, var_map, gcds)
        }
        Expr::Call(_, _) => None,
    }
}

/// Replace every variable `v` in `e` if all its occurrences have power divisible by `var_divs[v]`
/// (`v^(d*q) -> ev^q`).
fn replace_even_powers(
    e: &Expr,
    var_map: &BTreeMap<String, String>,
    var_divs: &BTreeMap<String, u32>,
) -> Option<Expr> {
    match e {
        Expr::Num(r) => Some(Expr::Num(r.clone())),
        Expr::Var(_) => None, // bare odd-power variable!
        Expr::Neg(a) => Some(Expr::mk_neg(replace_even_powers(a, var_map, var_divs)?)),
        Expr::Add(a, b) => Some(Expr::mk_add(
            replace_even_powers(a, var_map, var_divs)?,
            replace_even_powers(b, var_map, var_divs)?,
        )),
        Expr::Sub(a, b) => Some(Expr::mk_sub(
            replace_even_powers(a, var_map, var_divs)?,
            replace_even_powers(b, var_map, var_divs)?,
        )),
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            replace_even_powers(a, var_map, var_divs)?,
            replace_even_powers(b, var_map, var_divs)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            replace_even_powers(a, var_map, var_divs)?,
            replace_even_powers(b, var_map, var_divs)?,
        )),
        Expr::Pow(base, exp) => {
            if let Expr::Var(v) = base.as_ref()
                && let Some(ev) = var_map.get(v)
                && let Some(&div) = var_divs.get(v)
                && let Expr::Num(r) = exp.as_ref()
                && r.is_integer()
                && r.is_positive()
            {
                let k = r.numer();
                let div_bi = BigInt::from(div);
                if (k % &div_bi).is_zero() {
                    let q = k / &div_bi;
                    if q.is_one() {
                        return Some(Expr::Var(ev.clone()));
                    }
                    return Some(Expr::mk_pow(
                        Expr::Var(ev.clone()),
                        Expr::Num(BigRational::from_integer(q)),
                    ));
                }
                return None;
            }
            Some(Expr::mk_pow(
                replace_even_powers(base, var_map, var_divs)?,
                replace_even_powers(exp, var_map, var_divs)?,
            ))
        }
        Expr::Call(_, _) => None,
    }
}

/// Helper: extract exact positive rational `n`-th root `k = (p/q)` of `r > 0` (`k^n == r`).
fn exact_rat_nth_root(r: &BigRational, n: u32) -> Option<BigRational> {
    if !r.is_positive() || n == 0 {
        return None;
    }
    if r.is_one() {
        return Some(BigRational::one());
    }
    let int_nth = |x: &BigInt| -> Option<BigInt> {
        let xu = x.to_u64()?;
        let approx = (xu as f64).powf(1.0 / (n as f64)).round() as u64;
        for cand in approx.saturating_sub(2)..=approx.saturating_add(2) {
            if cand > 0 && cand.checked_pow(n) == Some(xu) {
                return Some(BigInt::from(cand));
            }
        }
        None
    };
    let rn = int_nth(r.numer())?;
    let rd = int_nth(r.denom())?;
    Some(BigRational::new(rn, rd))
}

/// Pure-L0 Odd-Power GCD Substitution (`v_i^g -> __ou_i` for common odd `g >= 3`, e.g.
/// `choi_lam_1977_4v_pow3`: `x^6*y^6 + x^6*z^6 + y^6*z^6 + w^12 - 4*x^3*y^3*z^3*w^3 >= 0`).
/// Solves `(sum __ou_i^2)^m * reduced >= 0` (`m in {0, 1, 2}`), replays via `__ou_i -> v_i^g`,
/// and cancels `sum v_i^(2*g) > 0` inductively from unit-sphere homogenization `sum v_i^2 = 1`!
fn prove_via_odd_power_subst(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if n == 0 || n > max_sos_vars || !problem.assumptions.is_empty() {
        return None;
    }
    if !problem.goal.lhs.denominators().is_empty() || !problem.goal.rhs.denominators().is_empty() {
        return None;
    }
    let lp = Poly::from_expr(&problem.goal.lhs, limits).ok()?;
    let rp = Poly::from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = lp.sub(&rp, limits).ok()?;
    let target = if problem.goal.op == RelOp::Ge {
        raw
    } else {
        raw.neg()
    };
    if target.is_zero() || target.is_homogeneous().is_none() {
        return None;
    }
    // Compute overall GCD across ALL variable exponents of `target`.
    let mut g_all = 0u32;
    for m in target.terms().keys() {
        for &e in m.powers().values() {
            g_all = gcd_u32(g_all, e);
        }
    }
    if g_all < 3 || g_all.is_multiple_of(2) || g_all > 7 {
        return None;
    }
    let new_vars: Vec<String> = (0..n).map(|i| format!("__ou{i}")).collect();
    let mut red_poly = Poly::zero();
    for (m, c) in target.terms() {
        let mut t = Poly::constant(c.clone());
        for (i, v) in problem.variables.iter().enumerate() {
            let e = m.powers().get(v).copied().unwrap_or(0);
            if e > 0 {
                t = t
                    .mul(
                        &Poly::var(&new_vars[i]).pow(e / g_all, limits).ok()?,
                        limits,
                    )
                    .ok()?;
            }
        }
        red_poly = red_poly.add(&t, limits).ok()?;
    }
    let red_deg = red_poly.degree();
    let mut sub_map: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        sub_map.insert(
            new_vars[i].clone(),
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(g_all as i64)),
        );
    }
    let sum_u2 = new_vars
        .iter()
        .map(|u| Expr::mk_pow(Expr::Var(u.clone()), Expr::int(2)))
        .reduce(Expr::mk_add)?;

    for mult_pow in 0..=2u32 {
        let total_orig_deg = (red_deg + 2 * mult_pow) * g_all;
        if total_orig_deg > limits.max_degree {
            continue;
        }
        let goal_lhs = if mult_pow == 0 {
            red_poly.to_expr()
        } else if mult_pow == 1 {
            Expr::mk_mul(sum_u2.clone(), red_poly.to_expr())
        } else {
            Expr::mk_mul(
                Expr::mk_pow(sum_u2.clone(), Expr::int(mult_pow as i64)),
                red_poly.to_expr(),
            )
        };
        let mul_prob = Problem {
            variables: new_vars.clone(),
            assumptions: vec![],
            goal: Relation {
                lhs: goal_lhs,
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let Some(mul_cert) = crate::sos::prove_inequality_sos_no_homog(
            &mul_prob,
            max_mult_deg,
            (red_deg + 2 * mult_pow).max(max_sos_deg),
            max_sos_vars,
            limits,
        ) else {
            continue;
        };
        if !mul_cert.radical_lifts.is_empty()
            || mul_cert.homogenization.is_some()
            || mul_cert.case_split.is_some()
        {
            continue;
        }
        let mut builder = CertBuilder::new(limits);
        let mut step_remap: Vec<usize> = Vec::with_capacity(mul_cert.steps.len());
        let mut ok = true;
        for rule in &mul_cert.steps {
            let Some(r) = map_rule_exprs(rule, &sub_map, &step_remap) else {
                ok = false;
                break;
            };
            step_remap.push(builder.push_step(r));
        }
        if !ok {
            continue;
        }
        let prod_concl = step_remap[mul_cert.conclusion];
        if mult_pow == 0 {
            let cert = builder.finish(prod_concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
            continue;
        }
        // Derive `S_g = sum v_i^(2*g) > 0` inductively from unit sphere `sum v_i^2 = 1`!
        let sum_sq_expr = problem
            .variables
            .iter()
            .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)))
            .reduce(Expr::mk_add)?;
        let homog_unit = builder.push_step(L0Rule::HomogUnit);
        let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
        let mut power_pos_steps: Vec<usize> = Vec::with_capacity(g_all as usize + 1);
        power_pos_steps.push(one_pos);
        let s1_pos = builder.push_step(L0Rule::PolyIdentity {
            target: sum_sq_expr.clone(),
            base: Some(one_pos),
            ideal_terms: vec![(Expr::int(1), homog_unit)],
        });
        power_pos_steps.push(s1_pos);
        let s1_sq = builder.push_step(L0Rule::MulPos(s1_pos, s1_pos));
        let mut acc_s2 = s1_sq;
        for i in 0..n {
            for j in (i + 1)..n {
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::mk_pow(Expr::Var(problem.variables[i].clone()), Expr::int(2)),
                    Expr::mk_pow(Expr::Var(problem.variables[j].clone()), Expr::int(2)),
                )));
                acc_s2 = builder.push_step(L0Rule::AddNonNeg(acc_s2, sq));
            }
        }
        let inv_n = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::one(),
            BigInt::from(n),
        )));
        let s2_pos = builder.push_step(L0Rule::MulPos(inv_n, acc_s2));
        power_pos_steps.push(s2_pos);
        for m in 3..=g_all {
            let prev = power_pos_steps[(m - 1) as usize];
            let prev2 = power_pos_steps[(m - 2) as usize];
            let mut acc = builder.push_step(L0Rule::MulPos(prev, prev));
            for i in 0..n {
                for j in (i + 1)..n {
                    let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::mk_mul(
                            Expr::mk_pow(
                                Expr::Var(problem.variables[i].clone()),
                                Expr::int((m - 2) as i64),
                            ),
                            Expr::mk_pow(
                                Expr::Var(problem.variables[j].clone()),
                                Expr::int(m as i64),
                            ),
                        ),
                        Expr::mk_mul(
                            Expr::mk_pow(
                                Expr::Var(problem.variables[j].clone()),
                                Expr::int((m - 2) as i64),
                            ),
                            Expr::mk_pow(
                                Expr::Var(problem.variables[i].clone()),
                                Expr::int(m as i64),
                            ),
                        ),
                    )));
                    acc = builder.push_step(L0Rule::AddNonNeg(acc, sq));
                }
            }
            let sm_expr = problem
                .variables
                .iter()
                .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int((2 * m) as i64)))
                .reduce(Expr::mk_add)?;
            let sm_pos = builder.push_step(L0Rule::DivPosFactor {
                product_step: acc,
                pos_factor_step: prev2,
                quotient: sm_expr,
            });
            power_pos_steps.push(sm_pos);
        }
        let mut sg_pos = power_pos_steps[g_all as usize];
        for _ in 1..mult_pow {
            sg_pos = builder.push_step(L0Rule::MulPos(sg_pos, power_pos_steps[g_all as usize]));
        }
        let goal_diff_expr = match problem.goal.op {
            RelOp::Ge => Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone()),
            RelOp::Le => Expr::mk_sub(problem.goal.rhs.clone(), problem.goal.lhs.clone()),
            _ => return None,
        };
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_concl,
            pos_factor_step: sg_pos,
            quotient: goal_diff_expr,
        });
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: Some(verify::Homogenization {
                scale_sum: sum_sq_expr,
                pos_sum_step: None,
                check_origin: true,
            }),
            case_split: None,
            steps: builder.steps,
            denom_guards: vec![],
            conclusion: concl,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Try eliminating a unit-product constraint `a_0 * a_1 * ... * a_{n-1} = k^n` (`a_i > 0`, `k > 0`)
/// via the exact rational parametrization `a_i = u_i / u_{(i+1)%n}` (`u_i > 0`),
/// solving the resulting unconstrained homogeneous inequality via pure-L0 SOS, and
/// back-substituting the polynomial map `u_k = prod_{j=k}^{n-2} a_j` (`u_{n-1} = 1`) in pure L0!
pub fn prove_via_prod_one_param(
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
    let n = problem.variables.len();
    if !(2..=4).contains(&n) || n > max_sos_vars {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Require every variable to be strictly positive (`v_i > 0`).
    let mut var_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos_steps.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    // Require an equality assumption `prod(v_i) = k^n` (exact positive rational `k > 0`, e.g. `1`,
    // `8 = 2^3`, `1/8 = (1/2)^3`, `27 = 3^3`, `16 = 2^4`)!
    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    let mut found_prod_eq: Option<(usize, Poly, BigRational)> = None;
    for (p, &s) in &builder.eq_steps {
        if p.num_terms() != 2 {
            continue;
        }
        // Check `p == c * (prod_poly - K)` or `c * (K - prod_poly)` for rational `K = k^n > 0`.
        let mut prod_coeff: Option<BigRational> = None;
        let mut const_coeff: Option<BigRational> = None;
        for (m, c) in p.terms() {
            if m.degree() == 0 {
                const_coeff = Some(c.clone());
            } else if monom_to_poly(m, limits).as_ref() == Some(&prod_poly) {
                prod_coeff = Some(c.clone());
            }
        }
        if let (Some(pc), Some(cc)) = (prod_coeff, const_coeff)
            && !pc.is_zero()
        {
            let k_pow = -cc / pc;
            if let Some(k_root) = exact_rat_nth_root(&k_pow, n as u32) {
                found_prod_eq = Some((s, p.clone(), k_root));
                break;
            }
        }
    }
    let (_eq_step, eq_poly, k_scale) = found_prod_eq?;

    // Only apply when there are no OTHER non-trivial assumptions besides `v_i > 0` and `prod = k^n`.
    let u_vars: Vec<String> = (0..n).map(|i| format!("__u{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        let next_i = (i + 1) % n;
        let ratio = Expr::mk_div(
            Expr::Var(u_vars[i].clone()),
            Expr::Var(u_vars[next_i].clone()),
        );
        let mapped = if k_scale.is_one() {
            ratio
        } else {
            Expr::mk_mul(Expr::Num(k_scale.clone()), ratio)
        };
        fwd_sub.insert(v.clone(), mapped);
    }

    let mut red_assumps: Vec<Relation> = u_vars
        .iter()
        .map(|u| Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();
    // Skip any extra equality/inequality assumptions for now (keep sound & clean).
    for a in &problem.assumptions {
        let is_var_pos = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero())
            || matches!((&a.lhs, a.op, &a.rhs), (Expr::Num(r), RelOp::Lt | RelOp::Le, Expr::Var(_)) if r.is_zero());
        let is_prod_eq = a.op == RelOp::Eq
            && Poly::from_expr(&a.lhs, limits)
                .ok()
                .and_then(|l| Poly::from_expr(&a.rhs, limits).ok().map(|r| (l, r)))
                .is_some_and(|(l, r)| {
                    l.sub(&r, limits)
                        .ok()
                        .is_some_and(|d| d == eq_poly || d == eq_poly.neg())
                });
        if !is_var_pos && !is_prod_eq {
            // Substitute extra assumptions too!
            red_assumps.push(Relation {
                lhs: a.lhs.substitute(&fwd_sub),
                op: a.op,
                rhs: a.rhs.substitute(&fwd_sub),
            });
            return None; // Only map the clean `v_i > 0, prod = 1` assumptions for exact step remapping.
        }
    }

    /// Simplify each additive summand of `e` via `Poly::rational_from_expr` so nested fractions
    /// like `1/((__u0/__u1)*(1 + __u1/__u2))` become clean `(__u1*__u2)/(__u0*(__u1+__u2))`.
    fn simplify_add_rationals(e: &Expr, limits: PolyLimits) -> Expr {
        fn split_add(e: &Expr, out: &mut Vec<Expr>) {
            match e {
                Expr::Add(a, b) => {
                    split_add(a, out);
                    split_add(b, out);
                }
                _ => out.push(e.clone()),
            }
        }
        let mut terms = Vec::new();
        split_add(e, &mut terms);
        let mut out = Vec::with_capacity(terms.len());
        for t in terms {
            if !t.has_radicals()
                && !t.has_transcendental()
                && let Ok((np, dp)) = Poly::rational_from_expr(&t, limits)
            {
                if dp == Poly::one() {
                    out.push(np.to_expr());
                } else {
                    out.push(Expr::mk_div(np.to_expr(), dp.to_expr()));
                }
            } else {
                out.push(t);
            }
        }
        out.into_iter()
            .reduce(Expr::mk_add)
            .unwrap_or_else(|| e.clone())
    }

    let reduced_prob = Problem {
        variables: u_vars.clone(),
        assumptions: red_assumps.clone(),
        goal: Relation {
            lhs: simplify_add_rationals(&problem.goal.lhs.substitute(&fwd_sub), limits),
            op: problem.goal.op,
            rhs: simplify_add_rationals(&problem.goal.rhs.substitute(&fwd_sub), limits),
        },
    };

    // Also build the **minimal-degree cleared polynomial** `poly_reduced_prob`:
    // Clear `problem.goal` ONCE (`target_poly(a)`), strip excess LCM denominator factors
    // (e.g. `(a+b)*(b+c)*(c+a)` repeated twice in cyclic sums like `ext_334`!), substitute
    // `a_i = u_i / u_{i+1}`, and clear by the exact minimal monomial `M(u) = prod u_i^{max_neg_exp_i}`!
    let poly_reduced_info: Option<(Problem, Poly, Option<Poly>)> = (|| {
        let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
        let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
        let raw = nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?;
        let raw_target_p = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => raw,
            RelOp::Le | RelOp::Lt => raw.neg(),
            _ => return None,
        };
        let mut lcm_probe = CertBuilder::new(limits);
        lcm_probe.seed_assumptions(problem);
        let (target_p, lcm_pos_step) = crate::sos::strip_lcm_excess_factor(
            &mut lcm_probe,
            &problem.goal.lhs,
            &problem.goal.rhs,
            &dl,
            &dr,
            &raw_target_p,
            limits,
        );
        let stripped_factor_orig = if lcm_pos_step.is_some() && target_p != raw_target_p {
            crate::constraint_homog::exact_poly_div(&raw_target_p, &target_p, limits)
        } else {
            None
        };
        // For each term `c * prod a_i^{e_i}`, substituting `a_i = u_i / u_{(i+1)%n}` gives
        // exponent `e_i - e_{(i-1)%n}` on `u_i`. Compute `shift[i] = max(0, max_term(e_{(i-1)%n} - e_i))`!
        let mut shift = vec![0i32; n];
        for m in target_p.terms().keys() {
            for i in 0..n {
                let prev = (i + n - 1) % n;
                let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
                let ep = m
                    .powers()
                    .get(&problem.variables[prev])
                    .copied()
                    .unwrap_or(0) as i32;
                let need = ep - ei;
                if need > shift[i] {
                    shift[i] = need;
                }
            }
        }
        let mut cleared_u = Poly::zero();
        for (m, c) in target_p.terms() {
            let scaled_c = if k_scale.is_one() {
                c.clone()
            } else {
                c * k_scale.pow(m.degree() as i32)
            };
            let mut t = Poly::constant(scaled_c);
            for i in 0..n {
                let prev = (i + n - 1) % n;
                let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
                let ep = m
                    .powers()
                    .get(&problem.variables[prev])
                    .copied()
                    .unwrap_or(0) as i32;
                let exp_u = (ei - ep + shift[i]) as u32;
                if exp_u > 0 {
                    t = t
                        .mul(&Poly::var(&u_vars[i]).pow(exp_u, limits).ok()?, limits)
                        .ok()?;
                }
            }
            cleared_u = cleared_u.add(&t, limits).ok()?;
        }
        let mut monom_u = Poly::one();
        for (i, &sh) in shift.iter().enumerate() {
            if sh > 0 {
                monom_u = monom_u
                    .mul(&Poly::var(&u_vars[i]).pow(sh as u32, limits).ok()?, limits)
                    .ok()?;
            }
        }
        let p_op = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
            RelOp::Gt
        } else {
            RelOp::Ge
        };
        let p_prob = Problem {
            variables: u_vars.clone(),
            assumptions: red_assumps,
            goal: Relation {
                lhs: cleared_u.to_expr(),
                op: p_op,
                rhs: Expr::int(0),
            },
        };
        Some((p_prob, monom_u, stripped_factor_orig))
    })();

    // Back-substitution map:
    // `__u_{n-1} = 1`, `__u_k = (a_k/k) * (a_{k+1}/k) * ... * (a_{n-2}/k)` for `k < n - 1`!
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    back_sub.insert(u_vars[n - 1].clone(), Expr::int(1));
    let inv_k = k_scale.recip();
    for k in (0..n - 1).rev() {
        let term_k = if k_scale.is_one() {
            Expr::Var(problem.variables[k].clone())
        } else {
            Expr::mk_mul(
                Expr::Num(inv_k.clone()),
                Expr::Var(problem.variables[k].clone()),
            )
        };
        let expr_k = if k == n - 2 {
            term_k
        } else {
            Expr::mk_mul(term_k, back_sub[&u_vars[k + 1]].clone())
        };
        back_sub.insert(u_vars[k].clone(), expr_k);
    }

    if crate::search::deadline_exceeded() {
        return None;
    }

    // 1. Try minimal-degree cleared polynomial form via fast Buffalo Way, sparse Newton SOS,
    //    `C_n`/`S_n` symmetry SOS (up to deg 10 for 4 vars, deg 12 for 3 vars), SOS, and SOS Buffalo Way!
    if let Some((ref p_prob, ref monom_u, ref stripped_orig)) = poly_reduced_info {
        let p_is_homog = Poly::from_expr(&p_prob.goal.lhs, limits)
            .ok()
            .and_then(|p| p.is_homogeneous())
            .is_some();
        let eff_sos_deg = if n <= 3 && p_is_homog {
            max_sos_deg.max(12)
        } else if n == 4 && p_is_homog {
            max_sos_deg.max(10)
        } else {
            max_sos_deg
        };
        let p_cert = prove_via_buffalo_way(p_prob, false, limits)
            .or_else(|| {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                crate::sos::prove_via_sparse_newton_sos(p_prob, limits)
            })
            .or_else(|| {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(1200),
                );
                crate::sparse_sos::prove_via_symmetry_sos(p_prob, limits)
            })
            .or_else(|| {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(1200),
                );
                prove_inequality_sos(p_prob, max_mult_deg, eff_sos_deg, max_sos_vars, limits)
            })
            .or_else(|| {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                prove_via_buffalo_way(p_prob, true, limits)
            });
        if let Some(cert) = p_cert
            && cert.homogenization.is_none()
            && cert.radical_lifts.is_empty()
            && let Some(full) = replay_prod_one_poly_cert_ext(
                problem,
                p_prob,
                &cert,
                &back_sub,
                monom_u,
                stripped_orig.as_ref(),
                &eq_poly,
                &[],
                limits,
            )
        {
            return Some(full);
        }
    }

    if crate::search::deadline_exceeded() {
        return None;
    }

    // 2. Fallback: rational form via Titu / Complement-Titu / Sparse Newton SOS / Symmetry SOS!
    let sub_cert = prove_via_titu_cauchy(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        prove_via_complement_titu(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        crate::sos::prove_via_sparse_newton_sos(&reduced_prob, limits)
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits)
    })?;
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_prod_one_cert(
        problem,
        &reduced_prob,
        &sub_cert,
        &back_sub,
        &eq_poly,
        &[],
        limits,
    )
}

#[allow(clippy::too_many_arguments)]
fn replay_prod_one_poly_cert(
    problem: &Problem,
    poly_prob: &Problem,
    sub_cert: &ProofCert,
    back_sub: &BTreeMap<String, Expr>,
    monom_u: &Poly,
    eq_poly: &Poly,
    extra_assump_orig_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    replay_prod_one_poly_cert_ext(
        problem,
        poly_prob,
        sub_cert,
        back_sub,
        monom_u,
        None,
        eq_poly,
        extra_assump_orig_indices,
        limits,
    )
}

#[allow(clippy::too_many_arguments)]
fn replay_prod_one_poly_cert_ext(
    problem: &Problem,
    poly_prob: &Problem,
    sub_cert: &ProofCert,
    back_sub: &BTreeMap<String, Expr>,
    monom_u: &Poly,
    stripped_orig: Option<&Poly>,
    eq_poly: &Poly,
    extra_assump_orig_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(back_sub);
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_assump_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_prod_one_poly_cert_ext(
            &nonneg_prob,
            poly_prob,
            &cs.nonneg_branch,
            back_sub,
            monom_u,
            stripped_orig,
            eq_poly,
            &next_extra,
            limits,
        )?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_prod_one_poly_cert_ext(
            &nonpos_prob,
            poly_prob,
            &cs.nonpos_branch,
            back_sub,
            monom_u,
            stripped_orig,
            eq_poly,
            &next_extra,
            limits,
        )?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos_steps.push(*builder.pos_steps.get(&Poly::var(v))?);
    }
    let eq_step = *builder.eq_steps.get(eq_poly)?;
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut u_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for u_name in &poly_prob.variables {
        u_pos_steps.push(builder.prove_pos(back_sub.get(u_name)?)?);
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n {
                    u_pos_steps[*idx]
                } else {
                    let orig_idx = *extra_assump_orig_indices.get(*idx - n)?;
                    builder.push_step(L0Rule::Assume(orig_idx))
                }
            }
            other => {
                let r = map_rule_exprs(other, back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let sub_concl_step = step_remap[sub_cert.conclusion];

    // `sub_concl_step` proves `cleared_u(back_sub) >= 0`, which equals `monom_u(back_sub) * target_poly (mod eq_poly)`!
    let sub_proved_poly = Poly::from_expr(&poly_prob.goal.lhs.substitute(back_sub), limits).ok()?;
    let m_sub = Poly::from_expr(&monom_u.to_expr().substitute(back_sub), limits).ok()?;
    let m_pos = builder.prove_pos(&m_sub.to_expr())?;

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let raw_target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };
    let (target_poly, stripped_pos_step) = if let Some(sf) = stripped_orig {
        let stripped_t = crate::constraint_homog::exact_poly_div(&raw_target_poly, sf, limits)?;
        let sf_pos = builder.prove_pos(&sf.to_expr())?;
        (stripped_t, Some(sf_pos))
    } else {
        (raw_target_poly.clone(), None)
    };

    let wanted = m_sub.mul(&target_poly, limits).ok()?;
    let diff = wanted.sub(&sub_proved_poly, limits).ok()?;
    let ideal_terms = if diff.is_zero() {
        vec![]
    } else {
        let q = crate::constraint_homog::exact_poly_div(&diff, eq_poly, limits)
            .or_else(|| exact_div_by_prod_minus_one(&diff, eq_poly, limits))?;
        vec![(q.to_expr(), eq_step)]
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted.to_expr(),
        base: Some(sub_concl_step),
        ideal_terms,
    });
    let mut concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: m_pos,
        quotient: target_poly.to_expr(),
    });
    if let Some(sf_pos) = stripped_pos_step {
        let mul_s = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
            builder.push_step(L0Rule::MulPos(concl, sf_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(concl, sf_pos))
        };
        concl = builder.push_step(L0Rule::PolyIdentity {
            target: raw_target_poly.to_expr(),
            base: Some(mul_s),
            ideal_terms: vec![],
        });
    }
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn replay_prod_one_cert(
    problem: &Problem,
    reduced_prob: &Problem,
    sub_cert: &ProofCert,
    back_sub: &BTreeMap<String, Expr>,
    eq_poly: &Poly,
    extra_assump_orig_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(back_sub);
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_assump_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_prod_one_cert(
            &nonneg_prob,
            reduced_prob,
            &cs.nonneg_branch,
            back_sub,
            eq_poly,
            &next_extra,
            limits,
        )?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_prod_one_cert(
            &nonpos_prob,
            reduced_prob,
            &cs.nonpos_branch,
            back_sub,
            eq_poly,
            &next_extra,
            limits,
        )?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos_steps.push(*builder.pos_steps.get(&Poly::var(v))?);
    }
    let eq_step = *builder.eq_steps.get(eq_poly)?;

    // Guard all denominators of the original problem.
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut u_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for u_name in &reduced_prob.variables {
        u_pos_steps.push(builder.prove_pos(back_sub.get(u_name)?)?);
    }

    // Replay `sub_cert.steps` into `builder` under `back_sub`!
    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n {
                    u_pos_steps[*idx]
                } else {
                    let orig_idx = *extra_assump_orig_indices.get(*idx - n)?;
                    builder.push_step(L0Rule::Assume(orig_idx))
                }
            }
            other => {
                let r = map_rule_exprs(other, back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let sub_concl_step = step_remap[sub_cert.conclusion];

    // Compute the polynomial proved by `sub_concl_step` (i.e. `reduced_prob`'s cleared goal under `back_sub`)
    // AND `problem`'s cleared `target_poly`.
    let (r_nl, r_dl) = Poly::rational_from_expr(&reduced_prob.goal.lhs, limits).ok()?;
    let (r_nr, r_dr) = Poly::rational_from_expr(&reduced_prob.goal.rhs, limits).ok()?;
    let r_raw = r_nl
        .mul(&r_dr, limits)
        .ok()?
        .sub(&r_nr.mul(&r_dl, limits).ok()?, limits)
        .ok()?;
    let r_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => r_raw,
        RelOp::Le | RelOp::Lt => r_raw.neg(),
        _ => return None,
    };
    let sub_proved_poly = Poly::from_expr(&r_target.to_expr().substitute(back_sub), limits).ok()?;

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

    let d_orig = dl.mul(&dr, limits).ok()?;
    let d_red_sub = Poly::from_expr(
        &r_dl.mul(&r_dr, limits).ok()?.to_expr().substitute(back_sub),
        limits,
    )
    .ok()?;

    // Prove `d_orig > 0` and `d_red_sub > 0`!
    let d_orig_pos = builder.prove_pos(&d_orig.to_expr())?;
    let d_red_pos = builder.prove_pos(&d_red_sub.to_expr())?;

    // Multiply `sub_concl_step` by `d_orig > 0` -> proves `d_orig * sub_proved_poly >= 0` (or `> 0`)!
    let lhs_prod_step = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
        builder.push_step(L0Rule::MulPos(d_orig_pos, sub_concl_step))
    } else {
        builder.push_step(L0Rule::MulNonNeg(d_orig_pos, sub_concl_step))
    };

    let wanted_prod = d_red_sub.mul(&target_poly, limits).ok()?;
    let have_prod = d_orig.mul(&sub_proved_poly, limits).ok()?;
    let diff = wanted_prod.sub(&have_prod, limits).ok()?;

    let ideal_terms = if diff.is_zero() {
        vec![]
    } else {
        let q_poly = crate::constraint_homog::exact_poly_div(&diff, eq_poly, limits)
            .or_else(|| exact_div_by_prod_minus_one(&diff, eq_poly, limits))?;
        vec![(q_poly.to_expr(), eq_step)]
    };

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_prod.to_expr(),
        base: Some(lhs_prod_step),
        ideal_terms,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: d_red_pos,
        quotient: target_poly.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Exact polynomial division `diff / eq_poly` where `eq_poly = +/-(M - 1)` (`M` is a monomial).
fn exact_div_by_prod_minus_one(diff: &Poly, eq_poly: &Poly, limits: PolyLimits) -> Option<Poly> {
    if eq_poly.num_terms() != 2 {
        return None;
    }
    let c0 = eq_poly.terms().get(&expr::Monomial::one())?;
    let (m_mon, c1) = eq_poly
        .terms()
        .iter()
        .find(|(m, _)| **m != expr::Monomial::one())?;
    if c1.is_zero() || c0.is_zero() {
        return None;
    }
    let k_val = -c0 / c1;
    let mut rem = diff.clone();
    let mut quot = Poly::zero();
    for _ in 0..32 {
        let mut changed = false;
        let mut next_rem = Poly::zero();
        for (tm, tc) in rem.terms() {
            if let Some(sub_m) = monom_div(tm, m_mon) {
                changed = true;
                let sub_p = monom_to_poly(&sub_m, limits)?;
                quot = quot.add(&sub_p.scale(&(tc / c1)), limits).ok()?;
                next_rem = next_rem.add(&sub_p.scale(&(tc * &k_val)), limits).ok()?;
            } else {
                let tp = monom_to_poly(tm, limits)?;
                next_rem = next_rem.add(&tp.scale(tc), limits).ok()?;
            }
        }
        rem = next_rem;
        if !changed || rem.is_zero() {
            break;
        }
    }
    if rem.is_zero() { Some(quot) } else { None }
}

fn monom_div(a: &expr::Monomial, b: &expr::Monomial) -> Option<expr::Monomial> {
    let mut out = a.powers().clone();
    for (v, &eb) in b.powers() {
        let ea = *out.get(v)?;
        if ea < eb {
            return None;
        }
        if ea == eb {
            out.remove(v);
        } else {
            out.insert(v.clone(), ea - eb);
        }
    }
    Some(expr::Monomial::from_powers(out))
}

fn monom_to_poly(m: &expr::Monomial, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::one();
    for (v, &e) in m.powers() {
        p = p.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
    }
    Some(p)
}

fn map_rule_exprs(
    rule: &L0Rule,
    sub_map: &BTreeMap<String, Expr>,
    step_remap: &[usize],
) -> Option<L0Rule> {
    Some(match rule {
        L0Rule::Assume(_) => return None,
        L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
        L0Rule::ConstZero => L0Rule::ConstZero,
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.substitute(sub_map)),
        L0Rule::AddNonNeg(a, b) => L0Rule::AddNonNeg(step_remap[*a], step_remap[*b]),
        L0Rule::MulNonNeg(a, b) => L0Rule::MulNonNeg(step_remap[*a], step_remap[*b]),
        L0Rule::MulPos(a, b) => L0Rule::MulPos(step_remap[*a], step_remap[*b]),
        L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(step_remap[*a]),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.substitute(sub_map),
            base: base.map(|b| step_remap[b]),
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, id)| (h.substitute(sub_map), step_remap[*id]))
                .collect(),
        },
        L0Rule::InvertPos(a) => L0Rule::InvertPos(step_remap[*a]),
        L0Rule::InvertNeg(a) => L0Rule::InvertNeg(step_remap[*a]),
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: step_remap[*product_step],
            pos_factor_step: step_remap[*pos_factor_step],
            quotient: quotient.substitute(sub_map),
        },
        L0Rule::NonNegSquareDiff {
            lhs_nonneg,
            rhs_nonneg,
            sq_diff,
        } => L0Rule::NonNegSquareDiff {
            lhs_nonneg: step_remap[*lhs_nonneg],
            rhs_nonneg: step_remap[*rhs_nonneg],
            sq_diff: step_remap[*sq_diff],
        },
        L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) => return None,
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    })
}

/// Simplify an additive sum of rational terms modulo `prod(vars) = 1` (by dividing out any
/// full factor of `prod(vars)` from each term's numerator or denominator).
fn simplify_sum_mod_prod_one(e: &Expr, vars: &[String], limits: PolyLimits) -> Expr {
    fn split_add(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                split_add(a, out);
                split_add(b, out);
            }
            _ => out.push(e.clone()),
        }
    }
    let prod_mon = expr::Monomial::from_powers(vars.iter().map(|v| (v.clone(), 1u32)).collect());
    let mut terms = Vec::new();
    split_add(e, &mut terms);
    let mut out_terms = Vec::with_capacity(terms.len());
    for t in terms {
        if let Ok((mut np, mut dp)) = Poly::rational_from_expr(&t, limits) {
            while !np.is_zero() && np.terms().keys().all(|m| monom_div(m, &prod_mon).is_some()) {
                let mut next_np = Poly::zero();
                let mut ok = true;
                for (m, c) in np.terms() {
                    if let Some(dm) = monom_div(m, &prod_mon)
                        && let Some(mp) = monom_to_poly(&dm, limits)
                        && let Ok(acc) = next_np.add(&mp.scale(c), limits)
                    {
                        next_np = acc;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    np = next_np;
                } else {
                    break;
                }
            }
            while !dp.is_zero()
                && dp != Poly::one()
                && dp.terms().keys().all(|m| monom_div(m, &prod_mon).is_some())
            {
                let mut next_dp = Poly::zero();
                let mut ok = true;
                for (m, c) in dp.terms() {
                    if let Some(dm) = monom_div(m, &prod_mon)
                        && let Some(mp) = monom_to_poly(&dm, limits)
                        && let Ok(acc) = next_dp.add(&mp.scale(c), limits)
                    {
                        next_dp = acc;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    dp = next_dp;
                } else {
                    break;
                }
            }
            let simp = if dp == Poly::one() {
                np.to_expr()
            } else {
                Expr::mk_div(np.to_expr(), dp.to_expr())
            };
            out_terms.push(simp);
        } else {
            out_terms.push(t);
        }
    }
    let mut acc = out_terms.remove(0);
    for t in out_terms {
        acc = Expr::mk_add(acc, t);
    }
    acc
}

/// Pure-L0 reciprocal substitution for `a_0 * ... * a_{n-1} = 1` (`a_i > 0`):
/// substitutes `a_i = 1 / __r_i` (`__r_i > 0`, `prod __r_i = 1`), simplifies terms modulo `prod __r_i = 1`
/// (e.g., IMO 1995 P2 `1/(a^3*(b+c))` -> `x^2/(y+z)`!), solves via Titu / Complement Titu / SOS,
/// and back-substitutes the pure polynomial map `__r_i = prod_{j != i} a_j` in 100% pure L0!
pub fn prove_via_prod_one_recip(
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
    let n = problem.variables.len();
    if !(3..=4).contains(&n) || n > max_sos_vars {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut var_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos_steps.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_poly.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_poly, limits).ok()?;
    let (eq_step, eq_poly) = if let Some(&s) = builder.eq_steps.get(&eq_p_pos) {
        (s, eq_p_pos)
    } else if let Some(&s) = builder.eq_steps.get(&eq_p_neg) {
        (s, eq_p_neg)
    } else {
        return None;
    };

    // Only trigger when problem has only `v_i > 0` and `prod = 1` assumptions (keeps back-sub clean).
    if problem.assumptions.len() != n + 1 {
        return None;
    }

    let r_vars: Vec<String> = (0..n).map(|i| format!("__rp{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        fwd_sub.insert(
            v.clone(),
            Expr::mk_div(Expr::int(1), Expr::Var(r_vars[i].clone())),
        );
    }

    let mut red_assumps: Vec<Relation> = r_vars
        .iter()
        .map(|rv| Relation {
            lhs: Expr::Var(rv.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();
    let mut r_prod_expr = Expr::Var(r_vars[0].clone());
    for rv in &r_vars[1..] {
        r_prod_expr = Expr::mk_mul(r_prod_expr, Expr::Var(rv.clone()));
    }
    red_assumps.push(Relation {
        lhs: r_prod_expr,
        op: RelOp::Eq,
        rhs: Expr::int(1),
    });

    let red_lhs =
        simplify_sum_mod_prod_one(&problem.goal.lhs.substitute(&fwd_sub), &r_vars, limits);
    let red_rhs =
        simplify_sum_mod_prod_one(&problem.goal.rhs.substitute(&fwd_sub), &r_vars, limits);
    let reduced_prob = Problem {
        variables: r_vars.clone(),
        assumptions: red_assumps,
        goal: Relation {
            lhs: red_lhs,
            op: problem.goal.op,
            rhs: red_rhs,
        },
    };

    if crate::search::deadline_exceeded() {
        return None;
    }

    let eff_sos_deg = if n <= 4 {
        max_sos_deg.max(10)
    } else {
        max_sos_deg
    };
    let sub_cert = prove_via_titu_cauchy(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        prove_via_complement_titu(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        crate::sos::prove_via_sparse_newton_sos(&reduced_prob, limits)
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits)
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        prove_inequality_sos(
            &reduced_prob,
            max_mult_deg,
            eff_sos_deg,
            max_sos_vars,
            limits,
        )
    })
    .or_else(|| {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            eff_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if sub_cert.homogenization.is_some()
        || !sub_cert.radical_lifts.is_empty()
        || sub_cert.case_split.is_some()
    {
        return None;
    }

    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Polynomial back-substitution: `__rp_i = prod_{j != i} a_j` (strictly positive!).
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for (i, rv) in r_vars.iter().enumerate() {
        let mut e_opt: Option<Expr> = None;
        let mut s_opt: Option<usize> = None;
        for (j, v) in problem.variables.iter().enumerate() {
            if j == i {
                continue;
            }
            e_opt = Some(match e_opt {
                None => Expr::Var(v.clone()),
                Some(prev) => Expr::mk_mul(prev, Expr::Var(v.clone())),
            });
            s_opt = Some(match s_opt {
                None => var_pos_steps[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, var_pos_steps[j])),
            });
        }
        back_sub.insert(rv.clone(), e_opt?);
        r_pos_steps.push(s_opt?);
    }

    // Prove `prod(__rp_i) - 1 = (prod a_i)^{n-1} - 1 = 0` from `eq_poly` (`prod a_i - 1 = 0`)!
    let r_prod_sub = prod_poly
        .pow((n - 1) as u32, limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let q_rprod = exact_div_by_prod_minus_one(&r_prod_sub, &eq_poly, limits)?;
    let r_prod_eq_step = builder.push_step(L0Rule::PolyIdentity {
        target: r_prod_sub.to_expr(),
        base: None,
        ideal_terms: vec![(q_rprod.to_expr(), eq_step)],
    });

    // Replay every step of `sub_cert` under `back_sub`!
    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n {
                    r_pos_steps[*idx]
                } else if *idx == n {
                    r_prod_eq_step
                } else {
                    return None;
                }
            }
            other => {
                let r_mapped = map_rule_exprs(other, &back_sub, &step_remap)?;
                builder.push_step(r_mapped)
            }
        };
        step_remap.push(mapped);
    }
    let sub_concl_step = step_remap[sub_cert.conclusion];

    // Compute back-substituted polynomial of `reduced_prob.goal` vs `problem.goal`!
    let (rnl, rdl) = Poly::rational_from_expr(&reduced_prob.goal.lhs, limits).ok()?;
    let (rnr, rdr) = Poly::rational_from_expr(&reduced_prob.goal.rhs, limits).ok()?;
    let red_raw = rnl
        .mul(&rdr, limits)
        .ok()?
        .sub(&rnr.mul(&rdl, limits).ok()?, limits)
        .ok()?;
    let red_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => red_raw,
        RelOp::Le | RelOp::Lt => red_raw.neg(),
        _ => return None,
    };
    let sub_proved_poly =
        Poly::from_expr(&red_target.to_expr().substitute(&back_sub), limits).ok()?;
    let d_red_sub = Poly::from_expr(
        &rdl.mul(&rdr, limits).ok()?.to_expr().substitute(&back_sub),
        limits,
    )
    .ok()?;

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => orig_raw,
        RelOp::Le | RelOp::Lt => orig_raw.neg(),
        _ => return None,
    };
    let d_orig = dl.mul(&dr, limits).ok()?;

    let d_orig_pos = builder.prove_pos(&d_orig.to_expr())?;
    let d_red_pos = builder.prove_pos(&d_red_sub.to_expr())?;

    let lhs_prod_step = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
        builder.push_step(L0Rule::MulPos(d_orig_pos, sub_concl_step))
    } else {
        builder.push_step(L0Rule::MulNonNeg(d_orig_pos, sub_concl_step))
    };

    // Match `d_red_sub * target_poly` and `d_orig * sub_proved_poly` modulo `prod - 1`
    // (note: `simplify_sum_mod_prod_one` may have divided by a power of `prod`, so multiply by `prod^k` if needed;
    // both `d_red_sub * target_poly` and `d_orig * sub_proved_poly` agree modulo `prod - 1`!).
    let wanted_prod = d_red_sub.mul(&target_poly, limits).ok()?;
    let have_prod = d_orig.mul(&sub_proved_poly, limits).ok()?;
    let diff = wanted_prod.sub(&have_prod, limits).ok()?;
    let ideal_terms = if diff.is_zero() {
        vec![]
    } else {
        let q_poly = exact_div_by_prod_minus_one(&diff, &eq_poly, limits)?;
        vec![(q_poly.to_expr(), eq_step)]
    };

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_prod.to_expr(),
        base: Some(lhs_prod_step),
        ideal_terms,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: d_red_pos,
        quotient: target_poly.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Build the degree-halved subgoal for `StepAction::Substitute { kind: "even_power" }`.
pub(crate) fn step_build_even_power(
    problem: &Problem,
    _limits: PolyLimits,
) -> Option<(Problem, Vec<usize>, Vec<Option<usize>>)> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt | RelOp::Eq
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
    let n = problem.variables.len();
    if n == 0 || n > 6 {
        return None;
    }
    let var_map: BTreeMap<String, String> = problem
        .variables
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), format!("__ev{i}")))
        .collect();
    let var_divs: BTreeMap<String, u32> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), 2u32))
        .collect();
    let new_lhs = replace_even_powers(&problem.goal.lhs, &var_map, &var_divs)?;
    let new_rhs = replace_even_powers(&problem.goal.rhs, &var_map, &var_divs)?;

    // Check if any original assumption gives strict positivity `v_i > 0`.
    let mut strict_var_orig: Vec<Option<usize>> = vec![None; n];
    let mut extra_orig: Vec<usize> = Vec::new();
    let mut extra_rels: Vec<Relation> = Vec::new();

    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && let Some(pos) = problem.variables.iter().position(|pv| pv == v)
        {
            strict_var_orig[pos] = Some(orig_i);
            continue;
        }
        if let (Expr::Var(v), RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && problem.variables.contains(v)
        {
            // Redundant with `v^2 >= 0`.
            continue;
        }
        let al = replace_even_powers(&a.lhs, &var_map, &var_divs)?;
        let ar = replace_even_powers(&a.rhs, &var_map, &var_divs)?;
        extra_orig.push(orig_i);
        extra_rels.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
    }

    let new_vars: Vec<String> = (0..n).map(|i| format!("__ev{i}")).collect();
    let mut new_assumps: Vec<Relation> = Vec::with_capacity(n + extra_rels.len());
    for (i, ev) in new_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(ev.clone()),
            op: if strict_var_orig[i].is_some() {
                RelOp::Gt
            } else {
                RelOp::Ge
            },
            rhs: Expr::int(0),
        });
    }
    new_assumps.extend(extra_rels);

    let sub_prob = Problem {
        variables: new_vars,
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    Some((sub_prob, extra_orig, strict_var_orig))
}

/// Replay a child certificate for `step_build_even_power` into a pure-L0 `ProofCert`.
pub(crate) fn step_compose_even_power(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, extra_orig, strict_var_orig) = step_build_even_power(problem, limits)?;
    let mut sub_map: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        sub_map.insert(
            format!("__ev{i}"),
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)),
        );
    }
    replay_even_power_with_strict(
        problem,
        child_cert,
        &sub_map,
        &extra_orig,
        &strict_var_orig,
        limits,
    )
}

fn replay_even_power_with_strict(
    problem: &Problem,
    sub_cert: &ProofCert,
    sub_map: &BTreeMap<String, Expr>,
    extra_assump_orig_indices: &[usize],
    strict_var_orig: &[Option<usize>],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(sub_map);
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_assump_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_even_power_with_strict(
            &nonneg_prob,
            &cs.nonneg_branch,
            sub_map,
            &next_extra,
            strict_var_orig,
            limits,
        )?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_even_power_with_strict(
            &nonpos_prob,
            &cs.nonpos_branch,
            sub_map,
            &next_extra,
            strict_var_orig,
            limits,
        )?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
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

    let mut builder = CertBuilder::new(limits);
    let mut sq_steps: Vec<usize> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        if let Some(orig_pos_idx) = strict_var_orig[i] {
            let vp = builder.push_step(L0Rule::Assume(orig_pos_idx));
            sq_steps.push(builder.push_step(L0Rule::MulPos(vp, vp)));
        } else {
            sq_steps.push(builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone()))));
        }
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n {
                    sq_steps[*idx]
                } else {
                    let orig_idx = *extra_assump_orig_indices.get(*idx - n)?;
                    builder.push_step(L0Rule::Assume(orig_idx))
                }
            }
            other => {
                let r = map_rule_exprs(other, sub_map, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let mut denom_guards = Vec::new();
    for (g_expr, g_step) in &sub_cert.denom_guards {
        denom_guards.push((g_expr.substitute(sub_map), step_remap[*g_step]));
    }
    let homogenization = sub_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.substitute(sub_map),
            pos_sum_step: h.pos_sum_step.map(|s| step_remap[s]),
            check_origin: h.check_origin,
        });
    let concl = step_remap[sub_cert.conclusion];
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards,
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Build the unconstrained homogeneous subgoal for `prod(a_i) = 1` (`a_i = u_i / u_{i+1}`).
/// When `poly_mode` is true, returns the cleared minimal-degree polynomial subgoal;
/// when false, returns the rational subgoal (ideal for chaining with Titu / CauchyHolder).
pub(crate) type ProdOneStepPlan = (Problem, BTreeMap<String, Expr>, Poly, Option<Poly>);

pub(crate) fn step_build_prod_one(
    problem: &Problem,
    poly_mode: bool,
    limits: PolyLimits,
) -> Option<ProdOneStepPlan> {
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
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    for v in &problem.variables {
        builder.pos_steps.get(&Poly::var(v))?;
    }

    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_poly.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_poly, limits).ok()?;
    let eq_poly = if builder.eq_steps.contains_key(&eq_p_pos) {
        eq_p_pos
    } else if builder.eq_steps.contains_key(&eq_p_neg) {
        eq_p_neg
    } else {
        return None;
    };

    let u_vars: Vec<String> = (0..n).map(|i| format!("__u{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        let next_i = (i + 1) % n;
        fwd_sub.insert(
            v.clone(),
            Expr::mk_div(
                Expr::Var(u_vars[i].clone()),
                Expr::Var(u_vars[next_i].clone()),
            ),
        );
    }

    let red_assumps: Vec<Relation> = u_vars
        .iter()
        .map(|u| Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();

    for a in &problem.assumptions {
        let is_var_pos = matches!(
            (&a.lhs, a.op, &a.rhs),
            (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero()
        );
        let is_prod_eq = a.op == RelOp::Eq
            && Poly::from_expr(&a.lhs, limits)
                .ok()
                .and_then(|l| Poly::from_expr(&a.rhs, limits).ok().map(|r| (l, r)))
                .is_some_and(|(l, r)| {
                    l.sub(&r, limits)
                        .ok()
                        .is_some_and(|d| d == eq_poly || d == eq_poly.neg())
                });
        if !is_var_pos && !is_prod_eq {
            return None;
        }
    }

    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    back_sub.insert(u_vars[n - 1].clone(), Expr::int(1));
    for k in (0..n - 1).rev() {
        let expr_k = if k == n - 2 {
            Expr::Var(problem.variables[k].clone())
        } else {
            Expr::mk_mul(
                Expr::Var(problem.variables[k].clone()),
                back_sub[&u_vars[k + 1]].clone(),
            )
        };
        back_sub.insert(u_vars[k].clone(), expr_k);
    }

    if !poly_mode {
        let reduced_prob = Problem {
            variables: u_vars,
            assumptions: red_assumps,
            goal: Relation {
                lhs: problem.goal.lhs.substitute(&fwd_sub),
                op: problem.goal.op,
                rhs: problem.goal.rhs.substitute(&fwd_sub),
            },
        };
        return Some((reduced_prob, back_sub, eq_poly, None));
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_p = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };
    let mut shift = vec![0i32; n];
    for m in target_p.terms().keys() {
        for i in 0..n {
            let prev = (i + n - 1) % n;
            let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
            let ep = m
                .powers()
                .get(&problem.variables[prev])
                .copied()
                .unwrap_or(0) as i32;
            let need = ep - ei;
            if need > shift[i] {
                shift[i] = need;
            }
        }
    }
    let mut cleared_u = Poly::zero();
    for (m, c) in target_p.terms() {
        let mut t = Poly::constant(c.clone());
        for i in 0..n {
            let prev = (i + n - 1) % n;
            let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
            let ep = m
                .powers()
                .get(&problem.variables[prev])
                .copied()
                .unwrap_or(0) as i32;
            let exp_u = (ei - ep + shift[i]) as u32;
            if exp_u > 0 {
                t = t
                    .mul(&Poly::var(&u_vars[i]).pow(exp_u, limits).ok()?, limits)
                    .ok()?;
            }
        }
        cleared_u = cleared_u.add(&t, limits).ok()?;
    }
    let mut monom_u = Poly::one();
    for (i, &sh) in shift.iter().enumerate() {
        if sh > 0 {
            monom_u = monom_u
                .mul(&Poly::var(&u_vars[i]).pow(sh as u32, limits).ok()?, limits)
                .ok()?;
        }
    }
    let p_op = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
        RelOp::Gt
    } else {
        RelOp::Ge
    };
    let p_prob = Problem {
        variables: u_vars,
        assumptions: red_assumps,
        goal: Relation {
            lhs: cleared_u.to_expr(),
            op: p_op,
            rhs: Expr::int(0),
        },
    };
    Some((p_prob, back_sub, eq_poly, Some(monom_u)))
}

/// Replay a child certificate for `step_build_prod_one` into a pure-L0 `ProofCert`.
pub(crate) fn step_compose_prod_one(
    problem: &Problem,
    poly_mode: bool,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (sub_prob, back_sub, eq_poly, monom_opt) = step_build_prod_one(problem, poly_mode, limits)?;
    if let Some(monom_u) = monom_opt {
        replay_prod_one_poly_cert(
            problem,
            &sub_prob,
            child_cert,
            &back_sub,
            &monom_u,
            &eq_poly,
            &[],
            limits,
        )
    } else {
        replay_prod_one_cert(
            problem,
            &sub_prob,
            child_cert,
            &back_sub,
            &eq_poly,
            &[],
            limits,
        )
    }
}

// ===========================================================================
// Wave 2: Ravi Triangle Substitution, Cube-Root Lifting & Odd-Orthant Split
// ===========================================================================

/// Simplify polynomial subexpressions inside `e` (including inside `sqrt(...)`, `root(..., k)`,
/// and fraction numerators/denominators) while preserving exact rational equivalence.
fn simplify_expr_polys(e: &Expr, limits: PolyLimits) -> Expr {
    if !e.has_radicals()
        && !e.has_abs()
        && !e.has_transcendental()
        && e.denominators().is_empty()
        && let Ok(p) = Poly::from_expr(e, limits)
    {
        return p.to_expr();
    }
    match e {
        Expr::Num(_) | Expr::Var(_) => e.clone(),
        Expr::Neg(a) => {
            let sa = simplify_expr_polys(a, limits);
            if let Ok(p) = Poly::from_expr(&Expr::mk_neg(sa.clone()), limits) {
                p.to_expr()
            } else {
                Expr::mk_neg(sa)
            }
        }
        Expr::Add(a, b) => Expr::mk_add(
            simplify_expr_polys(a, limits),
            simplify_expr_polys(b, limits),
        ),
        Expr::Sub(a, b) => Expr::mk_sub(
            simplify_expr_polys(a, limits),
            simplify_expr_polys(b, limits),
        ),
        Expr::Mul(a, b) => Expr::mk_mul(
            simplify_expr_polys(a, limits),
            simplify_expr_polys(b, limits),
        ),
        Expr::Div(a, b) => {
            let sa = simplify_expr_polys(a, limits);
            let sb = simplify_expr_polys(b, limits);
            if let (Ok(pa), Ok(pb)) = (Poly::from_expr(&sa, limits), Poly::from_expr(&sb, limits))
                && let Some(c) = pb.as_constant()
                && !c.is_zero()
            {
                return pa.scale(&c.recip()).to_expr();
            }
            Expr::mk_div(sa, sb)
        }
        Expr::Pow(a, b) => Expr::mk_pow(
            simplify_expr_polys(a, limits),
            simplify_expr_polys(b, limits),
        ),
        Expr::Call(name, args) => Expr::Call(
            name.clone(),
            args.iter()
                .map(|a| simplify_expr_polys(a, limits))
                .collect(),
        ),
    }
}

/// Prove a triangle expression `v_j + v_k - v_i > 0` (or `>= 0`) from `builder`'s assumptions,
/// including when implied by ordering assumptions (e.g. `v_j >= v_i` and `v_k > 0`).
fn prove_triangle_side_l0(
    builder: &mut CertBuilder,
    v_j: &str,
    v_k: &str,
    v_i: &str,
    limits: PolyLimits,
) -> Option<(usize, bool)> {
    let target_p = Poly::var(v_j)
        .add(&Poly::var(v_k), limits)
        .ok()?
        .sub(&Poly::var(v_i), limits)
        .ok()?;
    let target_e = target_p.to_expr();
    if let Some(s) = builder.prove_pos(&target_e) {
        return Some((s, true));
    }
    if let Some(s) = builder.prove_nonneg(&target_e) {
        return Some((s, false));
    }
    // Try `(v_j - v_i) + v_k` and `(v_k - v_i) + v_j` (plus transitive `v_j >= v_k >= v_i`).
    for (first, second) in [(v_j, v_k), (v_k, v_j)] {
        let diff_p = Poly::var(first).sub(&Poly::var(v_i), limits).ok()?;
        let diff_s = builder
            .prove_pos(&diff_p.to_expr())
            .map(|s| (s, true))
            .or_else(|| builder.prove_nonneg(&diff_p.to_expr()).map(|s| (s, false)));
        let sec_s = builder
            .prove_pos(&Expr::Var(second.to_string()))
            .map(|s| (s, true))
            .or_else(|| {
                builder
                    .prove_nonneg(&Expr::Var(second.to_string()))
                    .map(|s| (s, false))
            });
        if let (Some((ds, d_strict)), Some((ss, s_strict))) = (diff_s, sec_s) {
            let sum_s = builder.push_step(L0Rule::AddNonNeg(ds, ss));
            let id = builder.push_step(L0Rule::PolyIdentity {
                target: target_e.clone(),
                base: Some(sum_s),
                ideal_terms: vec![],
            });
            return Some((id, d_strict || s_strict));
        }
    }
    // Transitive: `(v_j - v_k) + (v_k - v_i) + v_k` or `(v_k - v_j) + (v_j - v_i) + v_j`.
    for (hi, mid) in [(v_j, v_k), (v_k, v_j)] {
        let d1 = Poly::var(hi).sub(&Poly::var(mid), limits).ok()?;
        let d2 = Poly::var(mid).sub(&Poly::var(v_i), limits).ok()?;
        if let (Some(s1), Some(s2)) = (
            builder.prove_nonneg(&d1.to_expr()),
            builder.prove_nonneg(&d2.to_expr()),
        ) {
            let mid_s = builder
                .prove_pos(&Expr::Var(mid.to_string()))
                .map(|s| (s, true))
                .or_else(|| {
                    builder
                        .prove_nonneg(&Expr::Var(mid.to_string()))
                        .map(|s| (s, false))
                });
            if let Some((ms, m_strict)) = mid_s {
                let s12 = builder.push_step(L0Rule::AddNonNeg(s1, s2));
                let s123 = builder.push_step(L0Rule::AddNonNeg(s12, ms));
                let id = builder.push_step(L0Rule::PolyIdentity {
                    target: target_e.clone(),
                    base: Some(s123),
                    ideal_terms: vec![],
                });
                return Some((id, m_strict));
            }
        }
    }
    None
}

/// Pure-L0 Ravi Triangle Substitution:
/// When assumptions on 3 variables `(a, b, c)` imply `b+c-a, c+a-b, a+b-c > 0` (or `>= 0`),
/// substitutes `a = (__ry + __rz)/2`, `b = (__rz + __rx)/2`, `c = (__rx + __ry)/2` with
/// `__rx, __ry, __rz > 0` (or `>= 0`), simplifies polynomial/radical expressions, solves the
/// reduced problem via `strategy`, and replays the proof back onto `(a, b, c)` via
/// `__rx -> b+c-a`, `__ry -> c+a-b`, `__rz -> a+b-c` in 100% pure L0.
pub fn prove_via_ravi_triangle_subst(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if problem.variables.len() != 3 || problem.variables.iter().any(|v| v.starts_with("__r")) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let (va, vb, vc) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    let (_, sx_strict) = prove_triangle_side_l0(&mut probe, vb, vc, va, limits)?;
    let (_, sy_strict) = prove_triangle_side_l0(&mut probe, vc, va, vb, limits)?;
    let (_, sz_strict) = prove_triangle_side_l0(&mut probe, va, vb, vc, limits)?;

    let r_vars = vec!["__rx".to_string(), "__ry".to_string(), "__rz".to_string()];
    let half = Expr::Num(BigRational::new(BigInt::one(), BigInt::from(2)));
    let mut fwd = BTreeMap::new();
    fwd.insert(
        va.clone(),
        Expr::mk_mul(
            half.clone(),
            Expr::mk_add(Expr::var("__ry"), Expr::var("__rz")),
        ),
    );
    fwd.insert(
        vb.clone(),
        Expr::mk_mul(
            half.clone(),
            Expr::mk_add(Expr::var("__rz"), Expr::var("__rx")),
        ),
    );
    fwd.insert(
        vc.clone(),
        Expr::mk_mul(half, Expr::mk_add(Expr::var("__rx"), Expr::var("__ry"))),
    );

    let mut inv = BTreeMap::new();
    inv.insert(
        "__rx".to_string(),
        Expr::mk_sub(Expr::mk_add(Expr::var(vb), Expr::var(vc)), Expr::var(va)),
    );
    inv.insert(
        "__ry".to_string(),
        Expr::mk_sub(Expr::mk_add(Expr::var(vc), Expr::var(va)), Expr::var(vb)),
    );
    inv.insert(
        "__rz".to_string(),
        Expr::mk_sub(Expr::mk_add(Expr::var(va), Expr::var(vb)), Expr::var(vc)),
    );

    let mut child_assumps: Vec<Relation> = vec![
        Relation {
            lhs: Expr::var("__rx"),
            op: if sx_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
        Relation {
            lhs: Expr::var("__ry"),
            op: if sy_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
        Relation {
            lhs: Expr::var("__rz"),
            op: if sz_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    ];
    let mut extra_orig_indices: Vec<usize> = Vec::new();
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        let sl = simplify_expr_polys(&a.lhs.substitute(&fwd), limits);
        let sr = simplify_expr_polys(&a.rhs.substitute(&fwd), limits);
        // Drop redundant `a > 0` / `b+c-a > 0` inequalities already implied by `__rx, __ry, __rz`.
        if matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !sl.has_radicals()
            && !sr.has_radicals()
            && sl.denominators().is_empty()
            && sr.denominators().is_empty()
            && let (Ok(pl), Ok(pr)) = (Poly::from_expr(&sl, limits), Poly::from_expr(&sr, limits))
            && let Ok(raw) = pl.sub(&pr, limits)
        {
            let diff = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => continue,
            };
            if diff.degree() == 1
                && diff.terms().values().all(Signed::is_positive)
                && diff.terms().get(&expr::Monomial::one()).is_none()
            {
                continue;
            }
        }
        // Keep simplified linear difference `diff >= 0` for clean SOS/Buffalo Way recognition.
        let clean_rel = if matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !sl.has_radicals()
            && !sr.has_radicals()
            && sl.denominators().is_empty()
            && sr.denominators().is_empty()
            && let (Ok(pl), Ok(pr)) = (Poly::from_expr(&sl, limits), Poly::from_expr(&sr, limits))
            && let Ok(raw) = pl.sub(&pr, limits)
        {
            let (diff, op) = match a.op {
                RelOp::Ge => (raw, RelOp::Ge),
                RelOp::Gt => (raw, RelOp::Gt),
                RelOp::Le => (raw.neg(), RelOp::Ge),
                RelOp::Lt => (raw.neg(), RelOp::Gt),
                _ => (raw, a.op),
            };
            Relation {
                lhs: diff.to_expr(),
                op,
                rhs: Expr::int(0),
            }
        } else {
            Relation {
                lhs: sl,
                op: a.op,
                rhs: sr,
            }
        };
        child_assumps.push(clean_rel);
        extra_orig_indices.push(orig_i);
    }

    let child_prob = Problem {
        variables: r_vars,
        assumptions: child_assumps,
        goal: Relation {
            lhs: simplify_expr_polys(&problem.goal.lhs.substitute(&fwd), limits),
            op: problem.goal.op,
            rhs: simplify_expr_polys(&problem.goal.rhs.substitute(&fwd), limits),
        },
    };

    let child_cert = {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2000));
        crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits)
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree,
                    config.max_sos_degree,
                    config.max_sos_vars,
                    limits,
                )
            })
            .or_else(|| match strategy.solve(&child_prob, config) {
                crate::SolveOutcome::Proved(c) => Some(c),
                _ => None,
            })?
    };

    // Collect syntactic radicands of `problem` so mapped `RadicalLift` matches `verify`'s AST replacement.
    let mut orig_radicands: Vec<(Poly, Poly, Expr)> = Vec::new();
    for rad in problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
    {
        if let Ok((rn, rd)) = Poly::rational_from_expr(&rad, limits) {
            orig_radicands.push((rn, rd, rad));
        }
    }

    let cert = replay_ravi_tri_cert(
        problem,
        &child_cert,
        &inv,
        &extra_orig_indices,
        &orig_radicands,
        limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn replay_ravi_tri_cert(
    problem: &Problem,
    child: &ProofCert,
    inv: &BTreeMap<String, Expr>,
    extra_orig_indices: &[usize],
    orig_radicands: &[(Poly, Poly, Expr)],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &child.case_split {
        let mapped_split = cs.split_expr.substitute(inv);
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nn_branch = replay_ravi_tri_cert(
            &nn_prob,
            &cs.nonneg_branch,
            inv,
            &next_extra,
            orig_radicands,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let np_branch = replay_ravi_tri_cert(
            &np_prob,
            &cs.nonpos_branch,
            inv,
            &next_extra,
            orig_radicands,
            limits,
        )?;
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
                nonneg_branch: Box::new(nn_branch),
                nonpos_branch: Box::new(np_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }

    let (va, vb, vc) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let (sx, _) = prove_triangle_side_l0(&mut builder, vb, vc, va, limits)?;
    let (sy, _) = prove_triangle_side_l0(&mut builder, vc, va, vb, limits)?;
    let (sz, _) = prove_triangle_side_l0(&mut builder, va, vb, vc, limits)?;
    let tri_steps = [sx, sy, sz];

    let mut step_remap: Vec<usize> = Vec::with_capacity(child.steps.len());
    for rule in &child.steps {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < 3 {
                    tri_steps[*j]
                } else {
                    let orig_i = *extra_orig_indices.get(*j - 3)?;
                    builder.push_step(L0Rule::Assume(orig_i))
                }
            }
            L0Rule::RadicalNonNeg(idx) => builder.push_step(L0Rule::RadicalNonNeg(*idx)),
            L0Rule::RadicalEq(idx) => builder.push_step(L0Rule::RadicalEq(*idx)),
            other => {
                let r = map_rule_exprs(other, inv, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }

    let mut mapped_lifts: Vec<verify::RadicalLift> = Vec::with_capacity(child.radical_lifts.len());
    for rl in &child.radical_lifts {
        let sub_rad = rl.radicand.substitute(inv);
        let matched_rad = if let Ok((sn, sd)) = Poly::rational_from_expr(&sub_rad, limits) {
            orig_radicands
                .iter()
                .find(|(on, od, _)| {
                    if let (Ok(lhs), Ok(rhs)) = (sn.mul(od, limits), on.mul(&sd, limits)) {
                        lhs == rhs
                    } else {
                        false
                    }
                })
                .map(|(_, _, e)| e.clone())
                .unwrap_or(sub_rad)
        } else {
            sub_rad
        };
        mapped_lifts.push(verify::RadicalLift {
            var: rl.var.clone(),
            radicand: matched_rad,
            nonneg_step: *step_remap.get(rl.nonneg_step)?,
            degree: rl.degree,
        });
    }

    let homogenization = child
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.substitute(inv),
            pos_sum_step: h.pos_sum_step.and_then(|s| step_remap.get(s).copied()),
            check_origin: h.check_origin,
        });
    let denom_guards: Vec<(Expr, usize)> = child
        .denom_guards
        .iter()
        .filter_map(|(e, s)| Some((e.substitute(inv), *step_remap.get(*s)?)))
        .collect();
    if denom_guards.len() != child.denom_guards.len() {
        return None;
    }

    Some(ProofCert {
        radical_lifts: mapped_lifts,
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards,
        conclusion: *step_remap.get(child.conclusion)?,
    })
}

/// Exact rational cube root `k` where `k^3 == q` (for small positive rationals `q`).
fn exact_rat_cbrt(q: &BigRational) -> Option<BigRational> {
    if !q.is_positive() {
        return None;
    }
    let icbrt = |n: &BigInt| -> Option<BigInt> {
        let f = n.to_f64()?;
        let r = f.cbrt().round() as i64;
        for cand in (r.saturating_sub(2).max(1))..=(r.saturating_add(2)) {
            let bi = BigInt::from(cand);
            if &(&bi * &bi * &bi) == n {
                return Some(bi);
            }
        }
        None
    };
    let rn = icbrt(q.numer())?;
    let rd = icbrt(q.denom())?;
    Some(BigRational::new(rn, rd))
}

/// Rewrite monomial cube-roots `(c * prod v_i^{e_i})^(p/3)` and `root(c * prod v_i^{e_i}, 3)`
/// under `v_i -> u_i^3`, recording every compound monomial radicand `M` encountered.
fn subst_cuberoot_expr(
    e: &Expr,
    var_to_u: &BTreeMap<String, String>,
    compound_rads: &mut Vec<(Expr, BTreeMap<String, u32>)>,
    limits: PolyLimits,
) -> (Expr, bool) {
    // Check `root(arg, 3)` or `arg^(p/3)` where `p` is an integer not divisible by 3.
    let cube_spec: Option<(&Expr, i64)> = match e {
        Expr::Call(name, args) if name == "root" && args.len() == 2 => {
            if args[1]
                .eval_rational(&BTreeMap::new())
                .is_ok_and(|c| c == BigRational::from_integer(3.into()))
            {
                Some((&args[0], 1))
            } else {
                None
            }
        }
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && *r.denom() == BigInt::from(3)
                && let Some(p) = r.numer().to_i64()
                && p > 0
                && p <= 4
            {
                Some((base.as_ref(), p))
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some((rad, p_exp)) = cube_spec
        && !rad.has_radicals()
        && rad.denominators().is_empty()
        && let Ok(rp) = Poly::from_expr(rad, limits)
        && rp.num_terms() == 1
        && let Some((mon, coeff)) = rp.terms().iter().next()
        && !mon.powers().is_empty()
        && mon.powers().keys().all(|v| var_to_u.contains_key(v))
    {
        let coeff_cbrt = if coeff.is_one() {
            Some(Expr::int(1))
        } else {
            exact_rat_cbrt(coeff).map(Expr::Num)
        };
        if let Some(c_expr) = coeff_cbrt {
            // Record compound radicand if it is not a bare variable `v_i`.
            let is_bare_var = coeff.is_one()
                && mon.powers().len() == 1
                && mon.powers().values().next() == Some(&1);
            if !is_bare_var && !compound_rads.iter().any(|(existing, _)| existing == rad) {
                if coeff.is_one() {
                    compound_rads.push((rad.clone(), mon.powers().clone()));
                } else {
                    return (
                        Expr::Pow(
                            Box::new(rad.clone()),
                            Box::new(Expr::Num(BigRational::new(p_exp.into(), 3.into()))),
                        ),
                        false,
                    );
                }
            }
            let mut acc: Option<Expr> = if coeff.is_one() {
                None
            } else if p_exp == 1 {
                Some(c_expr)
            } else {
                Some(Expr::mk_pow(c_expr, Expr::int(p_exp)))
            };
            for (v, &e_v) in mon.powers() {
                let u_name = &var_to_u[v];
                let total_e = (e_v as i64) * p_exp;
                let factor = if total_e == 1 {
                    Expr::Var(u_name.clone())
                } else {
                    Expr::mk_pow(Expr::Var(u_name.clone()), Expr::int(total_e))
                };
                acc = Some(match acc {
                    None => factor,
                    Some(prev) => Expr::mk_mul(prev, factor),
                });
            }
            if let Some(res) = acc {
                return (res, true);
            }
        }
    }

    match e {
        Expr::Num(_) => (e.clone(), false),
        Expr::Var(v) => {
            if let Some(u) = var_to_u.get(v) {
                (Expr::mk_pow(Expr::Var(u.clone()), Expr::int(3)), false)
            } else {
                (e.clone(), false)
            }
        }
        Expr::Neg(a) => {
            let (na, ch) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            (Expr::mk_neg(na), ch)
        }
        Expr::Add(a, b) => {
            let (na, c1) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            let (nb, c2) = subst_cuberoot_expr(b, var_to_u, compound_rads, limits);
            (Expr::mk_add(na, nb), c1 || c2)
        }
        Expr::Sub(a, b) => {
            let (na, c1) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            let (nb, c2) = subst_cuberoot_expr(b, var_to_u, compound_rads, limits);
            (Expr::mk_sub(na, nb), c1 || c2)
        }
        Expr::Mul(a, b) => {
            let (na, c1) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            let (nb, c2) = subst_cuberoot_expr(b, var_to_u, compound_rads, limits);
            (Expr::mk_mul(na, nb), c1 || c2)
        }
        Expr::Div(a, b) => {
            let (na, c1) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            let (nb, c2) = subst_cuberoot_expr(b, var_to_u, compound_rads, limits);
            (Expr::mk_div(na, nb), c1 || c2)
        }
        Expr::Pow(a, b) => {
            let (na, c1) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
            let (nb, c2) = subst_cuberoot_expr(b, var_to_u, compound_rads, limits);
            (Expr::mk_pow(na, nb), c1 || c2)
        }
        Expr::Call(name, args) => {
            let mut changed = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                let (na, ch) = subst_cuberoot_expr(a, var_to_u, compound_rads, limits);
                changed |= ch;
                new_args.push(na);
            }
            (Expr::Call(name.clone(), new_args), changed)
        }
    }
}

/// Exact polynomial division of `dividend` by a monic-linear equality `var - rhs_poly` (or
/// `rhs_poly - var` with `sign = -1`) so `dividend == rem + quot * (sign * (var - rhs_poly))`
/// where `rem` no longer mentions `var`!
fn div_by_monic_var_eq(
    dividend: &Poly,
    var: &str,
    rhs_poly: &Poly,
    eq_is_var_minus_rhs: bool,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let mut rem = dividend.clone();
    let mut quot = Poly::zero();
    for _ in 0..=dividend.degree() {
        let mut next_rem = Poly::zero();
        let mut q_step = Poly::zero();
        let mut changed = false;
        for (m, c) in rem.terms() {
            let e = m.powers().get(var).copied().unwrap_or(0);
            if e > 0 {
                changed = true;
                let mut rest = m.powers().clone();
                if e == 1 {
                    rest.remove(var);
                } else {
                    rest.insert(var.to_string(), e - 1);
                }
                let rest_p = monom_to_poly(&expr::Monomial::from_powers(rest), limits)?.scale(c);
                q_step = q_step.add(&rest_p, limits).ok()?;
                let repl = rest_p.mul(rhs_poly, limits).ok()?;
                next_rem = next_rem.add(&repl, limits).ok()?;
            } else {
                let tp = monom_to_poly(m, limits)?.scale(c);
                next_rem = next_rem.add(&tp, limits).ok()?;
            }
        }
        rem = next_rem;
        quot = quot.add(&q_step, limits).ok()?;
        if !changed {
            break;
        }
    }
    let signed_q = if eq_is_var_minus_rhs {
        quot
    } else {
        quot.neg()
    };
    Some((rem, signed_q))
}

/// Pure-L0 Cube-Root Variable Lifting:
/// When positive variables `v_i > 0` appear inside cube roots `v_i^(1/3)` or monomial cube roots
/// `(a*b*c)^(1/3)`, substitutes `v_i = __cu_i^3` (`__cu_i > 0`), solves the reduced problem via
/// `strategy`, and back-substitutes `__cu_i -> __cr_i = root(v_i, 3)` in 100% pure L0 using
/// `RadicalLift(..., degree: 3)` and exact `DivPosFactor` linking of compound cube roots.
pub fn prove_via_cuberoot_subst(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let n = problem.variables.len();
    if !(1..=4).contains(&n) || problem.variables.iter().any(|v| v.starts_with("__cu")) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    if !problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() {
        return None;
    }

    // Require every variable to be strictly positive (`v_i > 0`).
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    for v in &problem.variables {
        probe.prove_pos(&Expr::Var(v.clone()))?;
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__cu{i}")).collect();
    let var_to_u: BTreeMap<String, String> = problem
        .variables
        .iter()
        .cloned()
        .zip(u_vars.iter().cloned())
        .collect();
    let mut compound_rads: Vec<(Expr, BTreeMap<String, u32>)> = Vec::new();
    let (new_lhs, ch_l) =
        subst_cuberoot_expr(&problem.goal.lhs, &var_to_u, &mut compound_rads, limits);
    let (new_rhs, ch_r) =
        subst_cuberoot_expr(&problem.goal.rhs, &var_to_u, &mut compound_rads, limits);
    if !ch_l && !ch_r {
        return None;
    }

    let mut child_assumps: Vec<Relation> = u_vars
        .iter()
        .map(|u| Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();
    let mut extra_orig_indices: Vec<usize> = Vec::new();
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        let is_var_pos = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero())
            || matches!((&a.lhs, a.op, &a.rhs), (Expr::Num(r), RelOp::Lt | RelOp::Le, Expr::Var(_)) if r.is_zero());
        if is_var_pos {
            continue;
        }
        // Only handle clean polynomial/rational extra assumptions cleanly.
        if a.lhs.has_radicals() || a.rhs.has_radicals() {
            return None;
        }
        let (al, _) = subst_cuberoot_expr(&a.lhs, &var_to_u, &mut compound_rads, limits);
        let (ar, _) = subst_cuberoot_expr(&a.rhs, &var_to_u, &mut compound_rads, limits);
        child_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        extra_orig_indices.push(orig_i);
    }

    let child_prob = Problem {
        variables: u_vars.clone(),
        assumptions: child_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    let child_cert = {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2000));
        crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits)
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree,
                    config.max_sos_degree,
                    config.max_sos_vars,
                    limits,
                )
            })
            .or_else(|| match strategy.solve(&child_prob, config) {
                crate::SolveOutcome::Proved(c) => Some(c),
                _ => None,
            })?
    };

    let cert = replay_cuberoot_cert(
        problem,
        &child_prob,
        &child_cert,
        &u_vars,
        &compound_rads,
        &extra_orig_indices,
        limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn replay_cuberoot_cert(
    problem: &Problem,
    child_prob: &Problem,
    child: &ProofCert,
    u_vars: &[String],
    compound_rads: &[(Expr, BTreeMap<String, u32>)],
    extra_orig_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if child.homogenization.is_some() {
        return None;
    }
    if let Some(cs) = &child.case_split {
        // CaseSplit on `u_i` cannot directly use `cr_i` in `split_expr` since `split_expr` must be in `problem.variables`.
        // Only support splits whose `split_expr` is a polynomial in `u_i^3` (i.e. maps to `problem.variables`).
        let var_map: BTreeMap<String, String> = u_vars
            .iter()
            .cloned()
            .zip(problem.variables.iter().cloned())
            .collect();
        let divs: BTreeMap<String, u32> = u_vars.iter().map(|u| (u.clone(), 3u32)).collect();
        let mapped_split = replace_even_powers(&cs.split_expr, &var_map, &divs)?;
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_orig_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nn_b = replay_cuberoot_cert(
            &nn_prob,
            child_prob,
            &cs.nonneg_branch,
            u_vars,
            compound_rads,
            &next_extra,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let np_b = replay_cuberoot_cert(
            &np_prob,
            child_prob,
            &cs.nonpos_branch,
            u_vars,
            compound_rads,
            &next_extra,
            limits,
        )?;
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
                nonneg_branch: Box::new(nn_b),
                nonpos_branch: Box::new(np_b),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos_steps.push(builder.prove_pos(&Expr::Var(v.clone()))?);
    }

    // 1. Lift `__cr{i} = v_i^(1/3) > 0` (`__cr{i}^3 - v_i = 0`).
    let cr_vars: Vec<String> = (0..n).map(|i| format!("__cr{i}")).collect();
    let mut cr_pos_steps: Vec<usize> = Vec::with_capacity(n);
    let mut cr_eq_steps: Vec<usize> = Vec::with_capacity(n);
    let mut u_to_cr: BTreeMap<String, Expr> = BTreeMap::new();
    for i in 0..n {
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: cr_vars[i].clone(),
            radicand: Expr::Var(problem.variables[i].clone()),
            nonneg_step: var_pos_steps[i],
            degree: 3,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let re = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&cr_vars[i]), rp);
        builder.nonneg_steps.insert(Poly::var(&cr_vars[i]), rp);
        cr_pos_steps.push(rp);
        cr_eq_steps.push(re);
        u_to_cr.insert(u_vars[i].clone(), Expr::Var(cr_vars[i].clone()));
    }

    // 2. Lift each compound monomial cube-root `__crm{k} = M^(1/3) > 0` and prove `__crm{k} - prod __cr_i^{e_i} = 0`!
    let mut compound_eqs: Vec<(String, Poly, usize)> = Vec::new();
    for (ci, (rad_expr, mon_pows)) in compound_rads.iter().enumerate() {
        let mut factors: Vec<usize> = Vec::new();
        for (v, &e_v) in mon_pows {
            let vi = problem.variables.iter().position(|pv| pv == v)?;
            for _ in 0..e_v {
                factors.push(vi);
            }
        }
        if factors.is_empty() {
            return None;
        }
        // Prove `M > 0` via `MulPos`.
        let mut m_pos = var_pos_steps[factors[0]];
        for &vi in &factors[1..] {
            m_pos = builder.push_step(L0Rule::MulPos(m_pos, var_pos_steps[vi]));
        }
        let m_poly = Poly::from_expr(rad_expr, limits).ok()?;
        let m_pos = builder.push_step(L0Rule::PolyIdentity {
            target: m_poly.to_expr(),
            base: Some(m_pos),
            ideal_terms: vec![],
        });
        let crm_var = format!("__crm{ci}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: crm_var.clone(),
            radicand: rad_expr.clone(),
            nonneg_step: m_pos,
            degree: 3,
        });
        let rm_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let rm_eq = builder.push_step(L0Rule::RadicalEq(lidx)); // `rm^3 - M = 0`
        builder.pos_steps.insert(Poly::var(&crm_var), rm_pos);
        builder.nonneg_steps.insert(Poly::var(&crm_var), rm_pos);

        // Build `P_u = prod __cr_{factors[t]} > 0`.
        let mut pu_poly = Poly::var(&cr_vars[factors[0]]);
        let mut pu_pos = cr_pos_steps[factors[0]];
        for &vi in &factors[1..] {
            pu_poly = pu_poly.mul(&Poly::var(&cr_vars[vi]), limits).ok()?;
            pu_pos = builder.push_step(L0Rule::MulPos(pu_pos, cr_pos_steps[vi]));
        }
        // Telescoping: `rm^3 - P_u^3 == (rm^3 - M) - sum_t (prod_{s<t} v_s)*(prod_{s>t} cr_s^3)*(cr_t^3 - v_t) = 0`.
        let mut ideal: Vec<(Expr, usize)> = vec![(Expr::int(1), rm_eq)];
        for t in 0..factors.len() {
            let mut coeff = Poly::one();
            for &vs in &factors[..t] {
                coeff = coeff.mul(&Poly::var(&problem.variables[vs]), limits).ok()?;
            }
            for &vs in &factors[(t + 1)..] {
                coeff = coeff
                    .mul(&Poly::var(&cr_vars[vs]).pow(3, limits).ok()?, limits)
                    .ok()?;
            }
            ideal.push((coeff.neg().to_expr(), cr_eq_steps[factors[t]]));
        }
        let rm_p = Poly::var(&crm_var);
        let q_poly = rm_p
            .pow(2, limits)
            .ok()?
            .add(&rm_p.mul(&pu_poly, limits).ok()?, limits)
            .ok()?
            .add(&pu_poly.pow(2, limits).ok()?, limits)
            .ok()?;
        let rm_minus_pu = rm_p.sub(&pu_poly, limits).ok()?;
        let prod_eq = builder.push_step(L0Rule::PolyIdentity {
            target: q_poly.mul(&rm_minus_pu, limits).ok()?.to_expr(),
            base: None,
            ideal_terms: ideal,
        });
        let q1 = builder.push_step(L0Rule::MulPos(rm_pos, rm_pos));
        let q2 = builder.push_step(L0Rule::MulPos(rm_pos, pu_pos));
        let q3 = builder.push_step(L0Rule::MulPos(pu_pos, pu_pos));
        let q12 = builder.push_step(L0Rule::AddNonNeg(q1, q2));
        let q_pos = builder.push_step(L0Rule::AddNonNeg(q12, q3));
        let q_pos = builder.push_step(L0Rule::PolyIdentity {
            target: q_poly.to_expr(),
            base: Some(q_pos),
            ideal_terms: vec![],
        });
        let crm_eq_pu = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_eq,
            pos_factor_step: q_pos,
            quotient: rm_minus_pu.to_expr(),
        });
        compound_eqs.push((crm_var, pu_poly, crm_eq_pu));
    }

    // 3. Replay `child.steps` and any nested `child.radical_lifts` (e.g. `sqrt` remaining after cbrt lift).
    let base_lift_offset = builder.radical_lifts.len();
    let mut orig_sqrt_rads: Vec<(Poly, Poly, Expr)> = Vec::new();
    for rad in problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
    {
        if let Ok((rn, rd)) = Poly::rational_from_expr(&rad, limits) {
            orig_sqrt_rads.push((rn, rd, rad));
        }
    }

    // Helper: bridge a polynomial `orig_p` (in `v_i`) to `cr_p` (in `__cr_i`) using `__cr_i^3 - v_i = 0`.
    let bridge_v_to_cr = |p: &Poly| -> Option<(Poly, Vec<(Expr, usize)>)> {
        let mut cur = p.clone();
        let mut ideal: Vec<(Expr, usize)> = Vec::new();
        for i in 0..n {
            let cr3 = Poly::var(&cr_vars[i]).pow(3, limits).ok()?;
            let (rem, q) = div_by_monic_var_eq(&cur, &problem.variables[i], &cr3, false, limits)?;
            if !q.is_zero() {
                ideal.push((q.to_expr(), cr_eq_steps[i]));
            }
            cur = rem;
        }
        Some((cur, ideal))
    };

    // Bridge each extra assumption from `v_i` to `__cr_i`.
    let mut extra_cr_steps: Vec<usize> = Vec::with_capacity(extra_orig_indices.len());
    for &orig_i in extra_orig_indices {
        let orig_rel = problem.assumptions.get(orig_i)?;
        if !builder.guard_all_denominators(&orig_rel.lhs)
            || !builder.guard_all_denominators(&orig_rel.rhs)
        {
            return None;
        }
        let a_step = builder.push_step(L0Rule::Assume(orig_i));
        let (nl, dl) = Poly::rational_from_expr(&orig_rel.lhs, limits).ok()?;
        let (nr, dr) = Poly::rational_from_expr(&orig_rel.rhs, limits).ok()?;
        let raw = nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?;
        let orig_p = match orig_rel.op {
            RelOp::Le | RelOp::Lt => raw.neg(),
            _ => raw,
        };
        let (cr_p, ideal) = bridge_v_to_cr(&orig_p)?;
        // `orig_p - cr_p == sum q_i * (cr_i^3 - v_i)` => `cr_p = orig_p + sum (-q_i) * (cr_i^3 - v_i)`.
        let neg_ideal: Vec<(Expr, usize)> = ideal
            .into_iter()
            .map(|(e, s)| (Expr::mk_neg(e), s))
            .collect();
        let bridged = builder.push_step(L0Rule::PolyIdentity {
            target: cr_p.to_expr(),
            base: Some(a_step),
            ideal_terms: neg_ideal,
        });
        extra_cr_steps.push(bridged);
    }

    // Reserve child radical lifts (re-binding `nonneg_step` once child steps are remapped).
    #[allow(clippy::type_complexity)]
    let mut child_lift_eq_bridges: Vec<Option<(Poly, Vec<(Expr, usize)>)>> =
        vec![None; child.radical_lifts.len()];
    let mut child_lift_orig_rad: Vec<(Expr, u32, String)> =
        Vec::with_capacity(child.radical_lifts.len());
    for rl in &child.radical_lifts {
        let sub_rad = rl.radicand.substitute(&u_to_cr);
        if rl.degree == 2
            && let Ok((sn, sd)) = Poly::rational_from_expr(&sub_rad, limits)
            && sd == Poly::one()
        {
            // Try matching against an original `sqrt` radicand modulo `cr_i^3 = v_i`.
            let mut found = None;
            for (on, od, oe) in &orig_sqrt_rads {
                if *od == Poly::one()
                    && let Some((cr_on, ideal)) = bridge_v_to_cr(on)
                    && cr_on == sn
                {
                    found = Some((oe.clone(), on.clone(), ideal));
                    break;
                }
            }
            if let Some((oe, on, ideal)) = found {
                let idx_local = child_lift_orig_rad.len();
                child_lift_eq_bridges[idx_local] = Some((on, ideal));
                child_lift_orig_rad.push((oe, rl.degree, rl.var.clone()));
                continue;
            }
        }
        child_lift_orig_rad.push((sub_rad, rl.degree, rl.var.clone()));
    }

    // Pre-insert placeholders for child radical lifts after `step_remap` resolves `nonneg_step`.
    let mut step_remap: Vec<usize> = Vec::with_capacity(child.steps.len());
    let mut child_lift_nn_mapped: Vec<Option<usize>> = vec![None; child.radical_lifts.len()];
    for (c_idx, rule) in child.steps.iter().enumerate() {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    cr_pos_steps[*j]
                } else {
                    *extra_cr_steps.get(*j - n)?
                }
            }
            L0Rule::RadicalNonNeg(idx) => {
                builder.push_step(L0Rule::RadicalNonNeg(base_lift_offset + *idx))
            }
            L0Rule::RadicalEq(idx) => {
                let raw_eq = builder.push_step(L0Rule::RadicalEq(base_lift_offset + *idx));
                if let Some((on, ideal)) = child_lift_eq_bridges.get(*idx).and_then(|x| x.as_ref())
                {
                    // `raw_eq` is `r^2 - on = 0`, child expects `r^2 - cr_on = 0`.
                    // `(r^2 - cr_on) = (r^2 - on) + (on - cr_on)`.
                    let (_, _, ref rvar) = child_lift_orig_rad[*idx];
                    let cr_on = bridge_v_to_cr(on)?.0;
                    let want = Poly::var(rvar)
                        .pow(2, limits)
                        .ok()?
                        .sub(&cr_on, limits)
                        .ok()?;
                    builder.push_step(L0Rule::PolyIdentity {
                        target: want.to_expr(),
                        base: Some(raw_eq),
                        ideal_terms: ideal.clone(),
                    })
                } else {
                    raw_eq
                }
            }
            other => {
                let r = map_rule_exprs(other, &u_to_cr, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
        // Check if any child radical lift uses `c_idx` as its `nonneg_step`.
        for (li, rl) in child.radical_lifts.iter().enumerate() {
            if rl.nonneg_step == c_idx {
                let nn_step = if let Some((ref on, ref ideal)) = child_lift_eq_bridges[li] {
                    // `mapped` proves `cr_on >= 0`; bridge to `on >= 0` (`on = cr_on + ideal`).
                    builder.push_step(L0Rule::PolyIdentity {
                        target: on.to_expr(),
                        base: Some(mapped),
                        ideal_terms: ideal.clone(),
                    })
                } else {
                    mapped
                };
                child_lift_nn_mapped[li] = Some(nn_step);
            }
        }
    }
    for (li, (rad_e, deg, var_name)) in child_lift_orig_rad.into_iter().enumerate() {
        let nn_s = child_lift_nn_mapped[li]?;
        builder.radical_lifts.push(verify::RadicalLift {
            var: var_name,
            radicand: rad_e,
            nonneg_step: nn_s,
            degree: deg,
        });
    }
    for (de, s) in &child.denom_guards {
        builder
            .denom_guards
            .push((de.substitute(&u_to_cr), *step_remap.get(*s)?));
    }

    let child_concl = *step_remap.get(child.conclusion)?;

    // 4. Guard all denominators of `problem.goal` (lifted) and bridge `child_concl` to `problem.goal`!
    let mut lifted_orig_lhs = problem.goal.lhs.clone();
    let mut lifted_orig_rhs = problem.goal.rhs.clone();
    for rl in &builder.radical_lifts {
        lifted_orig_lhs = lifted_orig_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_orig_rhs = lifted_orig_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    if lifted_orig_lhs.has_radicals() || lifted_orig_rhs.has_radicals() {
        return None;
    }
    // Guard denominators (including `__cr_i`, `__crm_k`, and any original denominators!).
    let mut guard_budget = 6usize;
    let mut guard_helper = |ob: &proof::DomainObligation| {
        crate::sos::prove_domain_obligation(ob, &mut guard_budget, limits)
    };
    if !builder.guard_all_denominators_with(problem, &lifted_orig_lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &lifted_orig_rhs, &mut guard_helper)
    {
        return None;
    }

    let (o_nl, o_dl) = Poly::rational_from_expr(&lifted_orig_lhs, limits).ok()?;
    let (o_nr, o_dr) = Poly::rational_from_expr(&lifted_orig_rhs, limits).ok()?;
    let o_raw = o_nl
        .mul(&o_dr, limits)
        .ok()?
        .sub(&o_nr.mul(&o_dl, limits).ok()?, limits)
        .ok()?;
    let orig_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => o_raw,
        RelOp::Le | RelOp::Lt => o_raw.neg(),
        _ => return None,
    };
    let o_den = o_dl.mul(&o_dr, limits).ok()?;

    // Child's lifted goal polynomial (mapped under `u_to_cr`).
    let mut lifted_c_lhs = child_prob.goal.lhs.clone();
    let mut lifted_c_rhs = child_prob.goal.rhs.clone();
    for rl in &child.radical_lifts {
        lifted_c_lhs = lifted_c_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_c_rhs = lifted_c_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    let c_lhs_cr = lifted_c_lhs.substitute(&u_to_cr);
    let c_rhs_cr = lifted_c_rhs.substitute(&u_to_cr);
    let (c_nl, c_dl) = Poly::rational_from_expr(&c_lhs_cr, limits).ok()?;
    let (c_nr, c_dr) = Poly::rational_from_expr(&c_rhs_cr, limits).ok()?;
    let c_raw = c_nl
        .mul(&c_dr, limits)
        .ok()?
        .sub(&c_nr.mul(&c_dl, limits).ok()?, limits)
        .ok()?;
    let child_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => c_raw,
        RelOp::Le | RelOp::Lt => c_raw.neg(),
        _ => return None,
    };
    let c_den = c_dl.mul(&c_dr, limits).ok()?;

    // Reduce `diff = c_den * orig_target - o_den * child_target` modulo `(__crm_k - P_u)` and `(v_i - __cr_i^3)`!
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (base_step, wanted_poly, div_den_opt) = if o_den == c_den {
        (child_concl, orig_target.clone(), None)
    } else {
        let o_den_pos = builder.prove_pos(&o_den.to_expr())?;
        let c_den_pos = builder.prove_pos(&c_den.to_expr())?;
        let mul_s = if is_strict {
            builder.push_step(L0Rule::MulPos(o_den_pos, child_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(o_den_pos, child_concl))
        };
        (
            mul_s,
            c_den.mul(&orig_target, limits).ok()?,
            Some(c_den_pos),
        )
    };
    let have_poly = if div_den_opt.is_some() {
        o_den.mul(&child_target, limits).ok()?
    } else {
        child_target
    };
    let mut rem = wanted_poly.sub(&have_poly, limits).ok()?;
    let mut ideal: Vec<(Expr, usize)> = Vec::new();
    for (crm_var, pu_poly, crm_eq) in &compound_eqs {
        let (next_rem, q) = div_by_monic_var_eq(&rem, crm_var, pu_poly, true, limits)?;
        if !q.is_zero() {
            ideal.push((q.to_expr(), *crm_eq));
        }
        rem = next_rem;
    }
    for i in 0..n {
        let cr3 = Poly::var(&cr_vars[i]).pow(3, limits).ok()?;
        let (next_rem, q) = div_by_monic_var_eq(&rem, &problem.variables[i], &cr3, false, limits)?;
        if !q.is_zero() {
            ideal.push((q.to_expr(), cr_eq_steps[i]));
        }
        rem = next_rem;
    }
    if !rem.is_zero() {
        return None;
    }
    let aligned = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_poly.to_expr(),
        base: Some(base_step),
        ideal_terms: ideal,
    });
    let concl = match div_den_opt {
        None => aligned,
        Some(c_den_pos) => builder.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: c_den_pos,
            quotient: orig_target.to_expr(),
        }),
    };
    Some(builder.finish(concl))
}

/// Pure-L0 Odd-Exponent Orthant `CaseSplit` Prover:
/// For unconstrained real polynomials (`problem.assumptions.is_empty()`) with `1..=3` variables
/// appearing with odd exponents (and remaining variables appearing only with even exponents):
/// 1. Halves all even-only variables `v_e^(2*k) -> __ev_e >= 0`.
/// 2. Builds a pure-L0 `CaseSplit` tree (`<= 8` leaves) on `v_j >= 0` vs `-v_j >= 0` for the
///    `1..=3` odd-exponent variables.
/// 3. Solves each nonnegative orthant leaf via Buffalo Way / Sparse Newton SOS / Symmetry SOS / SOS
///    and replays back in pure L0 (`SquareNonNeg(v_e^k)` + `Assume` on split sign assumptions).
pub fn prove_via_odd_orthant_split(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !problem.assumptions.is_empty() || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let n = problem.variables.len();
    if !(1..=6).contains(&n) {
        return None;
    }
    let lp = Poly::from_expr(&problem.goal.lhs, limits).ok()?;
    let rp = Poly::from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = lp.sub(&rp, limits).ok()?;
    let target = if problem.goal.op == RelOp::Ge {
        raw
    } else {
        raw.neg()
    };
    if target.is_zero() || target.degree() > 24 || target.num_terms() > 128 {
        return None;
    }

    // Compute per-variable exponent GCD across all monomials of `target`.
    let mut var_gcds: BTreeMap<String, u32> = BTreeMap::new();
    for m in target.terms().keys() {
        for (v, &e) in m.powers() {
            let entry = var_gcds.entry(v.clone()).or_insert(e);
            *entry = gcd_u32(*entry, e);
        }
    }
    let mut even_vars: Vec<(String, u32)> = Vec::new();
    let mut odd_vars: Vec<String> = Vec::new();
    for v in &problem.variables {
        match var_gcds.get(v).copied() {
            None => {}
            Some(g) if g.is_multiple_of(2) && g <= 24 => even_vars.push((v.clone(), g)),
            Some(_) => odd_vars.push(v.clone()),
        }
    }
    if odd_vars.is_empty() || odd_vars.len() > 3 {
        return None;
    }
    // Only engage when halving even variables cuts degree OR `target` is degree >= 4 (so simple
    // quadratics are left to direct SOS, while Harrison / Stengle / mixed-parity polynomials trigger).
    if even_vars.is_empty() && target.degree() < 4 {
        return None;
    }

    let _guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2400));

    // Build reduced polynomial in `__ev{i}` (for even vars) and `odd_vars`.
    let mut ev_names: Vec<String> = Vec::with_capacity(even_vars.len());
    let mut ev_map: BTreeMap<String, (String, u32)> = BTreeMap::new();
    for (i, (v, g)) in even_vars.iter().enumerate() {
        let ev = format!("__oe{i}");
        ev_names.push(ev.clone());
        ev_map.insert(v.clone(), (ev, *g));
    }
    let mut halved_poly = Poly::zero();
    for (m, c) in target.terms() {
        let mut t = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            if let Some((ev, g)) = ev_map.get(v) {
                t = t
                    .mul(&Poly::var(ev).pow(e / *g, limits).ok()?, limits)
                    .ok()?;
            } else {
                t = t.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
            }
        }
        halved_poly = halved_poly.add(&t, limits).ok()?;
    }

    let k_odd = odd_vars.len();
    let num_leaves = 1usize << k_odd;
    let mut leaf_certs: Vec<ProofCert> = Vec::with_capacity(num_leaves);

    for mask in 0..num_leaves {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // Bit `j` of `mask`: 0 => `odd_vars[j] >= 0`, 1 => `-odd_vars[j] >= 0` (flip sign!).
        let mut leaf_poly = Poly::zero();
        for (m, c) in halved_poly.terms() {
            let mut neg = false;
            for (j, ov) in odd_vars.iter().enumerate() {
                if ((mask >> j) & 1) == 1 {
                    let e = m.powers().get(ov).copied().unwrap_or(0);
                    if !e.is_multiple_of(2) {
                        neg = !neg;
                    }
                }
            }
            let coeff = if neg { -c.clone() } else { c.clone() };
            let mp = monom_to_poly(m, limits)?;
            leaf_poly = leaf_poly.add(&mp.scale(&coeff), limits).ok()?;
        }

        // Leaf variables: `[__oe0, ..., odd_0, ...]`, all `>= 0`.
        let mut leaf_vars: Vec<String> = ev_names.clone();
        leaf_vars.extend(odd_vars.iter().cloned());
        let leaf_assumps: Vec<Relation> = leaf_vars
            .iter()
            .map(|v| Relation {
                lhs: Expr::Var(v.clone()),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            })
            .collect();
        let leaf_prob = Problem {
            variables: leaf_vars.clone(),
            assumptions: leaf_assumps,
            goal: Relation {
                lhs: leaf_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };

        // Solve nonnegative orthant leaf!
        let sub_cert = {
            let _lg = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1000),
            );
            // 1. Trivial all-nonneg coefficients check (instant!).
            let mut tb = CertBuilder::new(limits);
            tb.seed_assumptions(&leaf_prob);
            if let Some(id) = tb.prove_nonneg(&leaf_poly.to_expr()) {
                let c = tb.finish(id);
                if verify_proof(&leaf_prob, &c, limits).is_ok() {
                    Some(c)
                } else {
                    None
                }
            } else {
                None
            }
            .or_else(|| prove_via_buffalo_way(&leaf_prob, false, limits))
            .or_else(|| crate::sos::prove_via_sparse_newton_sos(&leaf_prob, limits))
            .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&leaf_prob, limits))
            .or_else(|| {
                let eff_d = if leaf_vars.len() <= 2 {
                    max_sos_deg.max(12)
                } else if leaf_vars.len() == 3 {
                    max_sos_deg.max(10)
                } else {
                    max_sos_deg.max(8)
                };
                crate::sos::prove_inequality_sos_no_homog(
                    &leaf_prob,
                    max_mult_deg,
                    eff_d,
                    max_sos_vars.max(leaf_vars.len()),
                    limits,
                )
            })
            .or_else(|| prove_via_buffalo_way(&leaf_prob, true, limits))
        }?;
        if !sub_cert.radical_lifts.is_empty() || sub_cert.homogenization.is_some() {
            return None;
        }

        // Back-substitution map for this leaf:
        // `__oe{i} -> v_e^(2*k)`, `odd_j -> v_j` (if bit=0) or `-v_j` (if bit=1).
        let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
        for (i, (v, g)) in even_vars.iter().enumerate() {
            back_sub.insert(
                ev_names[i].clone(),
                Expr::mk_pow(Expr::Var(v.clone()), Expr::int(*g as i64)),
            );
        }
        for (j, ov) in odd_vars.iter().enumerate() {
            if ((mask >> j) & 1) == 1 {
                back_sub.insert(ov.clone(), Expr::mk_neg(Expr::Var(ov.clone())));
            } else {
                back_sub.insert(ov.clone(), Expr::Var(ov.clone()));
            }
        }

        // Build concrete leaf problem with `k_odd` split assumptions appended.
        let mut orig_leaf_prob = problem.clone();
        for (j, ov) in odd_vars.iter().enumerate() {
            let lhs = if ((mask >> j) & 1) == 1 {
                Expr::mk_neg(Expr::Var(ov.clone()))
            } else {
                Expr::Var(ov.clone())
            };
            orig_leaf_prob.assumptions.push(Relation {
                lhs,
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
        }

        let replayed = replay_orthant_leaf_cert(
            &orig_leaf_prob,
            &sub_cert,
            &even_vars,
            k_odd,
            &back_sub,
            &[],
            limits,
        )?;
        leaf_certs.push(replayed);
    }

    // Fold `2^k_odd` leaves into a balanced `CaseSplitCert` binary tree on `odd_vars[0..k_odd]`.
    fn fold_splits(
        odd_vars: &[String],
        depth: usize,
        certs: &mut Vec<ProofCert>,
    ) -> Option<ProofCert> {
        if depth == odd_vars.len() {
            return Some(certs.remove(0));
        }
        let nonneg_branch = fold_splits(odd_vars, depth + 1, certs)?;
        let nonpos_branch = fold_splits(odd_vars, depth + 1, certs)?;
        Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: Expr::Var(odd_vars[depth].clone()),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        })
    }

    // Notice `mask` bit `j` corresponds to `odd_vars[j]` with bit 0 = nonneg, bit 1 = nonpos.
    // Reorder leaves in tree traversal order (MSB = odd_vars[0], LSB = odd_vars[k-1]).
    let mut ordered_leaves: Vec<ProofCert> = Vec::with_capacity(num_leaves);
    for tree_idx in 0..num_leaves {
        let mut mask = 0usize;
        for j in 0..k_odd {
            if ((tree_idx >> (k_odd - 1 - j)) & 1) == 1 {
                mask |= 1 << j;
            }
        }
        ordered_leaves.push(leaf_certs[mask].clone());
    }
    let full_cert = fold_splits(&odd_vars, 0, &mut ordered_leaves)?;
    if verify_proof(problem, &full_cert, limits).is_ok() {
        return Some(full_cert);
    }
    None
}

fn replay_orthant_leaf_cert(
    orig_leaf_prob: &Problem,
    sub_cert: &ProofCert,
    even_vars: &[(String, u32)],
    k_odd: usize,
    back_sub: &BTreeMap<String, Expr>,
    extra_split_indices: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(back_sub);
        let new_orig_idx = orig_leaf_prob.assumptions.len();
        let mut next_extra = extra_split_indices.to_vec();
        next_extra.push(new_orig_idx);

        let mut nn_prob = orig_leaf_prob.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nn_b = replay_orthant_leaf_cert(
            &nn_prob,
            &cs.nonneg_branch,
            even_vars,
            k_odd,
            back_sub,
            &next_extra,
            limits,
        )?;
        let mut np_prob = orig_leaf_prob.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let np_b = replay_orthant_leaf_cert(
            &np_prob,
            &cs.nonpos_branch,
            even_vars,
            k_odd,
            back_sub,
            &next_extra,
            limits,
        )?;
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
                nonneg_branch: Box::new(nn_b),
                nonpos_branch: Box::new(np_b),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }

    let n_even = even_vars.len();
    let mut builder = CertBuilder::new(limits);
    let mut ev_steps: Vec<usize> = Vec::with_capacity(n_even);
    for (v, g) in even_vars {
        let half = g / 2;
        let root_e = if half == 1 {
            Expr::Var(v.clone())
        } else {
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(half as i64))
        };
        ev_steps.push(builder.push_step(L0Rule::SquareNonNeg(root_e)));
    }
    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                if *idx < n_even {
                    ev_steps[*idx]
                } else if *idx < n_even + k_odd {
                    builder.push_step(L0Rule::Assume(*idx - n_even))
                } else {
                    let orig_idx = *extra_split_indices.get(*idx - n_even - k_odd)?;
                    builder.push_step(L0Rule::Assume(orig_idx))
                }
            }
            other => {
                let r = map_rule_exprs(other, back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let concl = *step_remap.get(sub_cert.conclusion)?;
    let cert = builder.finish(concl);
    verify_proof(orig_leaf_prob, &cert, limits).ok()?;
    Some(cert)
}

/// Pure-L0 Shifted Lower-Bound Substitution (`v_i > c_i` or `v_i >= c_i` with nonzero rational `c_i`,
/// e.g. `a > 1, b > 1, c > 1 |- (a+1)*(b+1)*(a+c)*(b+c) >= 16*a*b*c` or
/// `a >= 2, b >= 2, c >= 2 |- 8*(a^3+b)*(b^3+c)*(c^3+a) >= 125*(a+b)*(b+c)*(c+a)`):
/// substitutes `v_i = c_i + u_i` (`u_i > 0` or `>= 0`), expands the cleared goal in `u`, and when
/// every coefficient is nonnegative (or proved by fast SOS/Buffalo), replays `u_i -> v_i - c_i` in pure L0!
pub fn prove_via_shifted_lower_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let n = problem.variables.len();
    if !(1..=5).contains(&n) {
        return None;
    }
    // Extract lower bounds `v_i >= c_i` or `v_i > c_i` for every variable, requiring at least one `c_i != 0`.
    let mut bounds: BTreeMap<String, (BigRational, bool, usize)> = BTreeMap::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let parsed = match (&a.lhs, a.op, &a.rhs) {
            (Expr::Var(v), RelOp::Ge, Expr::Num(c)) => Some((v.clone(), c.clone(), false)),
            (Expr::Var(v), RelOp::Gt, Expr::Num(c)) => Some((v.clone(), c.clone(), true)),
            (Expr::Num(c), RelOp::Le, Expr::Var(v)) => Some((v.clone(), c.clone(), false)),
            (Expr::Num(c), RelOp::Lt, Expr::Var(v)) => Some((v.clone(), c.clone(), true)),
            _ => None,
        };
        if let Some((v, c, strict)) = parsed
            && problem.variables.contains(&v)
        {
            let replace = match bounds.get(&v) {
                None => true,
                Some((prev_c, prev_s, _)) => c > *prev_c || (c == *prev_c && strict && !*prev_s),
            };
            if replace {
                bounds.insert(v, (c, strict, idx));
            }
        }
    }
    if bounds.len() != n || !bounds.values().any(|(c, _, _)| !c.is_zero()) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut gh)
        || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut gh)
    {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let neg_denom = builder.negative_product(&dl, &dr).unwrap_or(false);
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    if target.is_zero() || target.degree() > 14 {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);

    // Substitute `v_i -> c_i + __sh{i}` into `target`.
    let u_vars: Vec<String> = (0..n).map(|i| format!("__sh{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    let mut u_assumps: Vec<Relation> = Vec::with_capacity(n);
    let mut orig_assump_idxs: Vec<usize> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let (ref c, strict, idx) = bounds[v];
        fwd_sub.insert(
            v.clone(),
            Expr::mk_add(Expr::Num(c.clone()), Expr::Var(u_vars[i].clone())),
        );
        back_sub.insert(
            u_vars[i].clone(),
            Expr::mk_sub(Expr::Var(v.clone()), Expr::Num(c.clone())),
        );
        u_assumps.push(Relation {
            lhs: Expr::Var(u_vars[i].clone()),
            op: if strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        });
        orig_assump_idxs.push(idx);
    }

    let shifted_expr = target.to_expr().substitute(&fwd_sub);
    let shifted_poly = Poly::from_expr(&shifted_expr, limits).ok()?;
    let shifted_prob = Problem {
        variables: u_vars.clone(),
        assumptions: u_assumps,
        goal: Relation {
            lhs: shifted_poly.to_expr(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    };

    // 1. Instant all-nonneg/all-positive check in shifted variables (solves `ext_3031`, `ext_4969`, `567_pdf_P69` in < 1 ms!).
    let sub_cert = {
        let mut sb = CertBuilder::new(limits);
        sb.seed_assumptions(&shifted_prob);
        let id_opt = if is_strict {
            sb.prove_pos(&shifted_poly.to_expr())
        } else {
            sb.prove_nonneg(&shifted_poly.to_expr())
        };
        if let Some(id) = id_opt {
            let c = sb.finish(id);
            if verify_proof(&shifted_prob, &c, limits).is_ok() {
                Some(c)
            } else {
                None
            }
        } else {
            None
        }
    }
    .or_else(|| {
        if shifted_poly.degree() > 8 || n > 4 {
            return None;
        }
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(600));
        crate::sos::prove_inequality_sos_no_homog(
            &shifted_prob,
            1,
            shifted_poly.degree().max(4),
            n,
            limits,
        )
    })?;

    if !sub_cert.radical_lifts.is_empty()
        || sub_cert.homogenization.is_some()
        || sub_cert.case_split.is_some()
    {
        return None;
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) => {
                let orig_idx = *orig_assump_idxs.get(*idx)?;
                let a = &problem.assumptions[orig_idx];
                let raw_a = builder.push_step(L0Rule::Assume(orig_idx));
                let target_u = back_sub[&u_vars[*idx]].clone();
                if matches!(a.op, RelOp::Ge | RelOp::Gt) {
                    builder.push_step(L0Rule::PolyIdentity {
                        target: target_u,
                        base: Some(raw_a),
                        ideal_terms: vec![],
                    })
                } else {
                    // `c <= v` has Assume fact `v - c >= 0` directly; align with `PolyIdentity`.
                    builder.push_step(L0Rule::PolyIdentity {
                        target: target_u,
                        base: Some(raw_a),
                        ideal_terms: vec![],
                    })
                }
            }
            other => {
                let r = map_rule_exprs(other, &back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let mapped_concl = *step_remap.get(sub_cert.conclusion)?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(mapped_concl),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
