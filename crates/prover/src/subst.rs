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
/// Compute the common monomial factor (minimum exponent per variable across all terms) of `p`.
fn poly_monomial_content(p: &Poly) -> BTreeMap<String, u32> {
    let mut iter = p.terms().keys();
    let Some(first) = iter.next() else {
        return BTreeMap::new();
    };
    let mut common: BTreeMap<String, u32> = first.powers().clone();
    for m in iter {
        common.retain(|v, e| {
            if let Some(&me) = m.powers().get(v) {
                *e = (*e).min(me);
                *e > 0
            } else {
                false
            }
        });
        if common.is_empty() {
            break;
        }
    }
    common
}

fn div_poly_by_monom(p: &Poly, mon: &BTreeMap<String, u32>, limits: PolyLimits) -> Option<Poly> {
    if mon.is_empty() {
        return Some(p.clone());
    }
    let mut acc = Poly::zero();
    for (m, c) in p.terms() {
        let mut t = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            let sub = mon.get(v).copied().unwrap_or(0);
            if e < sub {
                return None;
            }
            if e > sub {
                t = t
                    .mul(&Poly::var(v).pow(e - sub, limits).ok()?, limits)
                    .ok()?;
            }
        }
        acc = acc.add(&t, limits).ok()?;
    }
    Some(acc)
}

fn cancel_common_monomial(num: Poly, den: Poly, limits: PolyLimits) -> Option<(Poly, Poly)> {
    if num.is_zero() {
        return Some((Poly::zero(), Poly::one()));
    }
    let cn = poly_monomial_content(&num);
    let cd = poly_monomial_content(&den);
    let mut g = BTreeMap::new();
    for (v, &en) in &cn {
        if let Some(&ed) = cd.get(v) {
            let m = en.min(ed);
            if m > 0 {
                g.insert(v.clone(), m);
            }
        }
    }
    if g.is_empty() {
        return Some((num, den));
    }
    Some((
        div_poly_by_monom(&num, &g, limits)?,
        div_poly_by_monom(&den, &g, limits)?,
    ))
}

/// Recursively convert a rational `Expr` to `(num, den)` while cancelling common monomials
/// and identical denominators at every step (so telescoping ratios like `(u1/u0)*(u2/u1)`
/// stay degree 1 instead of blowing up past `PolyLimits`).
fn poly_rational_cancel(e: &Expr, limits: PolyLimits) -> Option<(Poly, Poly)> {
    match e {
        Expr::Num(r) => Some((Poly::constant(r.clone()), Poly::one())),
        Expr::Var(v) => Some((Poly::var(v), Poly::one())),
        Expr::Neg(a) => {
            let (na, da) = poly_rational_cancel(a, limits)?;
            Some((na.neg(), da))
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let (na, da) = poly_rational_cancel(a, limits)?;
            let (nb, db) = poly_rational_cancel(b, limits)?;
            let is_sub = matches!(e, Expr::Sub(_, _));
            if da == db {
                let num = if is_sub {
                    na.sub(&nb, limits).ok()?
                } else {
                    na.add(&nb, limits).ok()?
                };
                return cancel_common_monomial(num, da, limits);
            }
            // Cancel common monomial between `da` and `db` before cross-multiplying!
            let (da_red, db_red) = cancel_common_monomial(da.clone(), db.clone(), limits)?;
            let t1 = na.mul(&db_red, limits).ok()?;
            let t2 = nb.mul(&da_red, limits).ok()?;
            let num = if is_sub {
                t1.sub(&t2, limits).ok()?
            } else {
                t1.add(&t2, limits).ok()?
            };
            let den = da.mul(&db_red, limits).ok()?;
            cancel_common_monomial(num, den, limits)
        }
        Expr::Mul(a, b) => {
            let (na, da) = poly_rational_cancel(a, limits)?;
            let (nb, db) = poly_rational_cancel(b, limits)?;
            let (na, db) = cancel_common_monomial(na, db, limits)?;
            let (nb, da) = cancel_common_monomial(nb, da, limits)?;
            let num = na.mul(&nb, limits).ok()?;
            let den = da.mul(&db, limits).ok()?;
            cancel_common_monomial(num, den, limits)
        }
        Expr::Div(a, b) => {
            let (na, da) = poly_rational_cancel(a, limits)?;
            let (nb, db) = poly_rational_cancel(b, limits)?;
            if nb.is_zero() {
                return None;
            }
            let (na, nb) = cancel_common_monomial(na, nb, limits)?;
            let (db, da) = cancel_common_monomial(db, da, limits)?;
            let num = na.mul(&db, limits).ok()?;
            let den = da.mul(&nb, limits).ok()?;
            cancel_common_monomial(num, den, limits)
        }
        Expr::Pow(a, exp) => {
            let Expr::Num(r) = exp.as_ref() else {
                return None;
            };
            if !r.is_integer() {
                return None;
            }
            let k = r.to_integer().to_i32()?;
            let (na, da) = poly_rational_cancel(a, limits)?;
            if k == 0 {
                Some((Poly::one(), Poly::one()))
            } else if k > 0 {
                Some((
                    na.pow(k as u32, limits).ok()?,
                    da.pow(k as u32, limits).ok()?,
                ))
            } else {
                if na.is_zero() {
                    return None;
                }
                let kk = (-k) as u32;
                Some((da.pow(kk, limits).ok()?, na.pow(kk, limits).ok()?))
            }
        }
        _ => None,
    }
}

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
    if !(2..=6).contains(&n) {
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
    // `8 = 2^3`, `1/8 = (1/2)^3`, `27 = 3^3`, `16 = 2^4`), OR fall back to `prod(v_i) >= 1`!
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
    let Some((_eq_step, eq_poly, k_scale)) = found_prod_eq else {
        return prove_via_prod_ge_one_param(
            problem,
            &prod_poly,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        );
    };

    let u_vars: Vec<String> = (0..n).map(|i| format!("__u{i}")).collect();
    // Skip any extra equality/inequality assumptions (keep sound & clean).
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
            return None;
        }
    }

    let red_assumps: Vec<Relation> = u_vars
        .iter()
        .map(|u| Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();

    /// Simplify each additive summand of `e` via `poly_rational_cancel` so nested fractions
    /// like `1/((__u0/__u1)*(1 + __u1/__u2))` become clean `__u2/(__u1+__u2)`.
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
                && let Some((np, dp)) = poly_rational_cancel(&t, limits)
                    .or_else(|| Poly::rational_from_expr(&t, limits).ok())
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

    // Build BOTH orientations:
    // - `rev = false`: `a_i = k * u_i / u_{(i+1)%n}` (`back_sub: u_k = prod_{j=k}^{n-2} (a_j/k), u_{n-1} = 1`)
    // - `rev = true`:  `a_i = k * u_{(i+1)%n} / u_i` (`back_sub: u_0 = 1, u_k = prod_{j=0}^{k-1} (a_j/k)`)
    // Try whichever yields the smaller simplified rational AST first (so telescoping products like
    // `1 + a + a*b + ...` or `(a + a*b*c)/(1 + a*b + a*b*c*d)` collapse to linear fractions!).
    let build_orient = |rev: bool| -> (BTreeMap<String, Expr>, BTreeMap<String, Expr>, Problem) {
        let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
        for (i, v) in problem.variables.iter().enumerate() {
            let next_i = (i + 1) % n;
            let ratio = if rev {
                Expr::mk_div(
                    Expr::Var(u_vars[next_i].clone()),
                    Expr::Var(u_vars[i].clone()),
                )
            } else {
                Expr::mk_div(
                    Expr::Var(u_vars[i].clone()),
                    Expr::Var(u_vars[next_i].clone()),
                )
            };
            let mapped = if k_scale.is_one() {
                ratio
            } else {
                Expr::mk_mul(Expr::Num(k_scale.clone()), ratio)
            };
            fwd_sub.insert(v.clone(), mapped);
        }
        let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
        let inv_k = k_scale.recip();
        if rev {
            back_sub.insert(u_vars[0].clone(), Expr::int(1));
            for k in 1..n {
                let term_j = if k_scale.is_one() {
                    Expr::Var(problem.variables[k - 1].clone())
                } else {
                    Expr::mk_mul(
                        Expr::Num(inv_k.clone()),
                        Expr::Var(problem.variables[k - 1].clone()),
                    )
                };
                let expr_k = if k == 1 {
                    term_j
                } else {
                    Expr::mk_mul(back_sub[&u_vars[k - 1]].clone(), term_j)
                };
                back_sub.insert(u_vars[k].clone(), expr_k);
            }
        } else {
            back_sub.insert(u_vars[n - 1].clone(), Expr::int(1));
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
        }
        let red_p = Problem {
            variables: u_vars.clone(),
            assumptions: red_assumps.clone(),
            goal: Relation {
                lhs: simplify_add_rationals(&problem.goal.lhs.substitute(&fwd_sub), limits),
                op: problem.goal.op,
                rhs: simplify_add_rationals(&problem.goal.rhs.substitute(&fwd_sub), limits),
            },
        };
        (fwd_sub, back_sub, red_p)
    };

    let mut orients = vec![(false, build_orient(false)), (true, build_orient(true))];
    orients.sort_by_key(|(_, (_, _, rp))| {
        rp.goal.lhs.to_string().len() + rp.goal.rhs.to_string().len()
    });

    for (rev, (_fwd_sub, back_sub, reduced_prob)) in orients {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // Quick direct structural / PolyIdentity check when rational simplification collapses the goal
        // identically (e.g. `1/(1+a+ab+abc+abcd) + ... >= 1` -> `u0/(sum u) + ... >= 1`)!
        // Prove `orig_target_p == 0 (mod eq_poly)` directly without inflating degree by `red_den_sub`.
        if let (Ok((rnl, rdl)), Ok((rnr, rdr))) = (
            Poly::rational_from_expr(&reduced_prob.goal.lhs, limits),
            Poly::rational_from_expr(&reduced_prob.goal.rhs, limits),
        ) && let Ok(diff_r) = rnl
            .mul(&rdr, limits)
            .and_then(|a| rnr.mul(&rdl, limits).and_then(|b| a.sub(&b, limits)))
            && diff_r.is_zero()
            && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
            && let (Ok((onl, odl)), Ok((onr, odr))) = (
                Poly::rational_from_expr(&problem.goal.lhs, limits),
                Poly::rational_from_expr(&problem.goal.rhs, limits),
            )
            && let Ok(o_raw) = onl
                .mul(&odr, limits)
                .and_then(|a| onr.mul(&odl, limits).and_then(|b| a.sub(&b, limits)))
        {
            let orig_target_p = if problem.goal.op == RelOp::Ge {
                o_raw
            } else {
                o_raw.neg()
            };
            let mut b0 = CertBuilder::new(limits);
            b0.seed_assumptions(problem);
            let eq_step0 = b0.eq_steps.iter().find_map(|(ep, s)| {
                if *ep == eq_poly || *ep == eq_poly.neg() {
                    Some((ep.clone(), *s))
                } else {
                    None
                }
            });
            if let Some((ep0, es0)) = eq_step0
                && b0.guard_all_denominators(&problem.goal.lhs)
                && b0.guard_all_denominators(&problem.goal.rhs)
            {
                let ideal_terms = if orig_target_p.is_zero() {
                    Some(vec![])
                } else {
                    crate::constraint_homog::exact_poly_div(&orig_target_p, &ep0, limits)
                        .map(|q| vec![(q.to_expr(), es0)])
                };
                if let Some(it) = ideal_terms {
                    let z = b0.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
                    let concl = b0.push_step(L0Rule::PolyIdentity {
                        target: orig_target_p.to_expr(),
                        base: Some(z),
                        ideal_terms: it,
                    });
                    let full = b0.finish(concl);
                    if verify_proof(problem, &full, limits).is_ok() {
                        return Some(full);
                    }
                }
            }
        }

        // Also build the **minimal-degree cleared polynomial** `poly_reduced_prob`:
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
            // For `rev = false`: `a_i = k*u_i/u_{i+1}`, exp of `u_i` is `e_i - e_{i-1}`.
            // For `rev = true`:  `a_i = k*u_{i+1}/u_i`, exp of `u_i` is `e_{i-1} - e_i`.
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
                    let exp_raw = if rev { ep - ei } else { ei - ep };
                    let need = -exp_raw;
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
                    let exp_raw = if rev { ep - ei } else { ei - ep };
                    let exp_u = (exp_raw + shift[i]) as u32;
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
                assumptions: red_assumps.clone(),
                goal: Relation {
                    lhs: cleared_u.to_expr(),
                    op: p_op,
                    rhs: Expr::int(0),
                },
            };
            Some((p_prob, monom_u, stripped_factor_orig))
        })();

        // 1. Try minimal-degree cleared polynomial form via fast Buffalo Way, sparse Newton SOS,
        //    `C_n`/`S_n` symmetry SOS, SOS, chordal SOS, and SOS Buffalo Way!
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
                    if crate::search::deadline_exceeded() || n > max_sos_vars {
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
                    crate::sparse_sos::prove_via_chordal_sos(p_prob, limits)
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

        // 2. Fallback: rational form via Radon-Titu / Titu / Complement-Titu / Sparse Newton SOS / Symmetry SOS!
        let sub_cert = crate::bound_rel::prove_via_radon_titu_l0(&reduced_prob, limits)
            .or_else(|| {
                prove_via_titu_cauchy(
                    &reduced_prob,
                    max_mult_deg,
                    max_sos_deg,
                    max_sos_vars.max(n),
                    limits,
                )
            })
            .or_else(|| {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                prove_via_complement_titu(
                    &reduced_prob,
                    max_mult_deg,
                    max_sos_deg,
                    max_sos_vars.max(n),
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
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(1200),
                );
                crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits)
            });
        if let Some(sc) = sub_cert
            && sc.homogenization.is_none()
            && sc.radical_lifts.is_empty()
            && let Some(full) = replay_prod_one_cert(
                problem,
                &reduced_prob,
                &sc,
                &back_sub,
                &eq_poly,
                &[],
                limits,
            )
        {
            return Some(full);
        }
    }
    None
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

pub(crate) fn map_rule_exprs_pub(
    rule: &L0Rule,
    subst: &BTreeMap<String, Expr>,
    step_remap: &[usize],
) -> Option<L0Rule> {
    map_rule_exprs(rule, subst, step_remap)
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
        prove_via_buffalo_way(&child_prob, false, limits)
            .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits))
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree,
                    config.max_sos_degree,
                    config.max_sos_vars,
                    limits,
                )
            })
            .or_else(|| prove_via_buffalo_way(&child_prob, true, limits))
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
    let mut concl = *step_remap.get(child.conclusion)?;
    let mut denom_guards: Vec<(Expr, usize)> = child
        .denom_guards
        .iter()
        .filter_map(|(e, s)| Some((e.substitute(inv), *step_remap.get(*s)?)))
        .collect();
    if denom_guards.len() != child.denom_guards.len() {
        return None;
    }

    // For rational radical-free goals, `fwd` (`a = (y+z)/2`) scales denominators by powers of 2
    // so `child.conclusion(inv)` may differ from `problem`'s cleared target by a positive rational
    // constant `k > 0`, and `problem`'s original denominators must be guarded explicitly.
    if mapped_lifts.is_empty()
        && homogenization.is_none()
        && (!problem.goal.lhs.denominators().is_empty()
            || !problem.goal.rhs.denominators().is_empty())
        && let (Ok((onl, odl)), Ok((onr, odr))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        )
        && let Ok(o_raw) = onl
            .mul(&odr, limits)
            .and_then(|a| onr.mul(&odl, limits).and_then(|b| a.sub(&b, limits)))
    {
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        if crate::sos::guard_all_denominators_nested(
            &mut builder,
            problem,
            &problem.goal.lhs,
            &mut gh,
            limits,
        ) && crate::sos::guard_all_denominators_nested(
            &mut builder,
            problem,
            &problem.goal.rhs,
            &mut gh,
            limits,
        ) {
            for g in &builder.denom_guards {
                if !denom_guards.iter().any(|(e, _)| e == &g.0) {
                    denom_guards.push(g.clone());
                }
            }
            let neg_den = builder.negative_product(&odl, &odr).unwrap_or(false);
            let orig_target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_den {
                o_raw.neg()
            } else {
                o_raw
            };
            // Check whether `child`'s conclusion polynomial under `inv` is a positive rational multiple of `orig_target`.
            if let Some(child_concl_expr) = match child.steps.get(child.conclusion) {
                Some(L0Rule::PolyIdentity { target, .. }) => Some(target.clone()),
                Some(L0Rule::DivPosFactor { quotient, .. }) => Some(quotient.clone()),
                _ => None,
            } && let Ok(mapped_concl_p) =
                Poly::from_expr(&child_concl_expr.substitute(inv), limits)
                && mapped_concl_p != orig_target
                && let Some((m0, c_orig)) = orig_target.terms().iter().next()
                && let Some(c_map) = mapped_concl_p.terms().get(m0)
                && !c_orig.is_zero()
                && !c_map.is_zero()
            {
                let ratio = c_orig / c_map;
                if ratio.is_positive() && mapped_concl_p.scale(&ratio) == orig_target {
                    let k_pos = builder.push_step(L0Rule::ConstPos(ratio));
                    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
                    let scaled = if is_strict {
                        builder.push_step(L0Rule::MulPos(k_pos, concl))
                    } else {
                        builder.push_step(L0Rule::MulNonNeg(k_pos, concl))
                    };
                    concl = builder.push_step(L0Rule::PolyIdentity {
                        target: orig_target.to_expr(),
                        base: Some(scaled),
                        ideal_terms: vec![],
                    });
                }
            }
        }
    }

    Some(ProofCert {
        radical_lifts: mapped_lifts,
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards,
        conclusion: concl,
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
    let has_any_rad = problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem
            .assumptions
            .iter()
            .any(|a| a.lhs.has_radicals() || a.rhs.has_radicals());
    if !has_any_rad {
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
    let mut any_changed = ch_l || ch_r;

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
        let (al, cal) = subst_cuberoot_expr(&a.lhs, &var_to_u, &mut compound_rads, limits);
        let (ar, car) = subst_cuberoot_expr(&a.rhs, &var_to_u, &mut compound_rads, limits);
        if al.has_radicals() || ar.has_radicals() {
            return None;
        }
        any_changed |= cal || car;
        child_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        extra_orig_indices.push(orig_i);
    }
    if !any_changed || new_lhs.has_radicals() || new_rhs.has_radicals() {
        return None;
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

// ===========================================================================
// Wave 3: `prod(v_i) >= 1` Scaling Parametrization (`v_i = (1 + t) * u_i / u_{i+1}`)
// ===========================================================================

fn prove_via_prod_ge_one_param(
    problem: &Problem,
    prod_poly: &Poly,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=5).contains(&n) || problem.variables.iter().any(|v| v.starts_with("__g")) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }

    let prod_minus_one = prod_poly.sub(&Poly::one(), limits).ok()?;
    let mut prod_ge_idx: Option<usize> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let is_var_pos = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero())
            || matches!((&a.lhs, a.op, &a.rhs), (Expr::Num(r), RelOp::Lt | RelOp::Le, Expr::Var(_)) if r.is_zero());
        if is_var_pos {
            continue;
        }
        if matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && let (Ok(pl), Ok(pr)) = (
                Poly::from_expr(&a.lhs, limits),
                Poly::from_expr(&a.rhs, limits),
            )
            && let Ok(raw) = pl.sub(&pr, limits)
        {
            let diff = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => continue,
            };
            if diff == prod_minus_one && prod_ge_idx.is_none() {
                prod_ge_idx = Some(idx);
                continue;
            }
        }
        return None;
    }
    let prod_ge_idx = prod_ge_idx?;

    let u_vars: Vec<String> = (0..n).map(|i| format!("__gu{i}")).collect();
    let t_var = "__gt".to_string();
    let mut child_vars = u_vars.clone();
    child_vars.push(t_var.clone());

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

    // Substitute `v_i = (1 + __gt) * __gu_i / __gu_{(i+1)%n}` into `raw_target_p`, clearing by
    // minimal monomial `M(u) = prod __gu_i^{shift[i]}`.
    let mut shift = vec![0i32; n];
    for m in raw_target_p.terms().keys() {
        for i in 0..n {
            let prev = (i + n - 1) % n;
            let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
            let ep = m
                .powers()
                .get(&problem.variables[prev])
                .copied()
                .unwrap_or(0) as i32;
            if ep - ei > shift[i] {
                shift[i] = ep - ei;
            }
        }
    }
    let one_plus_t = Poly::one().add(&Poly::var(&t_var), limits).ok()?;
    let mut cleared_ut = Poly::zero();
    for (m, c) in raw_target_p.terms() {
        let deg_m = m.degree();
        let mut term = Poly::constant(c.clone());
        if deg_m > 0 {
            term = term
                .mul(&one_plus_t.pow(deg_m, limits).ok()?, limits)
                .ok()?;
        }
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
                term = term
                    .mul(&Poly::var(&u_vars[i]).pow(exp_u, limits).ok()?, limits)
                    .ok()?;
            }
        }
        cleared_ut = cleared_ut.add(&term, limits).ok()?;
    }
    if cleared_ut.degree() > 12 {
        return None;
    }

    let mut monom_u = Poly::one();
    for (i, &sh) in shift.iter().enumerate() {
        if sh > 0 {
            monom_u = monom_u
                .mul(&Poly::var(&u_vars[i]).pow(sh as u32, limits).ok()?, limits)
                .ok()?;
        }
    }

    let mut child_assumps: Vec<Relation> = u_vars
        .iter()
        .map(|u| Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();
    child_assumps.push(Relation {
        lhs: Expr::Var(t_var.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let p_op = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
        RelOp::Gt
    } else {
        RelOp::Ge
    };
    let child_prob = Problem {
        variables: child_vars,
        assumptions: child_assumps,
        goal: Relation {
            lhs: cleared_ut.to_expr(),
            op: p_op,
            rhs: Expr::int(0),
        },
    };
    if crate::counterexample::find_counterexample(&child_prob, 128).is_some() {
        return None;
    }

    let is_plain_cert = |c: &ProofCert| {
        c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
    };
    let child_cert = {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        crate::sos::prove_via_sparse_newton_sos(&child_prob, limits)
            .filter(is_plain_cert)
            .or_else(|| {
                crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits).filter(is_plain_cert)
            })
            .or_else(|| {
                if n < max_sos_vars {
                    crate::sos::prove_inequality_sos_no_homog(
                        &child_prob,
                        max_mult_deg.min(2),
                        max_sos_deg.max(6),
                        max_sos_vars,
                        limits,
                    )
                    .filter(is_plain_cert)
                } else {
                    None
                }
            })
            .or_else(|| prove_via_buffalo_way(&child_prob, false, limits).filter(is_plain_cert))
            .or_else(|| prove_via_buffalo_way(&child_prob, true, limits).filter(is_plain_cert))?
    };

    // Pure-L0 replay: lift `__gp = (prod v_i)^(1/n) > 0`, prove `__gp - 1 >= 0`, and map
    // `__gt -> __gp - 1`, `__gu_k -> __gp^k * prod_{j=k}^{n-2} v_j` (pure polynomials!).
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut guard_budget = 6usize;
    let mut gh = |ob: &proof::DomainObligation| {
        crate::sos::prove_domain_obligation(ob, &mut guard_budget, limits)
    };
    if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut gh)
        || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut gh)
    {
        return None;
    }
    let mut v_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        v_pos_steps.push(builder.prove_pos(&Expr::Var(v.clone()))?);
    }
    let mut prod_pos = v_pos_steps[0];
    for &vs in &v_pos_steps[1..] {
        prod_pos = builder.push_step(L0Rule::MulPos(prod_pos, vs));
    }
    let prod_pos = builder.push_step(L0Rule::PolyIdentity {
        target: prod_poly.to_expr(),
        base: Some(prod_pos),
        ideal_terms: vec![],
    });

    let gp_var = "__gp".to_string();
    let lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(verify::RadicalLift {
        var: gp_var.clone(),
        radicand: prod_poly.to_expr(),
        nonneg_step: prod_pos,
        degree: n as u32,
    });
    let gp_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
    let gp_eq = builder.push_step(L0Rule::RadicalEq(lidx)); // `__gp^n - prod_poly = 0`
    let gp_poly = Poly::var(&gp_var);
    let gp_eq_poly = gp_poly
        .pow(n as u32, limits)
        .ok()?
        .sub(prod_poly, limits)
        .ok()?;

    // Prove `__gp - 1 >= 0` via `DivPosFactor` on `M = 1 + __gp + ... + __gp^{n-1} > 0`.
    let prod_ge_step = builder.push_step(L0Rule::Assume(prod_ge_idx));
    let gpn_minus_1 = gp_poly
        .pow(n as u32, limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let gpn_ge_1 = builder.push_step(L0Rule::PolyIdentity {
        target: gpn_minus_1.to_expr(),
        base: Some(prod_ge_step),
        ideal_terms: vec![(Expr::int(1), gp_eq)],
    });
    let mut geom_sum_p = Poly::one();
    let mut geom_sum_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    let mut cur_gp_pow = gp_pos;
    for k in 1..n {
        if k > 1 {
            cur_gp_pow = builder.push_step(L0Rule::MulPos(cur_gp_pow, gp_pos));
        }
        geom_sum_s = builder.push_step(L0Rule::AddNonNeg(geom_sum_s, cur_gp_pow));
        geom_sum_p = geom_sum_p
            .add(&gp_poly.pow(k as u32, limits).ok()?, limits)
            .ok()?;
    }
    let geom_sum_pos = builder.push_step(L0Rule::PolyIdentity {
        target: geom_sum_p.to_expr(),
        base: Some(geom_sum_s),
        ideal_terms: vec![],
    });
    let gp_minus_1_expr = Expr::mk_sub(Expr::Var(gp_var.clone()), Expr::int(1));
    let t_nn_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: gpn_ge_1,
        pos_factor_step: geom_sum_pos,
        quotient: gp_minus_1_expr.clone(),
    });

    // Build pure-polynomial back-substitution and positivity steps for `__gu_k`.
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    back_sub.insert(t_var, gp_minus_1_expr);
    let mut u_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for (k, u_var) in u_vars.iter().enumerate().take(n) {
        let mut p = Poly::one();
        let mut s_opt: Option<usize> = None;
        for _ in 0..k {
            p = p.mul(&gp_poly, limits).ok()?;
            s_opt = Some(match s_opt {
                None => gp_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, gp_pos)),
            });
        }
        for j in k..(n - 1) {
            p = p.mul(&Poly::var(&problem.variables[j]), limits).ok()?;
            s_opt = Some(match s_opt {
                None => v_pos_steps[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, v_pos_steps[j])),
            });
        }
        let s_raw = s_opt?;
        let s_id = builder.push_step(L0Rule::PolyIdentity {
            target: p.to_expr(),
            base: Some(s_raw),
            ideal_terms: vec![],
        });
        back_sub.insert(u_var.clone(), p.to_expr());
        u_pos_steps.push(s_id);
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(child_cert.steps.len());
    for rule in &child_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    u_pos_steps[*j]
                } else if *j == n {
                    t_nn_step
                } else {
                    return None;
                }
            }
            other => {
                let r = map_rule_exprs(other, &back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let mapped_concl = *step_remap.get(child_cert.conclusion)?;

    // Bridge `cleared_ut(back_sub)` to `monom_u(back_sub) * raw_target_p` modulo `__gp^n - prod_poly = 0`!
    let cleared_sub_p =
        Poly::from_expr(&cleared_ut.to_expr().substitute(&back_sub), limits).ok()?;
    let monom_sub_p = Poly::from_expr(&monom_u.to_expr().substitute(&back_sub), limits).ok()?;
    let wanted_prod = monom_sub_p.mul(&raw_target_p, limits).ok()?;
    let gap = wanted_prod.sub(&cleared_sub_p, limits).ok()?;
    let ideal_terms = if gap.is_zero() {
        vec![]
    } else {
        let q = crate::constraint_homog::exact_poly_div(&gap, &gp_eq_poly, limits)?;
        vec![(q.to_expr(), gp_eq)]
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_prod.to_expr(),
        base: Some(mapped_concl),
        ideal_terms,
    });
    // Prove `monom_sub_p > 0` via `MulPos` on `u_pos_steps`.
    let concl = if monom_sub_p == Poly::one() {
        prod_step
    } else {
        let mut m_pos_opt: Option<usize> = None;
        for (i, &sh) in shift.iter().enumerate() {
            for _ in 0..sh {
                m_pos_opt = Some(match m_pos_opt {
                    None => u_pos_steps[i],
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, u_pos_steps[i])),
                });
            }
        }
        let m_pos_raw = m_pos_opt?;
        let m_pos = builder.push_step(L0Rule::PolyIdentity {
            target: monom_sub_p.to_expr(),
            base: Some(m_pos_raw),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: m_pos,
            quotient: raw_target_p.to_expr(),
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ===========================================================================
// Wave 3: Square-Root Variable Lifting (`v_i = u_i^2`, `u_i = sqrt(v_i) >= 0`)
// ===========================================================================

type CompoundSqrtRad = (Expr, BTreeMap<String, u32>, BTreeMap<String, u32>);
type FactoredSqrtRad = (Expr, BTreeMap<String, u32>, Expr);

fn subst_sqrt_var_expr(
    e: &Expr,
    var_to_u: &BTreeMap<String, String>,
    allow_compound: bool,
    compound_rads: &mut Vec<CompoundSqrtRad>,
    factored_rads: &mut Vec<FactoredSqrtRad>,
    limits: PolyLimits,
) -> (Expr, bool) {
    let try_lift_sqrt_arg = |arg: &Expr,
                             num_pow: u32,
                             compound_rads: &mut Vec<CompoundSqrtRad>,
                             factored_rads: &mut Vec<FactoredSqrtRad>|
     -> Option<Expr> {
        if let Expr::Var(v) = arg
            && let Some(u) = var_to_u.get(v)
        {
            let ue = Expr::Var(u.clone());
            return Some(if num_pow == 1 {
                ue
            } else {
                Expr::mk_pow(ue, Expr::int(num_pow as i64))
            });
        }
        if allow_compound
            && !arg.has_radicals()
            && let Ok((rn, rd)) = Poly::rational_from_expr(arg, limits)
            && rn.num_terms() == 1
            && rd.num_terms() == 1
            && let Some((mn, cn)) = rn.terms().iter().next()
            && let Some((md, cd)) = rd.terms().iter().next()
            && cn.is_one()
            && cd.is_one()
            && (mn.degree() + md.degree() >= 2 || md.degree() >= 1)
            && mn.powers().keys().all(|v| var_to_u.contains_key(v))
            && md.powers().keys().all(|v| var_to_u.contains_key(v))
        {
            if !compound_rads.iter().any(|(re, _, _)| re == arg) {
                compound_rads.push((arg.clone(), mn.powers().clone(), md.powers().clone()));
            }
            let build_mon_u = |pows: &BTreeMap<String, u32>| -> Option<Expr> {
                if pows.is_empty() {
                    return Some(Expr::int(1));
                }
                let mut prod_e: Option<Expr> = None;
                for (v, &ev) in pows {
                    let u = var_to_u.get(v)?;
                    let total_e = ev.checked_mul(num_pow)?;
                    let fac = if total_e == 1 {
                        Expr::Var(u.clone())
                    } else {
                        Expr::mk_pow(Expr::Var(u.clone()), Expr::int(total_e as i64))
                    };
                    prod_e = Some(match prod_e {
                        None => fac,
                        Some(prev) => Expr::mk_mul(prev, fac),
                    });
                }
                prod_e
            };
            let num_e = build_mon_u(mn.powers())?;
            if md.powers().is_empty() {
                return Some(num_e);
            }
            let den_e = build_mon_u(md.powers())?;
            return Some(Expr::mk_div(num_e, den_e));
        }
        if allow_compound
            && num_pow == 1
            && !arg.has_radicals()
            && arg.denominators().is_empty()
            && let Ok(p) = Poly::from_expr(arg, limits)
            && p.num_terms() >= 2
            && p.terms()
                .keys()
                .all(|m| m.powers().keys().all(|v| var_to_u.contains_key(v)))
        {
            let mut gcd_pows: BTreeMap<String, u32> = BTreeMap::new();
            for v in var_to_u.keys() {
                let min_e = p
                    .terms()
                    .keys()
                    .map(|m| m.powers().get(v).copied().unwrap_or(0))
                    .min()
                    .unwrap_or(0);
                if min_e >= 1 {
                    gcd_pows.insert(v.clone(), min_e);
                }
            }
            if !gcd_pows.is_empty() {
                let mut rem_p = Poly::zero();
                let mut ok = true;
                for (m, c) in p.terms() {
                    let mut term = Poly::constant(c.clone());
                    for (v, &e) in m.powers() {
                        let sub = gcd_pows.get(v).copied().unwrap_or(0);
                        if e > sub {
                            if let Ok(vp) = Poly::var(v).pow(e - sub, limits)
                                && let Ok(nt) = term.mul(&vp, limits)
                            {
                                term = nt;
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        break;
                    }
                    if let Ok(nr) = rem_p.add(&term, limits) {
                        rem_p = nr;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && rem_p.num_terms() >= 2 {
                    let rem_e = rem_p.to_expr();
                    if !factored_rads.iter().any(|(re, _, _)| re == arg) {
                        factored_rads.push((arg.clone(), gcd_pows.clone(), rem_e.clone()));
                    }
                    let mut mon_u: Option<Expr> = None;
                    for (v, &ev) in &gcd_pows {
                        let u = var_to_u.get(v)?;
                        let fac = if ev == 1 {
                            Expr::Var(u.clone())
                        } else {
                            Expr::mk_pow(Expr::Var(u.clone()), Expr::int(ev as i64))
                        };
                        mon_u = Some(match mon_u {
                            None => fac,
                            Some(prev) => Expr::mk_mul(prev, fac),
                        });
                    }
                    let mut dummy_c = Vec::new();
                    let mut dummy_f = Vec::new();
                    let (rem_u, _) = subst_sqrt_var_expr(
                        &rem_e,
                        var_to_u,
                        false,
                        &mut dummy_c,
                        &mut dummy_f,
                        limits,
                    );
                    return Some(Expr::mk_mul(
                        mon_u?,
                        Expr::Call("sqrt".to_string(), vec![rem_u]),
                    ));
                }
            }
        }
        None
    };

    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            if let Some(lifted) = try_lift_sqrt_arg(&args[0], 1, compound_rads, factored_rads) {
                return (lifted, true);
            }
            let (inner, ch) = subst_sqrt_var_expr(
                &args[0],
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::Call("sqrt".to_string(), vec![inner]), ch)
        }
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && *r.denom() == BigInt::from(2)
                && let Some(num_p) = r.numer().to_u32()
                && num_p >= 1
                && let Some(lifted) = try_lift_sqrt_arg(base, num_p, compound_rads, factored_rads)
            {
                return (lifted, true);
            }
            let (nb, ch1) = subst_sqrt_var_expr(
                base,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            let (ne, ch2) = subst_sqrt_var_expr(
                exp,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_pow(nb, ne), ch1 || ch2)
        }
        Expr::Var(v) => {
            if let Some(u) = var_to_u.get(v) {
                (Expr::mk_pow(Expr::Var(u.clone()), Expr::int(2)), false)
            } else {
                (e.clone(), false)
            }
        }
        Expr::Num(_) => (e.clone(), false),
        Expr::Neg(a) => {
            let (na, ch) = subst_sqrt_var_expr(
                a,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_neg(na), ch)
        }
        Expr::Add(a, b) => {
            let (na, c1) = subst_sqrt_var_expr(
                a,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            let (nb, c2) = subst_sqrt_var_expr(
                b,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_add(na, nb), c1 || c2)
        }
        Expr::Sub(a, b) => {
            let (na, c1) = subst_sqrt_var_expr(
                a,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            let (nb, c2) = subst_sqrt_var_expr(
                b,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_sub(na, nb), c1 || c2)
        }
        Expr::Mul(a, b) => {
            let (na, c1) = subst_sqrt_var_expr(
                a,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            let (nb, c2) = subst_sqrt_var_expr(
                b,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_mul(na, nb), c1 || c2)
        }
        Expr::Div(a, b) => {
            let (na, c1) = subst_sqrt_var_expr(
                a,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            let (nb, c2) = subst_sqrt_var_expr(
                b,
                var_to_u,
                allow_compound,
                compound_rads,
                factored_rads,
                limits,
            );
            (Expr::mk_div(na, nb), c1 || c2)
        }
        Expr::Call(name, args) => {
            let mut ch_any = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                let (na, c) = subst_sqrt_var_expr(
                    a,
                    var_to_u,
                    allow_compound,
                    compound_rads,
                    factored_rads,
                    limits,
                );
                ch_any |= c;
                new_args.push(na);
            }
            (Expr::Call(name.clone(), new_args), ch_any)
        }
    }
}

/// Pure-L0 Square-Root Variable Lifting (`v_i = u_i^2`, `u_i = sqrt(v_i) >= 0` or `> 0`):
/// Handles positive/nonneg orthant goals (and post-Ravi triangle goals like `chen_neq_P17`!)
/// containing `sqrt(v_i)` (or `v_i^(1/2)` / `sqrt(prod v_i)`), solving the squared-variable
/// child problem via `strategy` and replaying in pure L0 via `RadicalLift(..., degree: 2)`.
pub fn prove_via_sqrt_var_subst(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let n = problem.variables.len();
    if !(1..=4).contains(&n) || problem.variables.iter().any(|v| v.starts_with("__su")) {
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

    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    let mut var_strict: Vec<bool> = Vec::with_capacity(n);
    for v in &problem.variables {
        if probe.prove_pos(&Expr::Var(v.clone())).is_some() {
            var_strict.push(true);
        } else if probe.prove_nonneg(&Expr::Var(v.clone())).is_some() {
            var_strict.push(false);
        } else {
            return None;
        }
    }
    let all_strict = var_strict.iter().all(|&s| s);

    let u_vars: Vec<String> = (0..n).map(|i| format!("__su{i}")).collect();
    let var_to_u: BTreeMap<String, String> = problem
        .variables
        .iter()
        .cloned()
        .zip(u_vars.iter().cloned())
        .collect();
    let mut compound_rads: Vec<CompoundSqrtRad> = Vec::new();
    let mut factored_rads: Vec<FactoredSqrtRad> = Vec::new();
    let (new_lhs, ch_l) = subst_sqrt_var_expr(
        &problem.goal.lhs,
        &var_to_u,
        all_strict,
        &mut compound_rads,
        &mut factored_rads,
        limits,
    );
    let (new_rhs, ch_r) = subst_sqrt_var_expr(
        &problem.goal.rhs,
        &var_to_u,
        all_strict,
        &mut compound_rads,
        &mut factored_rads,
        limits,
    );
    if !ch_l && !ch_r {
        return None;
    }

    let mut child_assumps: Vec<Relation> = u_vars
        .iter()
        .enumerate()
        .map(|(i, u)| Relation {
            lhs: Expr::Var(u.clone()),
            op: if var_strict[i] { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        })
        .collect();
    let mut extra_orig_indices: Vec<usize> = Vec::new();
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        let is_var_sign = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero())
            || matches!((&a.lhs, a.op, &a.rhs), (Expr::Num(r), RelOp::Lt | RelOp::Le, Expr::Var(_)) if r.is_zero());
        if is_var_sign {
            continue;
        }
        if a.lhs.has_radicals() || a.rhs.has_radicals() {
            return None;
        }
        let (al, _) = subst_sqrt_var_expr(
            &a.lhs,
            &var_to_u,
            all_strict,
            &mut compound_rads,
            &mut factored_rads,
            limits,
        );
        let (ar, _) = subst_sqrt_var_expr(
            &a.rhs,
            &var_to_u,
            all_strict,
            &mut compound_rads,
            &mut factored_rads,
            limits,
        );
        let child_rel = if a.op == RelOp::Eq
            && (!al.denominators().is_empty() || !ar.denominators().is_empty())
            && let (Ok((anl, adl)), Ok((anr, adr))) = (
                Poly::rational_from_expr(&al, limits),
                Poly::rational_from_expr(&ar, limits),
            )
            && let (Ok(lhs_p), Ok(rhs_p)) = (anl.mul(&adr, limits), anr.mul(&adl, limits))
        {
            Relation {
                lhs: lhs_p.to_expr(),
                op: RelOp::Eq,
                rhs: rhs_p.to_expr(),
            }
        } else {
            Relation {
                lhs: al,
                op: a.op,
                rhs: ar,
            }
        };
        child_assumps.push(child_rel);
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
        crate::rad_env::prove_via_radical_squaring(&child_prob, limits)
            .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits))
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree,
                    config.max_sos_degree,
                    config.max_sos_vars,
                    limits,
                )
            })
            .or_else(|| prove_via_buffalo_way(&child_prob, false, limits))
            .or_else(|| crate::rad_env::prove_via_cyclic_radical_term_envelope(&child_prob, limits))
            .or_else(|| {
                crate::constraint_homog::prove_via_drop_unused_constraints(
                    &child_prob,
                    strategy,
                    config,
                    limits,
                )
            })
            .or_else(|| match strategy.solve(&child_prob, config) {
                crate::SolveOutcome::Proved(c) => Some(c),
                _ => None,
            })?
    };

    let extra_pairs: Vec<(usize, bool)> =
        extra_orig_indices.into_iter().map(|i| (i, false)).collect();
    let cert = replay_sqrt_var_cert(
        problem,
        &child_prob,
        &child_cert,
        &u_vars,
        &var_strict,
        &compound_rads,
        &factored_rads,
        &extra_pairs,
        limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn replay_sqrt_var_cert(
    problem: &Problem,
    child_prob: &Problem,
    child: &ProofCert,
    u_vars: &[String],
    var_strict: &[bool],
    compound_rads: &[CompoundSqrtRad],
    factored_rads: &[FactoredSqrtRad],
    extra_orig_indices: &[(usize, bool)],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if child.homogenization.is_some() {
        return None;
    }
    if let Some(cs) = &child.case_split {
        let var_map: BTreeMap<String, String> = u_vars
            .iter()
            .cloned()
            .zip(problem.variables.iter().cloned())
            .collect();
        let divs: BTreeMap<String, u32> = u_vars.iter().map(|u| (u.clone(), 2u32)).collect();
        let (mapped_split, is_sq_diff) =
            if let Some(ms) = replace_even_powers(&cs.split_expr, &var_map, &divs) {
                (ms, false)
            } else {
                // Handle linear variable-ordering split `u_i - u_j` (from Buffalo Way / WLOG on `u >= 0`):
                // equivalent to `v_i - v_j` via `NonNegSquareDiff` (`u_i^2 - u_j^2 >= 0 => u_i - u_j >= 0`)!
                let sp = Poly::from_expr(&cs.split_expr, limits).ok()?;
                let mut matched_pair: Option<(usize, usize)> = None;
                'pair: for i in 0..n {
                    for j in 0..n {
                        if i == j {
                            continue;
                        }
                        if let Ok(diff) = Poly::var(&u_vars[i]).sub(&Poly::var(&u_vars[j]), limits)
                            && sp == diff
                        {
                            matched_pair = Some((i, j));
                            break 'pair;
                        }
                    }
                }
                let (i, j) = matched_pair?;
                (
                    Expr::mk_sub(
                        Expr::Var(problem.variables[i].clone()),
                        Expr::Var(problem.variables[j].clone()),
                    ),
                    true,
                )
            };
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_orig_indices.to_vec();
        next_extra.push((new_orig_idx, is_sq_diff));

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nn_b = replay_sqrt_var_cert(
            &nn_prob,
            child_prob,
            &cs.nonneg_branch,
            u_vars,
            var_strict,
            compound_rads,
            factored_rads,
            &next_extra,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let np_b = replay_sqrt_var_cert(
            &np_prob,
            child_prob,
            &cs.nonpos_branch,
            u_vars,
            var_strict,
            compound_rads,
            factored_rads,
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
    let mut var_sign_steps: Vec<usize> = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let s = if var_strict[i] {
            builder.prove_pos(&Expr::Var(v.clone()))?
        } else {
            builder.prove_nonneg(&Expr::Var(v.clone()))?
        };
        var_sign_steps.push(s);
    }

    // 1. Lift `__sr{i} = sqrt(v_i)` (`__sr{i}^2 - v_i = 0`).
    let sr_vars: Vec<String> = (0..n).map(|i| format!("__sr{i}")).collect();
    let mut sr_nn_steps: Vec<usize> = Vec::with_capacity(n);
    let mut sr_eq_steps: Vec<usize> = Vec::with_capacity(n);
    let mut u_to_sr: BTreeMap<String, Expr> = BTreeMap::new();
    for i in 0..n {
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: sr_vars[i].clone(),
            radicand: Expr::Var(problem.variables[i].clone()),
            nonneg_step: var_sign_steps[i],
            degree: 2,
        });
        let rn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let re = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&sr_vars[i]), rn);
        if var_strict[i] {
            builder.pos_steps.insert(Poly::var(&sr_vars[i]), rn);
        }
        sr_nn_steps.push(rn);
        sr_eq_steps.push(re);
        u_to_sr.insert(u_vars[i].clone(), Expr::Var(sr_vars[i].clone()));
    }

    // 2. Lift compound monomial/rational sqrts `__srm{k} = sqrt(N/D) > 0` and prove
    //    `P_den * __srm{k} - P_num = 0` where `P_num = prod __sr_i^{e_i}`, `P_den = prod __sr_j^{f_j}`.
    #[allow(clippy::type_complexity)]
    let mut compound_eqs: Vec<(String, Poly, Poly, Option<usize>, usize)> = Vec::new();
    for (ci, (rad_expr, num_pows, den_pows)) in compound_rads.iter().enumerate() {
        let mut num_factors: Vec<usize> = Vec::new();
        for (v, &ev) in num_pows {
            let vi = problem.variables.iter().position(|pv| pv == v)?;
            if !var_strict[vi] {
                return None;
            }
            for _ in 0..ev {
                num_factors.push(vi);
            }
        }
        let mut den_factors: Vec<usize> = Vec::new();
        for (v, &ev) in den_pows {
            let vi = problem.variables.iter().position(|pv| pv == v)?;
            if !var_strict[vi] {
                return None;
            }
            for _ in 0..ev {
                den_factors.push(vi);
            }
        }
        if num_factors.is_empty() && den_factors.is_empty() {
            return None;
        }
        let (n_poly, d_poly) = Poly::rational_from_expr(rad_expr, limits).ok()?;
        if !den_factors.is_empty() {
            let mut d_pos = var_sign_steps[den_factors[0]];
            for &vi in &den_factors[1..] {
                d_pos = builder.push_step(L0Rule::MulPos(d_pos, var_sign_steps[vi]));
            }
            let d_pos = builder.push_step(L0Rule::PolyIdentity {
                target: d_poly.to_expr(),
                base: Some(d_pos),
                ideal_terms: vec![],
            });
            builder.pos_steps.insert(d_poly.clone(), d_pos);
            builder.nonneg_steps.insert(d_poly.clone(), d_pos);
            if !builder.guard_all_denominators(rad_expr) {
                return None;
            }
        }
        let n_pos = if num_factors.is_empty() {
            let one_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
            builder.push_step(L0Rule::PolyIdentity {
                target: n_poly.to_expr(),
                base: Some(one_s),
                ideal_terms: vec![],
            })
        } else {
            let mut m_pos = var_sign_steps[num_factors[0]];
            for &vi in &num_factors[1..] {
                m_pos = builder.push_step(L0Rule::MulPos(m_pos, var_sign_steps[vi]));
            }
            builder.push_step(L0Rule::PolyIdentity {
                target: n_poly.to_expr(),
                base: Some(m_pos),
                ideal_terms: vec![],
            })
        };
        let srm_var = format!("__srm{ci}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: srm_var.clone(),
            radicand: rad_expr.clone(),
            nonneg_step: n_pos,
            degree: 2,
        });
        let rm_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let rm_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&srm_var), rm_pos);
        builder.nonneg_steps.insert(Poly::var(&srm_var), rm_pos);

        let (pu_poly, pu_pos) = if num_factors.is_empty() {
            (
                Poly::one(),
                builder.push_step(L0Rule::ConstPos(BigRational::one())),
            )
        } else {
            let mut p = Poly::var(&sr_vars[num_factors[0]]);
            let mut ps = sr_nn_steps[num_factors[0]];
            for &vi in &num_factors[1..] {
                p = p.mul(&Poly::var(&sr_vars[vi]), limits).ok()?;
                ps = builder.push_step(L0Rule::MulPos(ps, sr_nn_steps[vi]));
            }
            (p, ps)
        };
        let (pd_poly, pd_pos_opt) = if den_factors.is_empty() {
            (Poly::one(), None)
        } else {
            let mut p = Poly::var(&sr_vars[den_factors[0]]);
            let mut ps = sr_nn_steps[den_factors[0]];
            for &vi in &den_factors[1..] {
                p = p.mul(&Poly::var(&sr_vars[vi]), limits).ok()?;
                ps = builder.push_step(L0Rule::MulPos(ps, sr_nn_steps[vi]));
            }
            (p, Some(ps))
        };

        let rm_p = Poly::var(&srm_var);
        let rm2_p = rm_p.pow(2, limits).ok()?;
        let mut ideal: Vec<(Expr, usize)> = vec![(Expr::int(1), rm_eq)];
        for t in 0..den_factors.len() {
            let mut coeff = rm2_p.clone();
            for &vs in &den_factors[..t] {
                coeff = coeff.mul(&Poly::var(&problem.variables[vs]), limits).ok()?;
            }
            for &vs in &den_factors[(t + 1)..] {
                coeff = coeff
                    .mul(&Poly::var(&sr_vars[vs]).pow(2, limits).ok()?, limits)
                    .ok()?;
            }
            ideal.push((coeff.to_expr(), sr_eq_steps[den_factors[t]]));
        }
        for t in 0..num_factors.len() {
            let mut coeff = Poly::one();
            for &vs in &num_factors[..t] {
                coeff = coeff.mul(&Poly::var(&problem.variables[vs]), limits).ok()?;
            }
            for &vs in &num_factors[(t + 1)..] {
                coeff = coeff
                    .mul(&Poly::var(&sr_vars[vs]).pow(2, limits).ok()?, limits)
                    .ok()?;
            }
            ideal.push((coeff.neg().to_expr(), sr_eq_steps[num_factors[t]]));
        }
        let pd_rm_p = pd_poly.mul(&rm_p, limits).ok()?;
        let sum_p = pd_rm_p.add(&pu_poly, limits).ok()?;
        let diff_p = pd_rm_p.sub(&pu_poly, limits).ok()?;
        let prod_eq = builder.push_step(L0Rule::PolyIdentity {
            target: sum_p.mul(&diff_p, limits).ok()?.to_expr(),
            base: None,
            ideal_terms: ideal,
        });
        let pd_rm_pos = match pd_pos_opt {
            None => rm_pos,
            Some(pdp) => builder.push_step(L0Rule::MulPos(pdp, rm_pos)),
        };
        let sum_pos = builder.push_step(L0Rule::AddNonNeg(pd_rm_pos, pu_pos));
        let sum_pos = builder.push_step(L0Rule::PolyIdentity {
            target: sum_p.to_expr(),
            base: Some(sum_pos),
            ideal_terms: vec![],
        });
        let srm_eq_pu = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_eq,
            pos_factor_step: sum_pos,
            quotient: diff_p.to_expr(),
        });
        compound_eqs.push((srm_var, pu_poly, pd_poly, pd_pos_opt, srm_eq_pu));
    }

    // 3. Bridge polynomial `orig_p` (in `v_i`) to `sr_p` (in `__sr_i`) modulo `__sr_i^2 - v_i = 0`.
    let bridge_v_to_sr = |p: &Poly| -> Option<(Poly, Vec<(Expr, usize)>)> {
        let mut cur = p.clone();
        let mut ideal: Vec<(Expr, usize)> = Vec::new();
        for i in 0..n {
            let sr2 = Poly::var(&sr_vars[i]).pow(2, limits).ok()?;
            let (rem, q) = div_by_monic_var_eq(&cur, &problem.variables[i], &sr2, false, limits)?;
            if !q.is_zero() {
                ideal.push((q.to_expr(), sr_eq_steps[i]));
            }
            cur = rem;
        }
        Some((cur, ideal))
    };

    let mut extra_sr_steps: Vec<usize> = Vec::with_capacity(extra_orig_indices.len());
    for &(orig_i, is_sq_diff) in extra_orig_indices {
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
        let (sr_p, ideal) = bridge_v_to_sr(&orig_p)?;
        let neg_ideal: Vec<(Expr, usize)> = ideal
            .into_iter()
            .map(|(e, s)| (Expr::mk_neg(e), s))
            .collect();
        let bridged = builder.push_step(L0Rule::PolyIdentity {
            target: sr_p.to_expr(),
            base: Some(a_step),
            ideal_terms: neg_ideal,
        });
        if is_sq_diff {
            // `sr_p == __sr_i^2 - __sr_j^2 >= 0` -> `NonNegSquareDiff` -> `__sr_i - __sr_j >= 0`!
            let mut found_ij: Option<(usize, usize)> = None;
            'find_ij: for i in 0..n {
                for j in 0..n {
                    if i == j {
                        continue;
                    }
                    if let Ok(d2) = Poly::var(&sr_vars[i]).pow(2, limits).and_then(|a| {
                        Poly::var(&sr_vars[j])
                            .pow(2, limits)
                            .and_then(|b| a.sub(&b, limits))
                    }) && sr_p == d2
                    {
                        found_ij = Some((i, j));
                        break 'find_ij;
                    }
                }
            }
            let (i, j) = found_ij?;
            let lin_diff = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: sr_nn_steps[i],
                rhs_nonneg: sr_nn_steps[j],
                sq_diff: bridged,
            });
            extra_sr_steps.push(lin_diff);
        } else {
            extra_sr_steps.push(bridged);
        }
    }

    // Match nested child `radical_lifts` against original `sqrt` radicands (including rational
    // radicands like `(__ry + __rz)/2` after Ravi substitution!).
    let base_lift_offset = builder.radical_lifts.len();
    let mut orig_sqrt_rads: Vec<(Poly, Poly, Expr)> = Vec::new();
    for rad in problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
        .chain(factored_rads.iter().map(|(_, _, rem_e)| rem_e.clone()))
    {
        if let Ok((rn, rd)) = Poly::rational_from_expr(&rad, limits) {
            orig_sqrt_rads.push((rn, rd, rad));
        }
    }
    #[allow(clippy::type_complexity)]
    let mut child_lift_eq_bridges: Vec<Option<(Poly, Poly, Vec<(Expr, usize)>)>> =
        vec![None; child.radical_lifts.len()];
    let mut child_lift_orig_rad: Vec<(Expr, u32, String)> =
        Vec::with_capacity(child.radical_lifts.len());
    for rl in &child.radical_lifts {
        let sub_rad = rl.radicand.substitute(&u_to_sr);
        if rl.degree == 2
            && let Ok((sn, sd)) = Poly::rational_from_expr(&sub_rad, limits)
        {
            let mut found = None;
            for (on, od, oe) in &orig_sqrt_rads {
                if *od == sd
                    && let Some((sr_on, ideal)) = bridge_v_to_sr(on)
                    && sr_on == sn
                {
                    found = Some((oe.clone(), on.clone(), od.clone(), ideal));
                    break;
                }
            }
            if let Some((oe, on, od, ideal)) = found {
                let idx_local = child_lift_orig_rad.len();
                child_lift_eq_bridges[idx_local] = Some((on, od, ideal));
                child_lift_orig_rad.push((oe, rl.degree, rl.var.clone()));
                continue;
            }
        }
        child_lift_orig_rad.push((sub_rad, rl.degree, rl.var.clone()));
    }

    let mut step_remap: Vec<usize> = Vec::with_capacity(child.steps.len());
    let mut child_lift_nn_mapped: Vec<Option<usize>> = vec![None; child.radical_lifts.len()];
    for (c_idx, rule) in child.steps.iter().enumerate() {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    sr_nn_steps[*j]
                } else {
                    *extra_sr_steps.get(*j - n)?
                }
            }
            L0Rule::RadicalNonNeg(idx) => {
                builder.push_step(L0Rule::RadicalNonNeg(base_lift_offset + *idx))
            }
            L0Rule::RadicalEq(idx) => {
                let raw_eq = builder.push_step(L0Rule::RadicalEq(base_lift_offset + *idx));
                if let Some((on, od, ideal)) =
                    child_lift_eq_bridges.get(*idx).and_then(|x| x.as_ref())
                {
                    let (_, _, ref rvar) = child_lift_orig_rad[*idx];
                    let sr_on = bridge_v_to_sr(on)?.0;
                    let want = od
                        .mul(&Poly::var(rvar).pow(2, limits).ok()?, limits)
                        .ok()?
                        .sub(&sr_on, limits)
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
                let r = map_rule_exprs(other, &u_to_sr, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
        for (li, rl) in child.radical_lifts.iter().enumerate() {
            if rl.nonneg_step == c_idx {
                let nn_step = if let Some((ref on, _, ref ideal)) = child_lift_eq_bridges[li] {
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
    // Bridge factored monomial-times-poly sqrts `__srf{k} = sqrt(M * R)` to `(prod __sr_i^{e_i}) * sqrt(R)`.
    for (fi, (orig_arg, gcd_pows, rem_e)) in factored_rads.iter().enumerate() {
        let r_lidx = builder
            .radical_lifts
            .iter()
            .position(|rl| rl.degree == 2 && rl.radicand == *rem_e)?;
        let r_var = builder.radical_lifts[r_lidx].var.clone();
        let r_nn_step = builder.radical_lifts[r_lidx].nonneg_step;
        let r_rad_nn = builder.push_step(L0Rule::RadicalNonNeg(r_lidx));
        let r_rad_eq = builder.push_step(L0Rule::RadicalEq(r_lidx));
        let mut factors: Vec<usize> = Vec::new();
        for (v, &ev) in gcd_pows {
            let vi = problem.variables.iter().position(|pv| pv == v)?;
            if !var_strict[vi] {
                return None;
            }
            for _ in 0..ev {
                factors.push(vi);
            }
        }
        if factors.is_empty() {
            return None;
        }
        let mut m_pos = var_sign_steps[factors[0]];
        for &vi in &factors[1..] {
            m_pos = builder.push_step(L0Rule::MulPos(m_pos, var_sign_steps[vi]));
        }
        let orig_p = Poly::from_expr(orig_arg, limits).ok()?;
        let rem_p = Poly::from_expr(rem_e, limits).ok()?;
        let mr_pos_raw = builder.push_step(L0Rule::MulPos(m_pos, r_nn_step));
        let mr_pos = builder.push_step(L0Rule::PolyIdentity {
            target: orig_p.to_expr(),
            base: Some(mr_pos_raw),
            ideal_terms: vec![],
        });
        let srf_var = format!("__srf{fi}");
        let flidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: srf_var.clone(),
            radicand: orig_arg.clone(),
            nonneg_step: mr_pos,
            degree: 2,
        });
        let rf_pos = builder.push_step(L0Rule::RadicalNonNeg(flidx));
        let rf_eq = builder.push_step(L0Rule::RadicalEq(flidx));
        builder.pos_steps.insert(Poly::var(&srf_var), rf_pos);
        builder.nonneg_steps.insert(Poly::var(&srf_var), rf_pos);

        let mut pu_poly = Poly::var(&sr_vars[factors[0]]);
        let mut pu_pos = sr_nn_steps[factors[0]];
        for &vi in &factors[1..] {
            pu_poly = pu_poly.mul(&Poly::var(&sr_vars[vi]), limits).ok()?;
            pu_pos = builder.push_step(L0Rule::MulPos(pu_pos, sr_nn_steps[vi]));
        }
        let rhs_poly = pu_poly.mul(&Poly::var(&r_var), limits).ok()?;
        let rhs_pos = builder.push_step(L0Rule::MulPos(pu_pos, r_rad_nn));
        let mut ideal: Vec<(Expr, usize)> = vec![
            (Expr::int(1), rf_eq),
            (pu_poly.pow(2, limits).ok()?.neg().to_expr(), r_rad_eq),
        ];
        for t in 0..factors.len() {
            let mut coeff = rem_p.clone();
            for &vs in &factors[..t] {
                coeff = coeff.mul(&Poly::var(&problem.variables[vs]), limits).ok()?;
            }
            for &vs in &factors[(t + 1)..] {
                coeff = coeff
                    .mul(&Poly::var(&sr_vars[vs]).pow(2, limits).ok()?, limits)
                    .ok()?;
            }
            ideal.push((coeff.neg().to_expr(), sr_eq_steps[factors[t]]));
        }
        let rf_p = Poly::var(&srf_var);
        let sum_p = rf_p.add(&rhs_poly, limits).ok()?;
        let diff_p = rf_p.sub(&rhs_poly, limits).ok()?;
        let prod_eq = builder.push_step(L0Rule::PolyIdentity {
            target: sum_p.mul(&diff_p, limits).ok()?.to_expr(),
            base: None,
            ideal_terms: ideal,
        });
        let sum_pos = builder.push_step(L0Rule::AddNonNeg(rf_pos, rhs_pos));
        let sum_pos = builder.push_step(L0Rule::PolyIdentity {
            target: sum_p.to_expr(),
            base: Some(sum_pos),
            ideal_terms: vec![],
        });
        let srf_eq = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_eq,
            pos_factor_step: sum_pos,
            quotient: diff_p.to_expr(),
        });
        compound_eqs.push((srf_var, rhs_poly, Poly::one(), None, srf_eq));
    }
    for (de, s) in &child.denom_guards {
        builder
            .denom_guards
            .push((de.substitute(&u_to_sr), *step_remap.get(*s)?));
    }

    let child_concl = *step_remap.get(child.conclusion)?;
    let mut lifted_orig_lhs = problem.goal.lhs.clone();
    let mut lifted_orig_rhs = problem.goal.rhs.clone();
    for rl in &builder.radical_lifts {
        lifted_orig_lhs = lifted_orig_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_orig_rhs = lifted_orig_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    if lifted_orig_lhs.has_radicals() || lifted_orig_rhs.has_radicals() {
        return None;
    }
    let mut guard_budget = 8usize;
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

    let mut lifted_c_lhs = child_prob.goal.lhs.clone();
    let mut lifted_c_rhs = child_prob.goal.rhs.clone();
    for rl in &child.radical_lifts {
        lifted_c_lhs = lifted_c_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_c_rhs = lifted_c_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    let c_lhs_sr = lifted_c_lhs.substitute(&u_to_sr);
    let c_rhs_sr = lifted_c_rhs.substitute(&u_to_sr);
    let (c_nl, c_dl) = Poly::rational_from_expr(&c_lhs_sr, limits).ok()?;
    let (c_nr, c_dr) = Poly::rational_from_expr(&c_rhs_sr, limits).ok()?;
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

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (mut base_step, mut wanted_poly, mut div_den_opt) = if o_den == c_den {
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
    let mut have_poly = if div_den_opt.is_some() {
        o_den.mul(&child_target, limits).ok()?
    } else {
        child_target
    };
    for (srm_var, _, pd_poly, pd_pos_opt, _) in &compound_eqs {
        if let Some(pd_pos) = *pd_pos_opt {
            let max_d: u32 = wanted_poly
                .terms()
                .keys()
                .map(|m| m.powers().get(srm_var).copied().unwrap_or(0))
                .max()
                .unwrap_or(0);
            for _ in 0..max_d {
                base_step = if is_strict {
                    builder.push_step(L0Rule::MulPos(pd_pos, base_step))
                } else {
                    builder.push_step(L0Rule::MulNonNeg(pd_pos, base_step))
                };
                wanted_poly = wanted_poly.mul(pd_poly, limits).ok()?;
                have_poly = have_poly.mul(pd_poly, limits).ok()?;
                div_den_opt = Some(match div_den_opt {
                    None => pd_pos,
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, pd_pos)),
                });
            }
        }
    }
    let mut rem = wanted_poly.sub(&have_poly, limits).ok()?;
    let mut ideal: Vec<(Expr, usize)> = Vec::new();
    for (srm_var, pu_poly, pd_poly, pd_pos_opt, srm_eq) in &compound_eqs {
        if pd_pos_opt.is_none() {
            let (next_rem, q) = div_by_monic_var_eq(&rem, srm_var, pu_poly, true, limits)?;
            if !q.is_zero() {
                ideal.push((q.to_expr(), *srm_eq));
            }
            rem = next_rem;
        } else {
            let (pd_mon, pd_c) = pd_poly.terms().iter().next()?;
            if pd_poly.num_terms() != 1 || !pd_c.is_one() {
                return None;
            }
            let pd_srm = pd_poly.mul(&Poly::var(srm_var), limits).ok()?;
            let mut next_rem = Poly::zero();
            let mut q = Poly::zero();
            for (m, c) in rem.terms() {
                let k = m.powers().get(srm_var).copied().unwrap_or(0);
                if k == 0 {
                    let mut tp = Poly::constant(c.clone());
                    for (v, &e) in m.powers() {
                        tp = tp.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                    }
                    next_rem = next_rem.add(&tp, limits).ok()?;
                    continue;
                }
                let mut a_pows = m.powers().clone();
                a_pows.remove(srm_var);
                for (pv, &pe) in pd_mon.powers() {
                    let need = pe.checked_mul(k)?;
                    let have = a_pows.get(pv).copied().unwrap_or(0);
                    if have < need {
                        return None;
                    }
                    if have == need {
                        a_pows.remove(pv);
                    } else {
                        a_pows.insert(pv.clone(), have - need);
                    }
                }
                let mut a_poly = Poly::constant(c.clone());
                for (v, e) in a_pows {
                    a_poly = a_poly
                        .mul(&Poly::var(&v).pow(e, limits).ok()?, limits)
                        .ok()?;
                }
                let pu_k = pu_poly.pow(k, limits).ok()?;
                next_rem = next_rem
                    .add(&a_poly.mul(&pu_k, limits).ok()?, limits)
                    .ok()?;
                let mut geom = Poly::zero();
                for j in 0..k {
                    let term = pd_srm
                        .pow(j, limits)
                        .ok()?
                        .mul(&pu_poly.pow(k - 1 - j, limits).ok()?, limits)
                        .ok()?;
                    geom = geom.add(&term, limits).ok()?;
                }
                q = q.add(&a_poly.mul(&geom, limits).ok()?, limits).ok()?;
            }
            if !q.is_zero() {
                ideal.push((q.to_expr(), *srm_eq));
            }
            rem = next_rem;
        }
    }
    for i in 0..n {
        let sr2 = Poly::var(&sr_vars[i]).pow(2, limits).ok()?;
        let (next_rem, q) = div_by_monic_var_eq(&rem, &problem.variables[i], &sr2, false, limits)?;
        if !q.is_zero() {
            ideal.push((q.to_expr(), sr_eq_steps[i]));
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

// ===========================================================================
// Wave 3: Geometric-Mean `(a_1 * ... * a_n)^(1/n)` Cyclic Ratio Parametrization
// ===========================================================================

/// Detect whether `e` contains `root(prod, n)` or `prod^(1/n)` (or `sqrt(prod)` when `n == 2`)
/// matching `prod_poly = a_0 * ... * a_{n-1}`, returning the exact syntactic radicand `Expr`.
fn find_geom_mean_radicand(e: &Expr, prod_poly: &Poly, n: u32, limits: PolyLimits) -> Option<Expr> {
    if n == 2 {
        for r in e.sqrt_radicands() {
            if !r.has_radicals()
                && r.denominators().is_empty()
                && Poly::from_expr(&r, limits).ok().as_ref() == Some(prod_poly)
            {
                return Some(r);
            }
        }
    }
    for (r, deg) in e.frac_power_radicands() {
        if deg == n
            && !r.has_radicals()
            && r.denominators().is_empty()
            && Poly::from_expr(&r, limits).ok().as_ref() == Some(prod_poly)
        {
            return Some(r);
        }
    }
    None
}

/// Pure-L0 Geometric-Mean Cyclic Ratio Parametrization (`n in {2, 3, 4}`):
/// For positive-orthant goals containing `r = (a_0 * ... * a_{n-1})^(1/n)` (including goals with
/// additional `sqrt` atoms on one side that clear upon squaring, like `ineqmath_dev_34`, and
/// inhomogeneous goals like `ineqmath_train_268`):
/// lifts `__gr = (prod a_i)^(1/n) > 0`, substitutes `a_i = __gr * __gu_i / __gu_{(i+1)%n}`,
/// solves the radical-free child problem, and replays back via pure monomial `back_sub`
/// (`__gu_k -> __gr^k * prod_{j=k}^{n-2} a_j`) + `RadicalEq` + `DivPosFactor`.
pub fn prove_via_geom_mean_ratio_param(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=4).contains(&n) || problem.variables.iter().any(|v| v.starts_with("__g")) {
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

    // Require pure positive orthant (`v_i > 0` for all `i`, no other non-sign assumptions).
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    for v in &problem.variables {
        probe.prove_pos(&Expr::Var(v.clone()))?;
    }
    for a in &problem.assumptions {
        let is_var_pos = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero())
            || matches!((&a.lhs, a.op, &a.rhs), (Expr::Num(r), RelOp::Lt | RelOp::Le, Expr::Var(_)) if r.is_zero());
        if !is_var_pos {
            return None;
        }
    }

    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    let gm_rad = find_geom_mean_radicand(&problem.goal.lhs, &prod_poly, n as u32, limits)
        .or_else(|| find_geom_mean_radicand(&problem.goal.rhs, &prod_poly, n as u32, limits))?;

    let gr_var = "__gr".to_string();
    let u_vars: Vec<String> = (0..n).map(|i| format!("__gu{i}")).collect();
    let gm_lhs = problem
        .goal
        .lhs
        .replace_frac_power(&gm_rad, n as u32, &gr_var);
    let gm_rhs = problem
        .goal
        .rhs
        .replace_frac_power(&gm_rad, n as u32, &gr_var);

    // Check if squaring eliminates remaining `sqrt`s (e.g. `ineqmath_dev_34`:
    // `a/b + b/c + c/a >= sqrt(3)*sqrt(a^2+b^2+c^2) / (a*b*c)^(1/3)`).
    let extra_sqrt = gm_lhs.has_radicals() || gm_rhs.has_radicals();
    let (work_lhs, work_rhs, extra_sqrt_rads): (Expr, Expr, Vec<(Expr, String)>) = if !extra_sqrt {
        (gm_lhs.clone(), gm_rhs.clone(), vec![])
    } else {
        // Collect all remaining `sqrt` radicands (must be degree-2 `sqrt`s only).
        let mut s_rads: Vec<Expr> = gm_lhs
            .sqrt_radicands()
            .into_iter()
            .chain(gm_rhs.sqrt_radicands())
            .collect();
        s_rads.sort();
        s_rads.dedup();
        if s_rads.is_empty() || s_rads.len() > 2 {
            return None;
        }
        // Only square when squaring both sides yields a radical-free `L^2` and `R^2`
        // (i.e. each side is a monomial product of `sqrt`s and rational expressions).
        let mut l_sub = gm_lhs.clone();
        let mut r_sub = gm_rhs.clone();
        let mut lifted_s: Vec<(Expr, String)> = Vec::new();
        for (idx, sr) in s_rads.into_iter().enumerate() {
            if sr.has_radicals() || !sr.denominators().is_empty() {
                return None;
            }
            let sv = format!("__gs{idx}");
            l_sub = l_sub.replace_frac_power(&sr, 2, &sv);
            r_sub = r_sub.replace_frac_power(&sr, 2, &sv);
            lifted_s.push((sr, sv));
        }
        if l_sub.has_radicals() || r_sub.has_radicals() {
            return None;
        }
        let (ln, ld) = Poly::rational_from_expr(&l_sub, limits).ok()?;
        let (rn, rd) = Poly::rational_from_expr(&r_sub, limits).ok()?;
        // Square both sides and replace `__gs_k^2 -> sr_k`, checking all `__gs_k` vanish!
        let mut l2_n = ln.pow(2, limits).ok()?;
        let mut l2_d = ld.pow(2, limits).ok()?;
        let mut r2_n = rn.pow(2, limits).ok()?;
        let mut r2_d = rd.pow(2, limits).ok()?;
        for (sr, sv) in &lifted_s {
            let sr_p = Poly::from_expr(sr, limits).ok()?;
            let replace_sq = |p: &Poly| -> Option<Poly> {
                let mut acc = Poly::zero();
                for (m, c) in p.terms() {
                    let e = m.powers().get(sv).copied().unwrap_or(0);
                    if !e.is_multiple_of(2) {
                        return None;
                    }
                    let mut rem = Poly::constant(c.clone());
                    for (v, &ev) in m.powers() {
                        if v != sv {
                            rem = rem.mul(&Poly::var(v).pow(ev, limits).ok()?, limits).ok()?;
                        }
                    }
                    if e > 0 {
                        rem = rem.mul(&sr_p.pow(e / 2, limits).ok()?, limits).ok()?;
                    }
                    acc = acc.add(&rem, limits).ok()?;
                }
                Some(acc)
            };
            l2_n = replace_sq(&l2_n)?;
            l2_d = replace_sq(&l2_d)?;
            r2_n = replace_sq(&r2_n)?;
            r2_d = replace_sq(&r2_d)?;
        }
        (
            Expr::mk_div(l2_n.to_expr(), l2_d.to_expr()),
            Expr::mk_div(r2_n.to_expr(), r2_d.to_expr()),
            lifted_s,
        )
    };

    // Clear `work_lhs - work_rhs` ONCE, then try both cyclic ratio orientations:
    // - `rev = false`: `a_i = __gr * __gu_i / __gu_{(i+1)%n}`
    // - `rev = true`:  `a_i = __gr * __gu_{(i+1)%n} / __gu_i` (collapses telescoping denominators!)
    let (wnl, wdl) = Poly::rational_from_expr(&work_lhs, limits).ok()?;
    let (wnr, wdr) = Poly::rational_from_expr(&work_rhs, limits).ok()?;
    let w_raw = wnl
        .mul(&wdr, limits)
        .ok()?
        .sub(&wnr.mul(&wdl, limits).ok()?, limits)
        .ok()?;
    let work_target_p = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => w_raw,
        RelOp::Le | RelOp::Lt => w_raw.neg(),
        _ => return None,
    };
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);

    fn split_add_gm(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                split_add_gm(a, out);
                split_add_gm(b, out);
            }
            _ => out.push(e.clone()),
        }
    }
    let simplify_side_scaled = |side: &Expr, r_pow: u32| -> Option<Expr> {
        let mut terms = Vec::new();
        split_add_gm(side, &mut terms);
        let mut out = Vec::with_capacity(terms.len());
        for t in terms {
            let mut scaled = t;
            for _ in 0..r_pow {
                scaled = Expr::mk_mul(Expr::Var(gr_var.clone()), scaled);
            }
            let (np, dp) = poly_rational_cancel(&scaled, limits)
                .or_else(|| Poly::rational_from_expr(&scaled, limits).ok())?;
            if dp == Poly::one() {
                out.push(np.to_expr());
            } else {
                out.push(Expr::mk_div(np.to_expr(), dp.to_expr()));
            }
        }
        out.into_iter().reduce(Expr::mk_add)
    };

    struct GmOrientation {
        rev: bool,
        shift: Vec<i32>,
        min_r_exp: u32,
        uses_gr: bool,
        child_vars: Vec<String>,
        child_prob: Problem,
        child_prob_rat_opt: Option<(Problem, u32)>,
        ast_score: usize,
    }

    let mut orientations: Vec<GmOrientation> = Vec::with_capacity(2);
    for rev in [false, true] {
        let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
        for (i, v) in problem.variables.iter().enumerate() {
            let next_i = (i + 1) % n;
            let (num_u, den_u) = if rev {
                (&u_vars[next_i], &u_vars[i])
            } else {
                (&u_vars[i], &u_vars[next_i])
            };
            let ratio = Expr::mk_div(
                Expr::mk_mul(Expr::Var(gr_var.clone()), Expr::Var(num_u.clone())),
                Expr::Var(den_u.clone()),
            );
            fwd_sub.insert(v.clone(), ratio);
        }

        let mut shift = vec![0i32; n];
        for m in work_target_p.terms().keys() {
            for i in 0..n {
                let prev = (i + n - 1) % n;
                let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
                let ep = m
                    .powers()
                    .get(&problem.variables[prev])
                    .copied()
                    .unwrap_or(0) as i32;
                let need = if rev { ei - ep } else { ep - ei };
                if need > shift[i] {
                    shift[i] = need;
                }
            }
        }
        let mut cleared_poly = Poly::zero();
        let mut poly_ok = true;
        for (m, c) in work_target_p.terms() {
            let mut r_exp = m.powers().get(&gr_var).copied().unwrap_or(0);
            for v in &problem.variables {
                r_exp += m.powers().get(v).copied().unwrap_or(0);
            }
            let mut t = Poly::constant(c.clone());
            if r_exp > 0 {
                let Ok(rp) = Poly::var(&gr_var).pow(r_exp, limits) else {
                    poly_ok = false;
                    break;
                };
                let Ok(nt) = t.mul(&rp, limits) else {
                    poly_ok = false;
                    break;
                };
                t = nt;
            }
            for i in 0..n {
                let prev = (i + n - 1) % n;
                let ei = m.powers().get(&problem.variables[i]).copied().unwrap_or(0) as i32;
                let ep = m
                    .powers()
                    .get(&problem.variables[prev])
                    .copied()
                    .unwrap_or(0) as i32;
                let exp_u = (if rev { ep - ei } else { ei - ep } + shift[i]) as u32;
                if exp_u > 0 {
                    let Ok(up) = Poly::var(&u_vars[i]).pow(exp_u, limits) else {
                        poly_ok = false;
                        break;
                    };
                    let Ok(nt) = t.mul(&up, limits) else {
                        poly_ok = false;
                        break;
                    };
                    t = nt;
                }
            }
            if !poly_ok {
                break;
            }
            let Ok(nc) = cleared_poly.add(&t, limits) else {
                poly_ok = false;
                break;
            };
            cleared_poly = nc;
        }
        if !poly_ok || cleared_poly.is_zero() {
            continue;
        }

        // Factor out common positive power of `__gr` (`min_r_exp`) so homogeneous goals drop `__gr` completely!
        let min_r_exp = cleared_poly
            .terms()
            .keys()
            .map(|m| m.powers().get(&gr_var).copied().unwrap_or(0))
            .min()
            .unwrap_or(0);
        let mut reduced_poly = Poly::zero();
        for (m, c) in cleared_poly.terms() {
            let mut pows = m.powers().clone();
            if min_r_exp > 0
                && let Some(er) = pows.get_mut(&gr_var)
            {
                *er -= min_r_exp;
                if *er == 0 {
                    pows.remove(&gr_var);
                }
            }
            let mut t = Poly::constant(c.clone());
            for (v, &e) in &pows {
                let Ok(vp) = Poly::var(v).pow(e, limits) else {
                    poly_ok = false;
                    break;
                };
                let Ok(nt) = t.mul(&vp, limits) else {
                    poly_ok = false;
                    break;
                };
                t = nt;
            }
            if !poly_ok {
                break;
            }
            let Ok(nr) = reduced_poly.add(&t, limits) else {
                poly_ok = false;
                break;
            };
            reduced_poly = nr;
        }
        if !poly_ok {
            continue;
        }
        let uses_gr = reduced_poly
            .terms()
            .keys()
            .any(|m| m.powers().contains_key(&gr_var));

        let mut child_vars = u_vars.clone();
        if uses_gr {
            child_vars.push(gr_var.clone());
        }
        let child_assumps: Vec<Relation> = child_vars
            .iter()
            .map(|v| Relation {
                lhs: Expr::Var(v.clone()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            })
            .collect();
        let child_prob = Problem {
            variables: child_vars.clone(),
            assumptions: child_assumps,
            goal: Relation {
                lhs: reduced_poly.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::int(0),
            },
        };
        if crate::counterexample::find_counterexample(&child_prob, 128).is_some() {
            return None;
        }

        let child_prob_rat_opt: Option<(Problem, u32)> = if !extra_sqrt {
            let sub_l = work_lhs.substitute(&fwd_sub);
            let sub_r = work_rhs.substitute(&fwd_sub);
            let rl_raw = simplify_side_scaled(&sub_l, 0);
            let rr_raw = simplify_side_scaled(&sub_r, 0);
            if let (Some(rl), Some(rr)) = (rl_raw, rr_raw) {
                let rl_mul = simplify_side_scaled(&sub_l, 1);
                let rr_mul = simplify_side_scaled(&sub_r, 1);
                let (final_l, final_r, r_mult_pow) = match (rl_mul, rr_mul) {
                    (Some(ml), Some(mr))
                        if ml.to_string().len() + mr.to_string().len()
                            < rl.to_string().len() + rr.to_string().len() =>
                    {
                        (ml, mr, 1u32)
                    }
                    _ => (rl, rr, 0u32),
                };
                let rat_uses_gr =
                    final_l.free_vars().contains(&gr_var) || final_r.free_vars().contains(&gr_var);
                let mut rat_vars = u_vars.clone();
                if rat_uses_gr {
                    rat_vars.push(gr_var.clone());
                }
                let rat_assumps: Vec<Relation> = rat_vars
                    .iter()
                    .map(|v| Relation {
                        lhs: Expr::Var(v.clone()),
                        op: RelOp::Gt,
                        rhs: Expr::int(0),
                    })
                    .collect();
                Some((
                    Problem {
                        variables: rat_vars,
                        assumptions: rat_assumps,
                        goal: Relation {
                            lhs: final_l,
                            op: problem.goal.op,
                            rhs: final_r,
                        },
                    },
                    r_mult_pow,
                ))
            } else {
                None
            }
        } else {
            None
        };

        let ast_score = child_prob_rat_opt
            .as_ref()
            .map(|(rp, _)| rp.goal.lhs.to_string().len() + rp.goal.rhs.to_string().len())
            .unwrap_or_else(|| reduced_poly.terms().len() * 20);
        orientations.push(GmOrientation {
            rev,
            shift,
            min_r_exp,
            uses_gr,
            child_vars,
            child_prob,
            child_prob_rat_opt,
            ast_score,
        });
    }
    if orientations.is_empty() {
        return None;
    }
    orientations.sort_by_key(|o| o.ast_score);

    // Solve either the rational form (via Titu/Radon/Complement-Titu) or the cleared polynomial form!
    let is_plain_cert = |c: &ProofCert| {
        c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
    };
    type GmSolved = (GmOrientation, ProofCert, Option<(Problem, u32)>);
    let mut solved_opt: Option<GmSolved> = None;
    {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2400));
        // Pass 1: fast rational Titu/Radon/Complement-Titu across orientations (smallest AST first).
        for orient in &orientations {
            if let Some((ref r_prob, r_pow)) = orient.child_prob_rat_opt {
                let rv_n = r_prob.variables.len();
                let c_opt = crate::bound_rel::prove_via_radon_titu_l0(r_prob, limits)
                    .filter(is_plain_cert)
                    .or_else(|| {
                        prove_via_titu_cauchy(
                            r_prob,
                            config.max_multiplier_degree,
                            config.max_sos_degree,
                            config.max_sos_vars.max(rv_n),
                            limits,
                        )
                        .filter(is_plain_cert)
                    })
                    .or_else(|| {
                        prove_via_complement_titu(
                            r_prob,
                            config.max_multiplier_degree,
                            config.max_sos_degree,
                            config.max_sos_vars.max(rv_n),
                            limits,
                        )
                        .filter(is_plain_cert)
                    });
                if let Some(c) = c_opt {
                    solved_opt = Some((
                        GmOrientation {
                            rev: orient.rev,
                            shift: orient.shift.clone(),
                            min_r_exp: orient.min_r_exp,
                            uses_gr: orient.uses_gr,
                            child_vars: orient.child_vars.clone(),
                            child_prob: orient.child_prob.clone(),
                            child_prob_rat_opt: None,
                            ast_score: orient.ast_score,
                        },
                        c,
                        Some((r_prob.clone(), r_pow)),
                    ));
                    break;
                }
            }
        }
        // Pass 2: cleared polynomial SOS / Buffalo Way / strategy on best orientation.
        if solved_opt.is_none() {
            for orient in orientations {
                let c_opt = crate::sos::prove_via_sparse_newton_sos(&orient.child_prob, limits)
                    .filter(is_plain_cert)
                    .or_else(|| {
                        crate::sparse_sos::prove_via_symmetry_sos(&orient.child_prob, limits)
                            .filter(is_plain_cert)
                    })
                    .or_else(|| {
                        crate::sos::prove_inequality_sos_no_homog(
                            &orient.child_prob,
                            config.max_multiplier_degree,
                            config.max_sos_degree.max(if orient.child_vars.len() <= 3 {
                                12
                            } else {
                                8
                            }),
                            config.max_sos_vars.max(orient.child_vars.len()),
                            limits,
                        )
                        .filter(is_plain_cert)
                    })
                    .or_else(|| {
                        prove_via_buffalo_way(&orient.child_prob, false, limits)
                            .filter(is_plain_cert)
                    })
                    .or_else(|| match strategy.solve(&orient.child_prob, config) {
                        crate::SolveOutcome::Proved(c) if is_plain_cert(&c) => Some(c),
                        _ => None,
                    });
                if let Some(c) = c_opt {
                    solved_opt = Some((orient, c, None));
                    break;
                }
            }
        }
    }
    let (orient, child_cert, used_rat_prob) = solved_opt?;
    let rev = orient.rev;
    let shift = orient.shift;
    let min_r_exp = orient.min_r_exp;
    let uses_gr = orient.uses_gr;

    // Pure-L0 replay onto original `problem`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut v_pos: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        v_pos.push(builder.prove_pos(&Expr::Var(v.clone()))?);
    }
    let mut prod_pos = v_pos[0];
    for &vs in &v_pos[1..] {
        prod_pos = builder.push_step(L0Rule::MulPos(prod_pos, vs));
    }
    let prod_pos = builder.push_step(L0Rule::PolyIdentity {
        target: prod_poly.to_expr(),
        base: Some(prod_pos),
        ideal_terms: vec![],
    });
    // Lift `__gr = (prod a_i)^(1/n) > 0`.
    let gr_lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(verify::RadicalLift {
        var: gr_var.clone(),
        radicand: gm_rad.clone(),
        nonneg_step: prod_pos,
        degree: n as u32,
    });
    let gr_pos = builder.push_step(L0Rule::RadicalNonNeg(gr_lidx));
    let gr_eq = builder.push_step(L0Rule::RadicalEq(gr_lidx));
    builder.pos_steps.insert(Poly::var(&gr_var), gr_pos);
    builder.nonneg_steps.insert(Poly::var(&gr_var), gr_pos);
    let gr_poly = Poly::var(&gr_var);
    let gr_eq_poly = gr_poly
        .pow(n as u32, limits)
        .ok()?
        .sub(&prod_poly, limits)
        .ok()?;

    // Lift any extra `sqrt` atoms `__gs_k = sqrt(sr_k) >= 0`.
    let mut gs_nn_steps: Vec<usize> = Vec::new();
    let mut gs_eq_steps: Vec<(String, Poly, usize)> = Vec::new();
    for (sr, sv) in &extra_sqrt_rads {
        let sr_p = Poly::from_expr(sr, limits).ok()?;
        let sr_nn = builder
            .prove_pos(sr)
            .or_else(|| builder.prove_nonneg(sr))
            .or_else(|| {
                let mut bud = 4usize;
                let ob = proof::DomainObligation {
                    problem: Problem {
                        variables: problem.variables.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: Relation {
                            lhs: sr.clone(),
                            op: RelOp::Ge,
                            rhs: Expr::int(0),
                        },
                    },
                    required_sign: proof::Sign::Nonnegative,
                };
                let c = crate::sos::prove_domain_obligation(&ob, &mut bud, limits)?;
                builder.import_domain_cert(&ob, &c)
            })?;
        let s_lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(verify::RadicalLift {
            var: sv.clone(),
            radicand: sr.clone(),
            nonneg_step: sr_nn,
            degree: 2,
        });
        let s_nn = builder.push_step(L0Rule::RadicalNonNeg(s_lidx));
        let s_eq = builder.push_step(L0Rule::RadicalEq(s_lidx));
        builder.nonneg_steps.insert(Poly::var(sv), s_nn);
        if builder.pos_steps.contains_key(&sr_p) {
            builder.pos_steps.insert(Poly::var(sv), s_nn);
        }
        gs_nn_steps.push(s_nn);
        gs_eq_steps.push((sv.clone(), sr_p, s_eq));
    }
    let _ = gs_nn_steps;

    // Guard original lifted denominators!
    let mut lifted_orig_lhs = problem.goal.lhs.clone();
    let mut lifted_orig_rhs = problem.goal.rhs.clone();
    for rl in &builder.radical_lifts {
        lifted_orig_lhs = lifted_orig_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_orig_rhs = lifted_orig_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    if lifted_orig_lhs.has_radicals() || lifted_orig_rhs.has_radicals() {
        return None;
    }
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !builder.guard_all_denominators_with(problem, &lifted_orig_lhs, &mut gh)
        || !builder.guard_all_denominators_with(problem, &lifted_orig_rhs, &mut gh)
    {
        return None;
    }

    // Pure-monomial back-substitution:
    // - `rev = false`: `__gu_k -> __gr^k * prod_{j=k}^{n-2} a_j`
    // - `rev = true`:  `__gu_k -> __gr^{n-1-k} * prod_{j=0}^{k-1} a_j`
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    let mut u_pos_steps: Vec<usize> = Vec::with_capacity(n);
    for (k, u_var) in u_vars.iter().enumerate().take(n) {
        let mut p = Poly::one();
        let mut s_opt: Option<usize> = None;
        let r_cnt = if rev { n - 1 - k } else { k };
        for _ in 0..r_cnt {
            p = p.mul(&gr_poly, limits).ok()?;
            s_opt = Some(match s_opt {
                None => gr_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, gr_pos)),
            });
        }
        let j_range = if rev { 0..k } else { k..(n - 1) };
        for j in j_range {
            p = p.mul(&Poly::var(&problem.variables[j]), limits).ok()?;
            s_opt = Some(match s_opt {
                None => v_pos[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, v_pos[j])),
            });
        }
        let s_raw = s_opt?;
        let s_id = builder.push_step(L0Rule::PolyIdentity {
            target: p.to_expr(),
            base: Some(s_raw),
            ideal_terms: vec![],
        });
        back_sub.insert(u_var.clone(), p.to_expr());
        u_pos_steps.push(s_id);
    }

    let uses_gr_active = match &used_rat_prob {
        Some((rp, _)) => rp.variables.len() > n,
        None => uses_gr,
    };
    let mut step_remap: Vec<usize> = Vec::with_capacity(child_cert.steps.len());
    for rule in &child_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    u_pos_steps[*j]
                } else if uses_gr_active && *j == n {
                    gr_pos
                } else {
                    return None;
                }
            }
            other => {
                let r = map_rule_exprs(other, &back_sub, &step_remap)?;
                builder.push_step(r)
            }
        };
        step_remap.push(mapped);
    }
    let mapped_concl = *step_remap.get(child_cert.conclusion)?;

    // If the rational form `used_rat_prob` succeeded, bridge directly via its cleared denominators!
    if let Some((ref r_prob, r_pow)) = used_rat_prob {
        let (rnl, rdl) = Poly::rational_from_expr(&r_prob.goal.lhs, limits).ok()?;
        let (rnr, rdr) = Poly::rational_from_expr(&r_prob.goal.rhs, limits).ok()?;
        let r_raw = rnl
            .mul(&rdr, limits)
            .ok()?
            .sub(&rnr.mul(&rdl, limits).ok()?, limits)
            .ok()?;
        let r_target = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => r_raw,
            RelOp::Le | RelOp::Lt => r_raw.neg(),
            _ => return None,
        };
        let r_den = rdl.mul(&rdr, limits).ok()?;
        let r_target_sub =
            Poly::from_expr(&r_target.to_expr().substitute(&back_sub), limits).ok()?;
        let r_den_sub = Poly::from_expr(&r_den.to_expr().substitute(&back_sub), limits).ok()?;

        // Original denominators `wdl * wdr` and `r_den_sub`:
        // `r_target_sub / r_den_sub == __gr^{r_pow} * (work_target_p / orig_den)` (mod `__gr^n - prod`).
        // So `r_den_sub * __gr^{r_pow} * work_target_p == orig_den * r_target_sub` (mod `__gr^n - prod`).
        let orig_den = wdl.mul(&wdr, limits).ok()?;
        let orig_den_pos = builder.prove_pos(&orig_den.to_expr())?;
        let r_den_sub_pos = builder.prove_pos(&r_den_sub.to_expr())?;
        let mut cancel_pos = r_den_sub_pos;
        let mut cancel_p = r_den_sub;
        for _ in 0..r_pow {
            cancel_pos = builder.push_step(L0Rule::MulPos(cancel_pos, gr_pos));
            cancel_p = cancel_p.mul(&gr_poly, limits).ok()?;
        }
        let scaled_child = if is_strict {
            builder.push_step(L0Rule::MulPos(orig_den_pos, mapped_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(orig_den_pos, mapped_concl))
        };
        let have_p = orig_den.mul(&r_target_sub, limits).ok()?;
        let wanted_p = cancel_p.mul(&work_target_p, limits).ok()?;
        let gap = wanted_p.sub(&have_p, limits).ok()?;
        let ideal_terms = if gap.is_zero() {
            vec![]
        } else {
            let q = crate::constraint_homog::exact_poly_div(&gap, &gr_eq_poly, limits)?;
            vec![(q.to_expr(), gr_eq)]
        };
        let prod_step = builder.push_step(L0Rule::PolyIdentity {
            target: wanted_p.to_expr(),
            base: Some(scaled_child),
            ideal_terms,
        });
        let cancel_pos_id = builder.push_step(L0Rule::PolyIdentity {
            target: cancel_p.to_expr(),
            base: Some(cancel_pos),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: cancel_pos_id,
            quotient: work_target_p.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Bridge `reduced_poly(back_sub)` to `work_target_p` by cancelling common positive powers of `__gr`
    // between `r^{min_r_exp}` and `monom_u(back_sub)` so polynomial degrees stay within `PolyLimits`!
    let monom_r_exp: u32 = shift
        .iter()
        .enumerate()
        .map(|(k, &sh)| {
            let rk = if rev { n - 1 - k } else { k } as u32;
            rk * (sh.max(0) as u32)
        })
        .sum();
    let cancel_r = min_r_exp.min(monom_r_exp);
    let rem_lhs_r = min_r_exp - cancel_r; // extra `__gr` multiplying `reduced_poly(back_sub)`
    let rem_rhs_r = monom_r_exp - cancel_r; // extra `__gr` multiplying `work_target_p`

    // Build `reduced_monom_sub_p = __gr^{rem_rhs_r} * prod_{j=0}^{n-2} v_j^{v_exp[j]} > 0`.
    let mut red_monom_p = Poly::one();
    let mut red_monom_pos_opt: Option<usize> = None;
    for _ in 0..rem_rhs_r {
        red_monom_p = red_monom_p.mul(&gr_poly, limits).ok()?;
        red_monom_pos_opt = Some(match red_monom_pos_opt {
            None => gr_pos,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, gr_pos)),
        });
    }
    for j in 0..(n - 1) {
        let vj_exp: u32 = if rev {
            shift.iter().skip(j + 1).map(|&sh| sh.max(0) as u32).sum()
        } else {
            shift.iter().take(j + 1).map(|&sh| sh.max(0) as u32).sum()
        };
        for _ in 0..vj_exp {
            red_monom_p = red_monom_p
                .mul(&Poly::var(&problem.variables[j]), limits)
                .ok()?;
            red_monom_pos_opt = Some(match red_monom_pos_opt {
                None => v_pos[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, v_pos[j])),
            });
        }
    }

    let lhs_step = if rem_lhs_r == 0 {
        mapped_concl
    } else {
        let mut r_pow_pos = gr_pos;
        for _ in 1..rem_lhs_r {
            r_pow_pos = builder.push_step(L0Rule::MulPos(r_pow_pos, gr_pos));
        }
        if is_strict {
            builder.push_step(L0Rule::MulPos(r_pow_pos, mapped_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(r_pow_pos, mapped_concl))
        }
    };

    let mut lhs_sub_p =
        Poly::from_expr(&orient.child_prob.goal.lhs.substitute(&back_sub), limits).ok()?;
    if rem_lhs_r > 0 {
        lhs_sub_p = lhs_sub_p
            .mul(&gr_poly.pow(rem_lhs_r, limits).ok()?, limits)
            .ok()?;
    }
    let wanted_work_prod = red_monom_p.mul(&work_target_p, limits).ok()?;
    let gap = wanted_work_prod.sub(&lhs_sub_p, limits).ok()?;
    let ideal_terms = if gap.is_zero() {
        vec![]
    } else {
        let q = crate::constraint_homog::exact_poly_div(&gap, &gr_eq_poly, limits)?;
        vec![(q.to_expr(), gr_eq)]
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_work_prod.to_expr(),
        base: Some(lhs_step),
        ideal_terms,
    });
    let work_step = if let Some(m_pos_raw) = red_monom_pos_opt {
        let m_pos = builder.push_step(L0Rule::PolyIdentity {
            target: red_monom_p.to_expr(),
            base: Some(m_pos_raw),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: m_pos,
            quotient: work_target_p.to_expr(),
        })
    } else {
        prod_step
    };

    // If no extra sqrts were squared, `work_step` IS the conclusion!
    if !extra_sqrt {
        let cert = builder.finish(work_step);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Otherwise close `orig_lhs - orig_rhs >= 0` from `work_target_p = A^2 - B^2 >= 0` via `NonNegSquareDiff`!
    let (ol_n, ol_d) = Poly::rational_from_expr(&lifted_orig_lhs, limits).ok()?;
    let (or_n, or_d) = Poly::rational_from_expr(&lifted_orig_rhs, limits).ok()?;
    let lhs_clr = ol_n.mul(&or_d, limits).ok()?;
    let rhs_clr = or_n.mul(&ol_d, limits).ok()?;
    let (a_p, b_p) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (lhs_clr, rhs_clr),
        RelOp::Le | RelOp::Lt => (rhs_clr, lhs_clr),
        _ => return None,
    };
    let a_nn = builder
        .prove_pos(&a_p.to_expr())
        .or_else(|| builder.prove_nonneg(&a_p.to_expr()))?;
    let b_nn = builder
        .prove_pos(&b_p.to_expr())
        .or_else(|| builder.prove_nonneg(&b_p.to_expr()))?;
    let a2_minus_b2 = a_p
        .pow(2, limits)
        .ok()?
        .sub(&b_p.pow(2, limits).ok()?, limits)
        .ok()?;
    // Reduce `(a^2 - b^2) - work_target_p` modulo `__gs_k^2 - sr_k = 0`!
    let mut rem = a2_minus_b2.sub(&work_target_p, limits).ok()?;
    let mut s_ideal: Vec<(Expr, usize)> = Vec::new();
    for (sv, sr_p, s_eq) in &gs_eq_steps {
        let eq_p = Poly::var(sv).pow(2, limits).ok()?.sub(sr_p, limits).ok()?;
        let mut cur = rem.clone();
        let mut q_acc = Poly::zero();
        for _ in 0..4 {
            let mut changed = false;
            let mut next_cur = Poly::zero();
            for (m, c) in cur.terms() {
                let e = m.powers().get(sv).copied().unwrap_or(0);
                if e >= 2 {
                    changed = true;
                    let mut rem_p = Poly::constant(c.clone());
                    for (v, &ev) in m.powers() {
                        let ne = if v == sv { ev - 2 } else { ev };
                        if ne > 0 {
                            rem_p = rem_p
                                .mul(&Poly::var(v).pow(ne, limits).ok()?, limits)
                                .ok()?;
                        }
                    }
                    q_acc = q_acc.add(&rem_p, limits).ok()?;
                    next_cur = next_cur.add(&rem_p.mul(sr_p, limits).ok()?, limits).ok()?;
                } else {
                    let mut tp = Poly::constant(c.clone());
                    for (v, &ev) in m.powers() {
                        tp = tp.mul(&Poly::var(v).pow(ev, limits).ok()?, limits).ok()?;
                    }
                    next_cur = next_cur.add(&tp, limits).ok()?;
                }
            }
            cur = next_cur;
            if !changed {
                break;
            }
        }
        if !q_acc.is_zero() {
            let _ = eq_p;
            s_ideal.push((q_acc.to_expr(), *s_eq));
        }
        rem = cur;
    }
    if !rem.is_zero() {
        return None;
    }
    let sq_diff_step = builder.push_step(L0Rule::PolyIdentity {
        target: a2_minus_b2.to_expr(),
        base: Some(work_step),
        ideal_terms: s_ideal,
    });
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: a_nn,
        rhs_nonneg: b_nn,
        sq_diff: sq_diff_step,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ===========================================================================
// Wave 3b: General Single-Variable / Even-Power Equality Elimination
// ===========================================================================

/// Pure-L0 Single-Variable & Even-Power Equality Elimination:
/// 1. Real even-power product `prod v_i = K` (`K != 0`, no positivity needed!) when the goal only
///    uses even powers `v_i^2` (e.g. `a*b*c = 1 |- sum 1/(2a^2+b^2+3) <= 1/2`): substitutes
///    `x_i = v_i^2 > 0` with `prod x_i = K^2`, solves via `prove_via_prod_one_param`, and replays!
/// 2. Any equality `A(other)*v + B(other) = 0` linear in one variable `v` (`A` constant or provably
///    positive, e.g. `a^2 + b + c^2 = 1 => b = 1 - a^2 - c^2`, `a+b+c = 2` with a 2nd equality
///    `a^2+b^2+c^2 = 2`, or `ab+bc+ca = K => c = (K-ab)/(a+b)`): eliminates `v`, solves the
///    `(n-1)`-variable child problem, and links back via `PolyIdentity` + `DivPosFactor`!
/// 3. Any equality `A(other)*v^2 + B(other) = 0` when `v` only appears as even powers in the goal
///    and other assumptions (e.g. `a^2 + b*c = 1 |- sum 1/(a^2+1) <= 5/2`).
pub fn prove_via_single_var_elim(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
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
    {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);

    // Path 1: Real even-power product `prod v_i = K` (`K != 0`) -> `x_i = v_i^2 > 0, prod x_i = K^2`!
    if let Some(c) = prove_via_real_even_prod_subst(problem, config, limits) {
        return Some(c);
    }

    // Path 2 & 3: Linear-in-`v` (or linear-in-`v^2`) elimination from an equality assumption!
    let (onl, odl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (onr, odr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let o_raw = onl
        .mul(&odr, limits)
        .ok()?
        .sub(&onr.mul(&odl, limits).ok()?, limits)
        .ok()?;
    let orig_den = odl.mul(&odr, limits).ok()?;
    let orig_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => o_raw,
        RelOp::Le | RelOp::Lt => o_raw.neg(),
        _ => return None,
    };

    let mut eq_infos: Vec<(usize, Poly)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        if let (Ok((nl, dl)), Ok((nr, dr))) = (
            Poly::rational_from_expr(&a.lhs, limits),
            Poly::rational_from_expr(&a.rhs, limits),
        ) && let Ok(ep) = nl
            .mul(&dr, limits)
            .and_then(|x| nr.mul(&dl, limits).and_then(|y| x.sub(&y, limits)))
            && !ep.is_zero()
            && ep.degree() <= 4
        {
            eq_infos.push((idx, ep));
        }
    }
    if eq_infos.is_empty() {
        return None;
    }

    let mut base_probe = CertBuilder::new(limits);
    base_probe.seed_assumptions(problem);

    // Helper: split `ep` into `A * v^pow + B` (`A, B` free of `v`, `pow in {1, 2}`).
    let split_var_pow = |ep: &Poly, v: &str, pow: u32| -> Option<(Poly, Poly)> {
        let mut a_p = Poly::zero();
        let mut b_p = Poly::zero();
        for (m, c) in ep.terms() {
            let e = m.powers().get(v).copied().unwrap_or(0);
            if e == 0 {
                let mut t = Poly::constant(c.clone());
                for (mv, &me) in m.powers() {
                    t = t.mul(&Poly::var(mv).pow(me, limits).ok()?, limits).ok()?;
                }
                b_p = b_p.add(&t, limits).ok()?;
            } else if e == pow {
                let mut t = Poly::constant(c.clone());
                for (mv, &me) in m.powers() {
                    if mv != v {
                        t = t.mul(&Poly::var(mv).pow(me, limits).ok()?, limits).ok()?;
                    }
                }
                a_p = a_p.add(&t, limits).ok()?;
            } else {
                return None;
            }
        }
        if a_p.is_zero() {
            return None;
        }
        Some((a_p, b_p))
    };

    // Prioritize constant-coefficient eliminations (`A = const`, e.g. `b = 1 - a^2 - c^2`, `c = 2 - a - b`,
    // `a^2 = 1 - b*c`) before rational eliminations (`c = (1 - ab)/(a + b)`).
    let mut cands: Vec<(usize, usize, String, u32, Poly, Poly, Poly)> = Vec::new();
    for (eq_idx, ep) in &eq_infos {
        for v in &problem.variables {
            // Try `pow = 1` (linear in `v`)
            if let Some((a_p, b_p)) = split_var_pow(ep, v, 1) {
                let is_const = a_p.as_constant().is_some();
                let is_pos = is_const || base_probe.prove_pos(&a_p.to_expr()).is_some();
                let is_neg_pos = !is_pos && base_probe.prove_pos(&a_p.neg().to_expr()).is_some();
                if is_const || is_pos || is_neg_pos {
                    let (a_norm, b_norm) =
                        if is_neg_pos || a_p.as_constant().is_some_and(|c| c.is_negative()) {
                            (a_p.neg(), b_p.neg())
                        } else {
                            (a_p, b_p)
                        };
                    // Skip trivial `sum v_i = K` when there is ONLY 1 equality and `a_norm` is const
                    // UNLESS either `b_norm` is nonlinear (e.g. `a^2 + b + c^2 = 1`) OR there are >= 2 equalities!
                    let keep = eq_infos.len() >= 2 || !is_const || b_norm.degree() >= 2 || n == 2;
                    if keep {
                        let prio = if is_const { 0 } else { 1 };
                        cands.push((prio, *eq_idx, v.clone(), 1, a_norm, b_norm, ep.clone()));
                    }
                }
            }
            // Try `pow = 2` (linear in `v^2`, when `v` only appears in even powers in goal & other assumptions!)
            if let Some((a_p, b_p)) = split_var_pow(ep, v, 2)
                && let Some(ac) = a_p.as_constant()
                && !ac.is_zero()
            {
                let (a_norm, b_norm) = if ac.is_negative() {
                    (a_p.neg(), b_p.neg())
                } else {
                    (a_p, b_p)
                };
                // Check `v` appears ONLY with even exponents in `onl, odl, onr, odr` and in any other kept assumption.
                let only_even = |p: &Poly| {
                    p.terms()
                        .keys()
                        .all(|m| m.powers().get(v).copied().unwrap_or(0).is_multiple_of(2))
                };
                if only_even(&onl) && only_even(&odl) && only_even(&onr) && only_even(&odr) {
                    cands.push((0, *eq_idx, v.clone(), 2, a_norm, b_norm, ep.clone()));
                }
            }
        }
    }
    cands.sort_by_key(|c| c.0);
    cands.truncate(4);

    for (_prio, eq_idx, v, pow, a_p, b_p, eq_poly) in cands {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // `a_p * v^pow + b_p = 0 => v^pow = (-b_p) / a_p`.
        let repl_expr = if let Some(ac) = a_p.as_constant() {
            b_p.neg().scale(&ac.recip()).to_expr()
        } else {
            Expr::mk_div(b_p.neg().to_expr(), a_p.to_expr())
        };
        let child_vars: Vec<String> = problem
            .variables
            .iter()
            .filter(|pv| *pv != &v)
            .cloned()
            .collect();

        // Substitute `v -> repl_expr` (for `pow == 1`) or `v^2 -> repl_expr` (for `pow == 2`) in goal & assumptions!
        let sub_poly_pow = |p: &Poly| -> Option<(Poly, Poly)> {
            if pow == 1 {
                let mut sub = BTreeMap::new();
                sub.insert(v.clone(), repl_expr.clone());
                poly_rational_cancel(&p.to_expr().substitute(&sub), limits).or_else(|| {
                    Poly::rational_from_expr(&p.to_expr().substitute(&sub), limits).ok()
                })
            } else {
                // `a_p` is constant here -> `repl_p` is a polynomial!
                let repl_p = Poly::from_expr(&repl_expr, limits).ok()?;
                let mut acc = Poly::zero();
                for (m, c) in p.terms() {
                    let ev = m.powers().get(&v).copied().unwrap_or(0);
                    if !ev.is_multiple_of(2) {
                        return None;
                    }
                    let mut t = Poly::constant(c.clone());
                    for (mv, &me) in m.powers() {
                        if mv != &v {
                            t = t.mul(&Poly::var(mv).pow(me, limits).ok()?, limits).ok()?;
                        }
                    }
                    if ev > 0 {
                        t = t.mul(&repl_p.pow(ev / 2, limits).ok()?, limits).ok()?;
                    }
                    acc = acc.add(&t, limits).ok()?;
                }
                Some((acc, Poly::one()))
            }
        };

        let (Some((cnl, cdl)), Some((cnr, cdr))) = (sub_poly_pow(&onl), sub_poly_pow(&onr)) else {
            continue;
        };
        let (Some((cdl_n, cdl_d)), Some((cdr_n, cdr_d))) = (sub_poly_pow(&odl), sub_poly_pow(&odr))
        else {
            continue;
        };
        // `lhs_sub = (cnl/cdl) / (cdl_n/cdl_d) = (cnl * cdl_d) / (cdl * cdl_n)`.
        let (Ok(lh_n), Ok(lh_d)) = (cnl.mul(&cdl_d, limits), cdl.mul(&cdl_n, limits)) else {
            continue;
        };
        let (Ok(rh_n), Ok(rh_d)) = (cnr.mul(&cdr_d, limits), cdr.mul(&cdr_n, limits)) else {
            continue;
        };
        let (Some((lh_n, lh_d)), Some((rh_n, rh_d))) = (
            cancel_common_monomial(lh_n, lh_d, limits),
            cancel_common_monomial(rh_n, rh_d, limits),
        ) else {
            continue;
        };
        let Ok(c_raw) = lh_n
            .mul(&rh_d, limits)
            .and_then(|x| rh_n.mul(&lh_d, limits).and_then(|y| x.sub(&y, limits)))
        else {
            continue;
        };
        let child_target = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => c_raw,
            RelOp::Le | RelOp::Lt => c_raw.neg(),
            _ => continue,
        };
        if child_target.degree() > 10 {
            continue;
        }

        // Transform all other assumptions into `child_vars` (and for `pow == 2`, append `repl_expr >= 0` from `v^2 >= 0`!).
        let mut child_assumps: Vec<Relation> = Vec::new();
        // Mapping from `child_assumps[j]` back to `(orig_idx, is_sq_bound, orig_den_poly)`.
        enum ChildAssumpSrc {
            Orig(usize, Poly), // original assumption index + denominator cleared by `a_p^k`
            VarSquareNonNeg,   // `repl_expr >= 0` from `v^2 >= 0`
        }
        let mut assump_srcs: Vec<ChildAssumpSrc> = Vec::new();
        for (orig_j, a) in problem.assumptions.iter().enumerate() {
            if orig_j == eq_idx || a.lhs.has_radicals() || a.rhs.has_radicals() {
                continue;
            }
            let (Ok((anl, adl)), Ok((anr, adr))) = (
                Poly::rational_from_expr(&a.lhs, limits),
                Poly::rational_from_expr(&a.rhs, limits),
            ) else {
                continue;
            };
            if adl != Poly::one() || adr != Poly::one() {
                continue;
            }
            let Ok(ap) = anl.sub(&anr, limits) else {
                continue;
            };
            if let Some((sn, sd)) = sub_poly_pow(&ap) {
                if sn.is_zero() || sd.is_zero() {
                    continue;
                }
                // Keep assumption only if denominator `sd` is constant or provably positive.
                let sd_pos = sd.as_constant().is_some_and(|c| c.is_positive())
                    || base_probe.prove_pos(&sd.to_expr()).is_some();
                if sd_pos {
                    child_assumps.push(Relation {
                        lhs: sn.to_expr(),
                        op: a.op,
                        rhs: Expr::int(0),
                    });
                    assump_srcs.push(ChildAssumpSrc::Orig(orig_j, sd));
                }
            }
        }
        if pow == 2 {
            child_assumps.push(Relation {
                lhs: repl_expr.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            assump_srcs.push(ChildAssumpSrc::VarSquareNonNeg);
        }

        let child_prob = Problem {
            variables: child_vars.clone(),
            assumptions: child_assumps,
            goal: Relation {
                lhs: child_target.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::int(0),
            },
        };
        if crate::counterexample::find_counterexample(&child_prob, 128).is_some() {
            continue;
        }
        let is_plain = |c: &ProofCert| {
            c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
        };
        let child_cert_opt = {
            let _g = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1200),
            );
            prove_via_even_power_subst(
                &child_prob,
                config.max_multiplier_degree.max(2),
                config.max_sos_degree.max(6),
                config.max_sos_vars.max(child_vars.len()),
                limits,
            )
            .filter(is_plain)
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree.max(2),
                    config
                        .max_sos_degree
                        .max(if child_vars.len() <= 2 { 10 } else { 6 }),
                    config.max_sos_vars.max(child_vars.len()),
                    limits,
                )
                .filter(is_plain)
            })
            .or_else(|| {
                crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits).filter(is_plain)
            })
            .or_else(|| match strategy.solve(&child_prob, config) {
                crate::SolveOutcome::Proved(c) if is_plain(&c) => Some(c),
                _ => None,
            })
        };
        let Some(child_cert) = child_cert_opt else {
            continue;
        };

        // Pure-L0 replay onto `problem`!
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut gh)
            || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut gh)
        {
            continue;
        }
        let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

        // Prove every `child_assumps[j]` inside `builder` modulo `eq_step`!
        let mut mapped_assump_steps: Vec<usize> = Vec::with_capacity(assump_srcs.len());
        let mut assumps_ok = true;
        for (j, src) in assump_srcs.iter().enumerate() {
            let ca = &child_prob.assumptions[j];
            let Ok(ca_p) = Poly::from_expr(&ca.lhs, limits) else {
                assumps_ok = false;
                break;
            };
            match src {
                ChildAssumpSrc::VarSquareNonNeg => {
                    // `repl_expr = -b_p / a_c == v^2 + (-1/a_c) * (a_c*v^2 + b_p)` >= 0!
                    let v2_nn = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                    let Ok(gap) = ca_p.sub(&Poly::var(&v).pow(2, limits).ok()?, limits) else {
                        assumps_ok = false;
                        break;
                    };
                    let Some(q) = crate::constraint_homog::exact_poly_div(&gap, &eq_poly, limits)
                    else {
                        assumps_ok = false;
                        break;
                    };
                    let s = builder.push_step(L0Rule::PolyIdentity {
                        target: ca_p.to_expr(),
                        base: Some(v2_nn),
                        ideal_terms: vec![(q.to_expr(), eq_step)],
                    });
                    mapped_assump_steps.push(s);
                }
                ChildAssumpSrc::Orig(orig_j, sd) => {
                    let orig_a = &problem.assumptions[*orig_j];
                    let (Ok(ol), Ok(or)) = (
                        Poly::from_expr(&orig_a.lhs, limits),
                        Poly::from_expr(&orig_a.rhs, limits),
                    ) else {
                        assumps_ok = false;
                        break;
                    };
                    let Ok(orig_diff) = ol.sub(&or, limits) else {
                        assumps_ok = false;
                        break;
                    };
                    let orig_s = builder.push_step(L0Rule::Assume(*orig_j));
                    let (base_s, have_p) = if *sd == Poly::one() {
                        (orig_s, orig_diff)
                    } else if let Some(sd_pos) = builder.prove_pos(&sd.to_expr()) {
                        let scaled = match orig_a.op {
                            RelOp::Gt | RelOp::Lt => {
                                builder.push_step(L0Rule::MulPos(sd_pos, orig_s))
                            }
                            RelOp::Ge | RelOp::Le => {
                                builder.push_step(L0Rule::MulNonNeg(sd_pos, orig_s))
                            }
                            RelOp::Eq => {
                                // `sd * orig_diff = 0` via `PolyIdentity` directly!
                                let Ok(prod) = sd.mul(&orig_diff, limits) else {
                                    assumps_ok = false;
                                    break;
                                };
                                let Some(q) = crate::constraint_homog::exact_poly_div(
                                    &ca_p.sub(&prod, limits).ok()?,
                                    &eq_poly,
                                    limits,
                                ) else {
                                    assumps_ok = false;
                                    break;
                                };
                                let s = builder.push_step(L0Rule::PolyIdentity {
                                    target: ca_p.to_expr(),
                                    base: None,
                                    ideal_terms: vec![
                                        (sd.to_expr(), orig_s),
                                        (q.to_expr(), eq_step),
                                    ],
                                });
                                mapped_assump_steps.push(s);
                                continue;
                            }
                            _ => {
                                assumps_ok = false;
                                break;
                            }
                        };
                        let Ok(prod) = sd.mul(&orig_diff, limits) else {
                            assumps_ok = false;
                            break;
                        };
                        (scaled, prod)
                    } else {
                        assumps_ok = false;
                        break;
                    };
                    let signed_have = match orig_a.op {
                        RelOp::Le | RelOp::Lt => have_p.neg(),
                        _ => have_p,
                    };
                    let signed_want = match ca.op {
                        RelOp::Le | RelOp::Lt => ca_p.neg(),
                        _ => ca_p.clone(),
                    };
                    let Ok(gap) = signed_want.sub(&signed_have, limits) else {
                        assumps_ok = false;
                        break;
                    };
                    let ideal = if gap.is_zero() {
                        vec![]
                    } else if let Some(q) =
                        crate::constraint_homog::exact_poly_div(&gap, &eq_poly, limits)
                    {
                        vec![(q.to_expr(), eq_step)]
                    } else {
                        assumps_ok = false;
                        break;
                    };
                    let s = builder.push_step(L0Rule::PolyIdentity {
                        target: signed_want.to_expr(),
                        base: Some(base_s),
                        ideal_terms: ideal,
                    });
                    mapped_assump_steps.push(s);
                }
            }
        }
        if !assumps_ok {
            continue;
        }

        // Splice `child_cert` steps (no variable remapping needed since `child_vars ⊂ problem.variables`!).
        let mut remap: Vec<usize> = Vec::with_capacity(child_cert.steps.len());
        let mut splice_ok = true;
        for rule in &child_cert.steps {
            let m = match rule {
                L0Rule::Assume(j) => {
                    if let Some(&s) = mapped_assump_steps.get(*j) {
                        s
                    } else {
                        splice_ok = false;
                        break;
                    }
                }
                other => {
                    if let Some(r) = map_rule_exprs(other, &BTreeMap::new(), &remap) {
                        builder.push_step(r)
                    } else {
                        splice_ok = false;
                        break;
                    }
                }
            };
            remap.push(m);
        }
        if !splice_ok {
            continue;
        }
        let Some(&child_concl) = remap.get(child_cert.conclusion) else {
            continue;
        };

        // Link `child_target` back to `orig_target`:
        // `orig_den * child_target == (lh_d * rh_d) * orig_target (mod eq_poly)`!
        let Ok(c_den) = lh_d.mul(&rh_d, limits) else {
            continue;
        };
        let Some(orig_den_pos) = builder.prove_pos(&orig_den.to_expr()).or_else(|| {
            let ob = proof::DomainObligation {
                problem: Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: Relation {
                        lhs: orig_den.to_expr(),
                        op: RelOp::Gt,
                        rhs: Expr::int(0),
                    },
                },
                required_sign: proof::Sign::Positive,
            };
            let c = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)?;
            builder.import_domain_cert(&ob, &c)
        }) else {
            continue;
        };
        let Some(c_den_pos) = builder.prove_pos(&c_den.to_expr()).or_else(|| {
            let ob = proof::DomainObligation {
                problem: Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: Relation {
                        lhs: c_den.to_expr(),
                        op: RelOp::Gt,
                        rhs: Expr::int(0),
                    },
                },
                required_sign: proof::Sign::Positive,
            };
            let c = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)?;
            builder.import_domain_cert(&ob, &c)
        }) else {
            continue;
        };
        let Ok(have_p) = orig_den.mul(&child_target, limits) else {
            continue;
        };
        let Ok(want_p) = c_den.mul(&orig_target, limits) else {
            continue;
        };
        let Ok(gap) = want_p.sub(&have_p, limits) else {
            continue;
        };
        let ideal = if gap.is_zero() {
            vec![]
        } else if let Some(q) = crate::constraint_homog::exact_poly_div(&gap, &eq_poly, limits) {
            vec![(q.to_expr(), eq_step)]
        } else {
            continue;
        };
        let scaled = if is_strict {
            builder.push_step(L0Rule::MulPos(orig_den_pos, child_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(orig_den_pos, child_concl))
        };
        let prod_s = builder.push_step(L0Rule::PolyIdentity {
            target: want_p.to_expr(),
            base: Some(scaled),
            ideal_terms: ideal,
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_s,
            pos_factor_step: c_den_pos,
            quotient: orig_target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Real even-power product substitution: for ANY real `v_0, ..., v_{n-1}` with `prod v_i = K`
/// (`K != 0`, no sign assumptions needed!) where every variable appears ONLY with even exponents
/// in the goal (e.g. `a*b*c = 1 |- sum 1/(2a^2+b^2+3) <= 1/2` or `a*b*c = 1/8 |- sum a^2 + sum a^2*b^2 >= 15/16`):
/// sets `x_i = v_i^2 > 0` with `prod x_i = K^2`, solves via `prove_via_prod_one_param`, and replays in pure L0!
fn prove_via_real_even_prod_subst(
    problem: &Problem,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    // Find `prod v_i = K` (`K != 0`) where `K^2 = k^n` has an exact rational nth root!
    let mut found_eq: Option<(usize, Poly, BigRational)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        if pl == prod_poly
            && let Some(k) = pr.as_constant()
            && !k.is_zero()
        {
            found_eq = Some((idx, pl.sub(&pr, limits).ok()?, k));
            break;
        }
        if pr == prod_poly
            && let Some(k) = pl.as_constant()
            && !k.is_zero()
        {
            found_eq = Some((idx, pl.sub(&pr, limits).ok()?, k));
            break;
        }
    }
    let (eq_idx, eq_poly, k_val) = found_eq?;
    let k_sq = &k_val * &k_val;
    exact_rat_nth_root(&k_sq, n as u32)?;

    // Check every variable appears ONLY with even exponents in the goal AST (via `replace_even_powers`).
    let x_vars: Vec<String> = (0..n).map(|i| format!("__ep{i}")).collect();
    let var_map: BTreeMap<String, String> = problem
        .variables
        .iter()
        .cloned()
        .zip(x_vars.iter().cloned())
        .collect();
    let divs: BTreeMap<String, u32> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), 2u32))
        .collect();
    let child_lhs = replace_even_powers(&problem.goal.lhs, &var_map, &divs)?;
    let child_rhs = replace_even_powers(&problem.goal.rhs, &var_map, &divs)?;

    let mut child_assumps: Vec<Relation> = x_vars
        .iter()
        .map(|x| Relation {
            lhs: Expr::Var(x.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        })
        .collect();
    let mut prod_x_expr = Expr::Var(x_vars[0].clone());
    for xv in &x_vars[1..] {
        prod_x_expr = Expr::mk_mul(prod_x_expr, Expr::Var(xv.clone()));
    }
    child_assumps.push(Relation {
        lhs: prod_x_expr,
        op: RelOp::Eq,
        rhs: Expr::Num(k_sq.clone()),
    });
    let child_prob = Problem {
        variables: x_vars.clone(),
        assumptions: child_assumps,
        goal: Relation {
            lhs: child_lhs,
            op: problem.goal.op,
            rhs: child_rhs,
        },
    };
    let is_plain_ep = |c: &ProofCert| {
        c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
    };
    let child_cert = crate::sos::prove_inequality_sos_no_homog(
        &child_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars.max(n),
        limits,
    )
    .filter(is_plain_ep)
    .or_else(|| {
        prove_via_prod_one_param(
            &child_prob,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars.max(n),
            limits,
        )
        .filter(is_plain_ep)
    })?;

    // Pure-L0 replay: map `x_i -> v_i^2`, derive `v_i^2 > 0` from `(prod v_i)^2 = K^2 > 0` via `DivPosFactor`?
    // Wait: `v_i^2 > 0` follows because `v_i^2 * (prod_{j!=i} v_j)^2 == K^2 > 0` AND `(prod_{j!=i} v_j)^2 >= 0` ->
    // wait: `DivPosFactor` needs divisor `> 0`, OR we use `CaseSplit` on `v_i^2`? NO! Look how easy `v_i^2 > 0` is in pure L0:
    // `(v_i^2) * P_i^2 = K^2 > 0`: `CaseSplit` on `v_i^2`? Even simpler: `CaseSplit` on `v_i` -> `v_i >= 0` and `-v_i >= 0`? No,
    // wait: `verify` has `DivPosFactor` requiring `pos_factor_step` strictly `> 0`!
    // What if we prove `x_i >= 0` (via `SquareNonNeg(v_i)`!) — does `v_i^2 > 0` hold? YES, because `prod v_i = K != 0`!
    // How do you prove `v_i^2 > 0` from `prod v_i = K != 0` in pure L0?
    // `k2_pos = ConstPos(K^2)` -> `prod (v_j^2) = K^2 > 0` via `PolyIdentity`!
    // Wait: if `child_cert` uses `Assume(i)` ONLY as `>= 0` (`MulNonNeg`/`AddNonNeg`), we can use `SquareNonNeg(v_i)` directly!
    // AND if `v_i > 0` is already in `problem.assumptions`, `v_i^2 > 0` is just `MulPos(v_i, v_i)`!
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
    let mut back_sub = BTreeMap::new();
    let mut x_steps = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        back_sub.insert(
            x_vars[i].clone(),
            Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)),
        );
        let s = if let Some(vp) = builder.prove_pos(&Expr::Var(v.clone())) {
            builder.push_step(L0Rule::MulPos(vp, vp))
        } else {
            builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())))
        };
        x_steps.push(s);
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));
    // Derive `prod (v_i^2) - K^2 = (prod v_i + K) * (prod v_i - K) = 0`!
    let prod2_minus_k2 = prod_poly
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(k_sq.clone()), limits)
        .ok()?;
    let q_eq = crate::constraint_homog::exact_poly_div(&prod2_minus_k2, &eq_poly, limits)?;
    let prod2_eq = builder.push_step(L0Rule::PolyIdentity {
        target: prod2_minus_k2.to_expr(),
        base: None,
        ideal_terms: vec![(q_eq.to_expr(), eq_step)],
    });

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let mut remap = Vec::with_capacity(child_cert.steps.len());
    let mut step_polys: Vec<Option<Poly>> = Vec::with_capacity(child_cert.steps.len());
    for (si, rule) in child_cert.steps.iter().enumerate() {
        let poly_s = match rule {
            L0Rule::PolyIdentity { target, .. } => Poly::from_expr(target, limits).ok(),
            L0Rule::DivPosFactor { quotient, .. } => Poly::from_expr(quotient, limits).ok(),
            L0Rule::Assume(j) if *j < n => Some(Poly::var(&x_vars[*j])),
            _ => None,
        };
        step_polys.push(poly_s);
        let mapped = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    x_steps[*j]
                } else if *j == n {
                    prod2_eq
                } else {
                    return None;
                }
            }
            L0Rule::MulPos(a, b) if !is_strict => {
                let ma = *remap.get(*a)?;
                let mb = *remap.get(*b)?;
                builder.push_step(L0Rule::MulNonNeg(ma, mb))
            }
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } if !is_strict => {
                // If `pos_factor_step` proves a positive monomial `c * prod x_i^{e_i}`, multiply
                // `product_step` by the complementary square `prod v_i^{2*(M - e_i)} >= 0` so the
                // divisor becomes `c * (prod v_i^2)^M == c * K^{2M} > 0` (works over ALL reals!).
                let mp = *remap.get(*product_step)?;
                let mq = quotient.substitute(&back_sub);
                if let Some(Some(fp)) = step_polys.get(*pos_factor_step)
                    && fp.num_terms() == 1
                    && let Some((fm, fc)) = fp.terms().iter().next()
                    && fc.is_positive()
                {
                    let mut max_e = 0u32;
                    let mut exps = vec![0u32; n];
                    let mut all_x = true;
                    for (fv, &fe) in fm.powers() {
                        if let Some(xi) = x_vars.iter().position(|xv| xv == fv) {
                            exps[xi] = fe;
                            max_e = max_e.max(fe);
                        } else {
                            all_x = false;
                            break;
                        }
                    }
                    if all_x && max_e > 0 {
                        // Build `comp_p = prod v_i^{2*(max_e - exps[i])} >= 0` via `SquareNonNeg`.
                        let mut comp_p = Poly::one();
                        let mut comp_step_opt: Option<usize> = None;
                        for (i, v) in problem.variables.iter().enumerate() {
                            let need = max_e - exps[i];
                            for _ in 0..need {
                                comp_p = comp_p
                                    .mul(&Poly::var(v).pow(2, limits).ok()?, limits)
                                    .ok()?;
                                let sq =
                                    builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                                comp_step_opt = Some(match comp_step_opt {
                                    None => sq,
                                    Some(prev) => builder.push_step(L0Rule::MulNonNeg(prev, sq)),
                                });
                            }
                        }
                        let mult_s = match comp_step_opt {
                            Some(cs) => builder.push_step(L0Rule::MulNonNeg(mp, cs)),
                            None => mp,
                        };
                        let fp_sub =
                            Poly::from_expr(&fp.to_expr().substitute(&back_sub), limits).ok()?;
                        let q_sub = Poly::from_expr(&mq, limits).ok()?;
                        let have_p = fp_sub.mul(&comp_p, limits).ok()?.mul(&q_sub, limits).ok()?;
                        let c_k2m = fc * k_sq.pow(max_e as i32);
                        let want_p = q_sub.scale(&c_k2m);
                        let gap = want_p.sub(&have_p, limits).ok()?;
                        let ideal = if gap.is_zero() {
                            vec![]
                        } else {
                            let q_id = crate::constraint_homog::exact_poly_div(
                                &gap,
                                &prod2_minus_k2,
                                limits,
                            )?;
                            vec![(q_id.to_expr(), prod2_eq)]
                        };
                        let scaled_q = builder.push_step(L0Rule::PolyIdentity {
                            target: want_p.to_expr(),
                            base: Some(mult_s),
                            ideal_terms: ideal,
                        });
                        let inv_c = builder.push_step(L0Rule::ConstPos(c_k2m.recip()));
                        let unscaled = builder.push_step(L0Rule::MulNonNeg(inv_c, scaled_q));
                        builder.push_step(L0Rule::PolyIdentity {
                            target: mq,
                            base: Some(unscaled),
                            ideal_terms: vec![],
                        })
                    } else {
                        let r = map_rule_exprs(rule, &back_sub, &remap)?;
                        builder.push_step(r)
                    }
                } else {
                    let r = map_rule_exprs(rule, &back_sub, &remap)?;
                    builder.push_step(r)
                }
            }
            other => {
                let r = map_rule_exprs(other, &back_sub, &remap)?;
                builder.push_step(r)
            }
        };
        let _ = si;
        remap.push(mapped);
    }
    let concl = *remap.get(child_cert.conclusion)?;
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ===========================================================================
// Wave 3d: Möbius Sum-to-One Rational Parametrization (`subst.rs`)
//   - `ab + bc + ca + abc = 4` (or `1/(a+2)+1/(b+2)+1/(c+2)=1`) -> `a = 2u/(v+w)`
//   - `abc = a + b + c + 2`    (or `1/(a+1)+1/(b+1)+1/(c+1)=1`) -> `a = (v+w)/u`
//   - `a + b + c + 2*abc = 1`  (or `1/(a+1)+1/(b+1)+1/(c+1)=2`) -> `a = u/(v+w)`
//   - `a + b + c + 1 = 4*abc`  (or `1/(2a+1)+1/(2b+1)+1/(2c+1)=1`) -> `a = (v+w)/(2u)`
// ===========================================================================

enum MobiusKind {
    /// `ab + bc + ca + abc - 4 = 0`: `a = 2u/(v+w)`, `u = a*(b+2)*(c+2)`
    E2PlusAbc4,
    /// `abc - a - b - c - 2 = 0`: `a = (v+w)/u`, `u = (b+1)*(c+1)`
    AbcMinusSum2,
    /// `a + b + c + 2*abc - 1 = 0`: `a = u/(v+w)`, `u = a*(b+1)*(c+1)`
    SumPlus2Abc1,
    /// `a + b + c + 1 - 4*abc = 0`: `a = (v+w)/(2u)`, `u = (2b+1)*(2c+1)`
    SumPlus1Eq4Abc,
}

fn poly_is_nonzero_scalar_multiple(p: &Poly, q: &Poly) -> Option<BigRational> {
    if p.num_terms() != q.num_terms() || p.is_zero() {
        return None;
    }
    let (m0, c0) = p.terms().iter().next()?;
    let q0 = q.terms().get(m0)?;
    if q0.is_zero() {
        return None;
    }
    let ratio = c0 / q0;
    if q.scale(&ratio) == *p {
        Some(ratio)
    } else {
        None
    }
}

/// Pure-L0 Möbius sum-to-one rational parametrization for classic 3-variable symmetric
/// equality constraints (`ab+bc+ca+abc=4`, `abc=a+b+c+2`, `1/(a+1)+1/(b+1)+1/(c+1)=2`,
/// `a+b+c+1=4abc`), mapping them to unconstrained homogeneous 3-variable inequalities in
/// positive `(u, v, w)` with pure-polynomial back-substitution and exact `PolyIdentity` replay.
pub fn prove_via_mobius_sum_one_param(
    problem: &Problem,
    strategy: &dyn crate::Strategy,
    config: &crate::ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3
        || !matches!(
            problem.goal.op,
            RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
        )
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }

    let a_v = &problem.variables[0];
    let b_v = &problem.variables[1];
    let c_v = &problem.variables[2];
    let pa = Poly::var(a_v);
    let pb = Poly::var(b_v);
    let pc = Poly::var(c_v);
    let s1 = pa.add(&pb, limits).ok()?.add(&pc, limits).ok()?;
    let e2 = pa
        .mul(&pb, limits)
        .ok()?
        .add(&pb.mul(&pc, limits).ok()?, limits)
        .ok()?
        .add(&pc.mul(&pa, limits).ok()?, limits)
        .ok()?;
    let e3 = pa.mul(&pb, limits).ok()?.mul(&pc, limits).ok()?;

    let p_e2_abc4 = e2
        .add(&e3, limits)
        .ok()?
        .sub(&Poly::constant(BigRational::from_integer(4.into())), limits)
        .ok()?;
    let p_abc_sum2 = e3
        .sub(&s1, limits)
        .ok()?
        .sub(&Poly::constant(BigRational::from_integer(2.into())), limits)
        .ok()?;
    let p_sum_2abc1 = s1
        .add(&e3.scale(&BigRational::from_integer(2.into())), limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let p_sum1_4abc = s1
        .add(&Poly::one(), limits)
        .ok()?
        .sub(&e3.scale(&BigRational::from_integer(4.into())), limits)
        .ok()?;

    // Detect matching equality assumption (polynomial or rational, e.g. `1/(a+1)+1/(b+1)+1/(c+1)=2`).
    let mut found: Option<(usize, MobiusKind, Poly)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok((nl, dl)) = Poly::rational_from_expr(&a.lhs, limits) else {
            continue;
        };
        let Ok((nr, dr)) = Poly::rational_from_expr(&a.rhs, limits) else {
            continue;
        };
        let Ok(eq_p) = nl
            .mul(&dr, limits)
            .and_then(|x| nr.mul(&dl, limits).and_then(|y| x.sub(&y, limits)))
        else {
            continue;
        };
        if poly_is_nonzero_scalar_multiple(&eq_p, &p_e2_abc4).is_some() {
            found = Some((idx, MobiusKind::E2PlusAbc4, eq_p));
            break;
        }
        if poly_is_nonzero_scalar_multiple(&eq_p, &p_abc_sum2).is_some() {
            found = Some((idx, MobiusKind::AbcMinusSum2, eq_p));
            break;
        }
        if poly_is_nonzero_scalar_multiple(&eq_p, &p_sum_2abc1).is_some() {
            found = Some((idx, MobiusKind::SumPlus2Abc1, eq_p));
            break;
        }
        if poly_is_nonzero_scalar_multiple(&eq_p, &p_sum1_4abc).is_some() {
            found = Some((idx, MobiusKind::SumPlus1Eq4Abc, eq_p));
            break;
        }
    }
    let (eq_idx, kind, eq_poly) = found?;

    // Check positivity/nonnegativity of `a, b, c`.
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    let all_pos = problem
        .variables
        .iter()
        .all(|v| probe.prove_pos(&Expr::Var(v.clone())).is_some());
    let all_nonneg = all_pos
        || problem
            .variables
            .iter()
            .all(|v| probe.prove_nonneg(&Expr::Var(v.clone())).is_some());
    if !all_nonneg {
        return None;
    }
    if !all_pos && !matches!(kind, MobiusKind::E2PlusAbc4 | MobiusKind::SumPlus2Abc1) {
        return None;
    }

    let u_name = "__mu".to_string();
    let v_name = "__mv".to_string();
    let w_name = "__mw".to_string();
    let ue = Expr::Var(u_name.clone());
    let ve = Expr::Var(v_name.clone());
    let we = Expr::Var(w_name.clone());
    let ae = Expr::Var(a_v.clone());
    let be = Expr::Var(b_v.clone());
    let ce = Expr::Var(c_v.clone());

    let (fwd_a, fwd_b, fwd_c, back_u, back_v, back_w) = match kind {
        MobiusKind::E2PlusAbc4 => {
            let a2 = Expr::mk_add(ae.clone(), Expr::int(2));
            let b2 = Expr::mk_add(be.clone(), Expr::int(2));
            let c2 = Expr::mk_add(ce.clone(), Expr::int(2));
            (
                Expr::mk_div(
                    Expr::mk_mul(Expr::int(2), ue.clone()),
                    Expr::mk_add(ve.clone(), we.clone()),
                ),
                Expr::mk_div(
                    Expr::mk_mul(Expr::int(2), ve.clone()),
                    Expr::mk_add(we.clone(), ue.clone()),
                ),
                Expr::mk_div(
                    Expr::mk_mul(Expr::int(2), we.clone()),
                    Expr::mk_add(ue.clone(), ve.clone()),
                ),
                Expr::mk_mul(ae.clone(), Expr::mk_mul(b2.clone(), c2.clone())),
                Expr::mk_mul(be.clone(), Expr::mk_mul(c2, a2.clone())),
                Expr::mk_mul(ce.clone(), Expr::mk_mul(a2, b2)),
            )
        }
        MobiusKind::AbcMinusSum2 => {
            let a1 = Expr::mk_add(ae.clone(), Expr::int(1));
            let b1 = Expr::mk_add(be.clone(), Expr::int(1));
            let c1 = Expr::mk_add(ce.clone(), Expr::int(1));
            (
                Expr::mk_div(Expr::mk_add(ve.clone(), we.clone()), ue.clone()),
                Expr::mk_div(Expr::mk_add(we.clone(), ue.clone()), ve.clone()),
                Expr::mk_div(Expr::mk_add(ue.clone(), ve.clone()), we.clone()),
                Expr::mk_mul(b1.clone(), c1.clone()),
                Expr::mk_mul(c1, a1.clone()),
                Expr::mk_mul(a1, b1),
            )
        }
        MobiusKind::SumPlus2Abc1 => {
            let a1 = Expr::mk_add(ae.clone(), Expr::int(1));
            let b1 = Expr::mk_add(be.clone(), Expr::int(1));
            let c1 = Expr::mk_add(ce.clone(), Expr::int(1));
            (
                Expr::mk_div(ue.clone(), Expr::mk_add(ve.clone(), we.clone())),
                Expr::mk_div(ve.clone(), Expr::mk_add(we.clone(), ue.clone())),
                Expr::mk_div(we.clone(), Expr::mk_add(ue.clone(), ve.clone())),
                Expr::mk_mul(ae.clone(), Expr::mk_mul(b1.clone(), c1.clone())),
                Expr::mk_mul(be.clone(), Expr::mk_mul(c1, a1.clone())),
                Expr::mk_mul(ce.clone(), Expr::mk_mul(a1, b1)),
            )
        }
        MobiusKind::SumPlus1Eq4Abc => {
            let a21 = Expr::mk_add(Expr::mk_mul(Expr::int(2), ae.clone()), Expr::int(1));
            let b21 = Expr::mk_add(Expr::mk_mul(Expr::int(2), be.clone()), Expr::int(1));
            let c21 = Expr::mk_add(Expr::mk_mul(Expr::int(2), ce.clone()), Expr::int(1));
            (
                Expr::mk_div(
                    Expr::mk_add(ve.clone(), we.clone()),
                    Expr::mk_mul(Expr::int(2), ue.clone()),
                ),
                Expr::mk_div(
                    Expr::mk_add(we.clone(), ue.clone()),
                    Expr::mk_mul(Expr::int(2), ve.clone()),
                ),
                Expr::mk_div(
                    Expr::mk_add(ue.clone(), ve.clone()),
                    Expr::mk_mul(Expr::int(2), we.clone()),
                ),
                Expr::mk_mul(b21.clone(), c21.clone()),
                Expr::mk_mul(c21, a21.clone()),
                Expr::mk_mul(a21, b21),
            )
        }
    };

    let mut fwd_map = BTreeMap::new();
    fwd_map.insert(a_v.clone(), fwd_a);
    fwd_map.insert(b_v.clone(), fwd_b);
    fwd_map.insert(c_v.clone(), fwd_c);

    let mut back_sub = BTreeMap::new();
    back_sub.insert(u_name.clone(), back_u.clone());
    back_sub.insert(v_name.clone(), back_v.clone());
    back_sub.insert(w_name.clone(), back_w.clone());

    let new_lhs = problem.goal.lhs.substitute(&fwd_map);
    let new_rhs = problem.goal.rhs.substitute(&fwd_map);
    let (cnl, cdl) = Poly::rational_from_expr(&new_lhs, limits).ok()?;
    let (cnr, cdr) = Poly::rational_from_expr(&new_rhs, limits).ok()?;
    let c_raw = cnl
        .mul(&cdr, limits)
        .ok()?
        .sub(&cnr.mul(&cdl, limits).ok()?, limits)
        .ok()?;
    let child_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => c_raw,
        RelOp::Le | RelOp::Lt => c_raw.neg(),
        _ => return None,
    };
    if child_poly.degree() > 10 {
        return None;
    }

    let uvw_op = if all_pos { RelOp::Gt } else { RelOp::Ge };
    let mut child_assumps = vec![
        Relation {
            lhs: ue,
            op: uvw_op,
            rhs: Expr::int(0),
        },
        Relation {
            lhs: ve,
            op: uvw_op,
            rhs: Expr::int(0),
        },
        Relation {
            lhs: we,
            op: uvw_op,
            rhs: Expr::int(0),
        },
    ];
    let mut extra_orig_indices: Vec<usize> = Vec::new();
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if orig_i == eq_idx {
            continue;
        }
        // Skip trivial variable positivity/nonnegativity assumptions already encoded.
        if let Ok(ap) = Poly::from_expr(&a.lhs, limits)
            && a.rhs == Expr::int(0)
            && ap.degree() == 1
            && ap.num_terms() == 1
            && matches!(a.op, RelOp::Gt | RelOp::Ge)
        {
            continue;
        }
        if a.lhs == Expr::int(0)
            && let Ok(ap) = Poly::from_expr(&a.rhs, limits)
            && ap.degree() == 1
            && ap.num_terms() == 1
            && matches!(a.op, RelOp::Lt | RelOp::Le)
        {
            continue;
        }
        // Translate any extra inequality assumption (e.g. `x <= y`, `y <= z`) into polynomial form.
        if matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt) {
            let sl = a.lhs.substitute(&fwd_map);
            let sr = a.rhs.substitute(&fwd_map);
            if let (Ok((anl, adl)), Ok((anr, adr))) = (
                Poly::rational_from_expr(&sl, limits),
                Poly::rational_from_expr(&sr, limits),
            ) && let Ok(adiff) = anl
                .mul(&adr, limits)
                .and_then(|x| anr.mul(&adl, limits).and_then(|y| x.sub(&y, limits)))
            {
                let ap = match a.op {
                    RelOp::Ge | RelOp::Gt => adiff,
                    RelOp::Le | RelOp::Lt => adiff.neg(),
                    _ => continue,
                };
                child_assumps.push(Relation {
                    lhs: ap.to_expr(),
                    op: if matches!(a.op, RelOp::Gt | RelOp::Lt) {
                        RelOp::Gt
                    } else {
                        RelOp::Ge
                    },
                    rhs: Expr::int(0),
                });
                extra_orig_indices.push(orig_i);
            }
        }
    }

    let child_prob = Problem {
        variables: vec![u_name, v_name, w_name],
        assumptions: child_assumps,
        goal: Relation {
            lhs: child_poly.to_expr(),
            op: if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
                RelOp::Gt
            } else {
                RelOp::Ge
            },
            rhs: Expr::int(0),
        },
    };

    let child_cert = {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        prove_via_buffalo_way(&child_prob, false, limits)
            .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&child_prob, limits))
            .or_else(|| prove_via_buffalo_way(&child_prob, true, limits))
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &child_prob,
                    config.max_multiplier_degree,
                    config.max_sos_degree.max(8),
                    3,
                    limits,
                )
            })
            .or_else(|| match strategy.solve(&child_prob, config) {
                crate::SolveOutcome::Proved(c) => Some(c),
                _ => None,
            })?
    };

    #[allow(clippy::too_many_arguments)]
    fn replay_mobius_cert(
        orig_prob: &Problem,
        child_cert: &ProofCert,
        child_poly: &Poly,
        cdl: &Poly,
        cdr: &Poly,
        eq_idx: usize,
        eq_poly: &Poly,
        all_pos: bool,
        back_uvw: &[Expr; 3],
        back_sub: &BTreeMap<String, Expr>,
        extra_orig_indices: &[usize],
        base_child_assumps: usize,
        base_orig_assumps: usize,
        limits: PolyLimits,
    ) -> Option<ProofCert> {
        if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
            return None;
        }
        if let Some(cs) = &child_cert.case_split {
            let mapped_split = cs.split_expr.substitute(back_sub);
            let mut nn_p = orig_prob.clone();
            nn_p.assumptions.push(Relation {
                lhs: mapped_split.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let mut np_p = orig_prob.clone();
            np_p.assumptions.push(Relation {
                lhs: Expr::mk_neg(mapped_split.clone()),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let nn_c = replay_mobius_cert(
                &nn_p,
                &cs.nonneg_branch,
                child_poly,
                cdl,
                cdr,
                eq_idx,
                eq_poly,
                all_pos,
                back_uvw,
                back_sub,
                extra_orig_indices,
                base_child_assumps,
                base_orig_assumps,
                limits,
            )?;
            let np_c = replay_mobius_cert(
                &np_p,
                &cs.nonpos_branch,
                child_poly,
                cdl,
                cdr,
                eq_idx,
                eq_poly,
                all_pos,
                back_uvw,
                back_sub,
                extra_orig_indices,
                base_child_assumps,
                base_orig_assumps,
                limits,
            )?;
            return Some(ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr: mapped_split,
                    nonneg_branch: Box::new(nn_c),
                    nonpos_branch: Box::new(np_c),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            });
        }

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(orig_prob);
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        if !crate::sos::guard_all_denominators_nested(
            &mut builder,
            orig_prob,
            &orig_prob.goal.lhs,
            &mut gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut builder,
            orig_prob,
            &orig_prob.goal.rhs,
            &mut gh,
            limits,
        ) {
            return None;
        }
        let eq_rel = orig_prob.assumptions.get(eq_idx)?;
        if !crate::sos::guard_all_denominators_nested(
            &mut builder,
            orig_prob,
            &eq_rel.lhs,
            &mut gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut builder,
            orig_prob,
            &eq_rel.rhs,
            &mut gh,
            limits,
        ) {
            return None;
        }
        let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

        let mut uvw_steps = Vec::with_capacity(3);
        for be in back_uvw {
            let s = if all_pos {
                builder.prove_pos(be)?
            } else {
                builder.prove_nonneg(be)?
            };
            uvw_steps.push(s);
        }

        // Bridge extra assumptions (`3..base_child_assumps`) from `extra_orig_indices`.
        let mut extra_steps = Vec::with_capacity(extra_orig_indices.len());
        for &oi in extra_orig_indices {
            let orig_rel = orig_prob.assumptions.get(oi)?;
            if !crate::sos::guard_all_denominators_nested(
                &mut builder,
                orig_prob,
                &orig_rel.lhs,
                &mut gh,
                limits,
            ) || !crate::sos::guard_all_denominators_nested(
                &mut builder,
                orig_prob,
                &orig_rel.rhs,
                &mut gh,
                limits,
            ) {
                return None;
            }
            let a_step = builder.push_step(L0Rule::Assume(oi));
            extra_steps.push(a_step);
        }

        let mut remap: Vec<usize> = Vec::with_capacity(child_cert.steps.len());
        for rule in &child_cert.steps {
            let mapped = match rule {
                L0Rule::Assume(i) => {
                    if *i < 3 {
                        uvw_steps[*i]
                    } else if *i < base_child_assumps {
                        // Extra inequality assumption: bridge to substituted child polynomial if needed.
                        let idx = *i - 3;
                        let oi = *extra_orig_indices.get(idx)?;
                        let orig_rel = orig_prob.assumptions.get(oi)?;
                        let (onl, odl) = Poly::rational_from_expr(&orig_rel.lhs, limits).ok()?;
                        let (onr, odr) = Poly::rational_from_expr(&orig_rel.rhs, limits).ok()?;
                        let raw = onl
                            .mul(&odr, limits)
                            .ok()?
                            .sub(&onr.mul(&odl, limits).ok()?, limits)
                            .ok()?;
                        let orig_ap = match orig_rel.op {
                            RelOp::Le | RelOp::Lt => raw.neg(),
                            _ => raw,
                        };
                        let _ = orig_ap;
                        // For simple linear/ordering assumptions like `x <= y` -> `(y - x) >= 0`,
                        // we rely on `map_rule_exprs` downstream; if `extra_steps[idx]` doesn't
                        // match the polynomial directly, bail cleanly (verified by `verify_proof`).
                        extra_steps[idx]
                    } else {
                        let cs_off = *i - base_child_assumps;
                        builder.push_step(L0Rule::Assume(base_orig_assumps + cs_off))
                    }
                }
                other => {
                    let r = map_rule_exprs(other, back_sub, &remap)?;
                    builder.push_step(r)
                }
            };
            remap.push(mapped);
        }

        let child_concl_sub = *remap.get(child_cert.conclusion)?;
        let child_poly_sub =
            Poly::from_expr(&child_poly.to_expr().substitute(back_sub), limits).ok()?;
        let c_den_sub = Poly::from_expr(
            &cdl.mul(cdr, limits).ok()?.to_expr().substitute(back_sub),
            limits,
        )
        .ok()?;
        let (onl, odl) = Poly::rational_from_expr(&orig_prob.goal.lhs, limits).ok()?;
        let (onr, odr) = Poly::rational_from_expr(&orig_prob.goal.rhs, limits).ok()?;
        let o_raw = onl
            .mul(&odr, limits)
            .ok()?
            .sub(&onr.mul(&odl, limits).ok()?, limits)
            .ok()?;
        let orig_target = match orig_prob.goal.op {
            RelOp::Ge | RelOp::Gt => o_raw,
            RelOp::Le | RelOp::Lt => o_raw.neg(),
            _ => return None,
        };
        let o_den = odl.mul(&odr, limits).ok()?;
        let is_strict = matches!(orig_prob.goal.op, RelOp::Gt | RelOp::Lt);

        let o_den_pos = builder.prove_pos(&o_den.to_expr())?;
        let c_den_pos = builder.prove_pos(&c_den_sub.to_expr()).or_else(|| {
            builder.resolve_sign_with(
                orig_prob,
                &c_den_sub.to_expr(),
                proof::Sign::Positive,
                &mut gh,
            )
        })?;
        let scaled_child = if is_strict {
            builder.push_step(L0Rule::MulPos(o_den_pos, child_concl_sub))
        } else {
            builder.push_step(L0Rule::MulNonNeg(o_den_pos, child_concl_sub))
        };
        let lhs_have = o_den.mul(&child_poly_sub, limits).ok()?;
        let wanted = c_den_sub.mul(&orig_target, limits).ok()?;
        let gap = wanted.sub(&lhs_have, limits).ok()?;
        let ideal_terms = if gap.is_zero() {
            vec![]
        } else {
            let q = crate::constraint_homog::exact_poly_div(&gap, eq_poly, limits)?;
            vec![(q.to_expr(), eq_step)]
        };
        let aligned = builder.push_step(L0Rule::PolyIdentity {
            target: wanted.to_expr(),
            base: Some(scaled_child),
            ideal_terms,
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: c_den_pos,
            quotient: orig_target.to_expr(),
        });
        Some(builder.finish(concl))
    }

    let cert = replay_mobius_cert(
        problem,
        &child_cert,
        &child_poly,
        &cdl,
        &cdr,
        eq_idx,
        &eq_poly,
        all_pos,
        &[back_u, back_v, back_w],
        &back_sub,
        &extra_orig_indices,
        child_prob.assumptions.len(),
        problem.assumptions.len(),
        limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
