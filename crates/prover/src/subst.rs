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
    collect_even_power_gcds(&problem.goal.lhs, &var_map, &mut exp_gcds)?;
    collect_even_power_gcds(&problem.goal.rhs, &var_map, &mut exp_gcds)?;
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

    let sub_cert = prove_via_buffalo_way(&reduced_prob, false, limits)
        .or_else(|| {
            prove_inequality_sos(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })
        .or_else(|| prove_via_buffalo_way(&reduced_prob, true, limits))?;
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
    let mul_prob = Problem {
        variables: reduced_prob.variables.clone(),
        assumptions: reduced_prob.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_mul(sum_ev.clone(), reduced_prob.goal.lhs.clone()),
            op: reduced_prob.goal.op,
            rhs: Expr::mk_mul(sum_ev, reduced_prob.goal.rhs.clone()),
        },
    };
    let mul_cert = crate::sos::prove_inequality_sos_no_homog(
        &mul_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )?;
    if !mul_cert.radical_lifts.is_empty()
        || mul_cert.homogenization.is_some()
        || mul_cert.case_split.is_some()
    {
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

    let sk_pos = power_pos_steps[k as usize];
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

/// Try eliminating a unit-product constraint `a_0 * a_1 * ... * a_{n-1} = 1` (`a_i > 0`)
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

    // Require an equality assumption `prod(v_i) = 1` (i.e., `prod - 1 = 0` or `1 - prod = 0`).
    let mut prod_poly = Poly::one();
    for v in &problem.variables {
        prod_poly = prod_poly.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_poly.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_poly, limits).ok()?;
    let (_eq_step, eq_poly) = if let Some(&s) = builder.eq_steps.get(&eq_p_pos) {
        (s, eq_p_pos)
    } else if let Some(&s) = builder.eq_steps.get(&eq_p_neg) {
        (s, eq_p_neg)
    } else {
        return None;
    };

    // Only apply when there are no OTHER non-trivial assumptions besides `v_i > 0` and `prod = 1`.
    // (Other assumptions would also need to be substituted; we substitute them cleanly too!)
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
        let is_var_pos = matches!((&a.lhs, a.op, &a.rhs), (Expr::Var(_), RelOp::Gt | RelOp::Ge, Expr::Num(r)) if r.is_zero());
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

    let reduced_prob = Problem {
        variables: u_vars.clone(),
        assumptions: red_assumps.clone(),
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_sub),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_sub),
        },
    };

    // Also build the **minimal-degree cleared polynomial** `poly_reduced_prob`:
    // Clear `problem.goal` ONCE (`target_poly(a)`), substitute `a_i = u_i / u_{i+1}`, and clear
    // by the exact minimal monomial `M(u) = prod u_i^{max_neg_exp_i}`!
    // This eliminates nested-fraction degree blowup (e.g., deg 9 -> deg 3 on `train_238`,
    // deg 24 -> deg 9 on `train_37`, deg 18 -> deg 6 on `train_332`)!
    let poly_reduced_info: Option<(Problem, Poly)> = (|| {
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
            variables: u_vars.clone(),
            assumptions: red_assumps,
            goal: Relation {
                lhs: cleared_u.to_expr(),
                op: p_op,
                rhs: Expr::int(0),
            },
        };
        Some((p_prob, monom_u))
    })();

    // Back-substitution map:
    // `__u_{n-1} = 1`, `__u_k = a_k * a_{k+1} * ... * a_{n-2}` for `k < n - 1`!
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

    // 1. Try minimal-degree cleared polynomial form via fast Buffalo Way, SOS, and SOS Buffalo Way!
    if let Some((ref p_prob, ref monom_u)) = poly_reduced_info {
        let p_cert = prove_via_buffalo_way(p_prob, false, limits)
            .or_else(|| {
                prove_inequality_sos(p_prob, max_mult_deg, max_sos_deg, max_sos_vars, limits)
            })
            .or_else(|| prove_via_buffalo_way(p_prob, true, limits));
        if let Some(cert) = p_cert
            && cert.homogenization.is_none()
            && cert.radical_lifts.is_empty()
            && let Some(full) = replay_prod_one_poly_cert(
                problem,
                p_prob,
                &cert,
                &back_sub,
                monom_u,
                &eq_poly,
                &[],
                limits,
            )
        {
            return Some(full);
        }
    }

    // 2. Fallback: rational form via Titu / Complement-Titu!
    let sub_cert = prove_via_titu_cauchy(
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
        let nonneg_branch = replay_prod_one_poly_cert(
            &nonneg_prob,
            poly_prob,
            &cs.nonneg_branch,
            back_sub,
            monom_u,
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
        let nonpos_branch = replay_prod_one_poly_cert(
            &nonpos_prob,
            poly_prob,
            &cs.nonpos_branch,
            back_sub,
            monom_u,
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

    let mut u_pos_steps: Vec<usize> = vec![0; n];
    u_pos_steps[n - 1] = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    for k in (0..n - 1).rev() {
        u_pos_steps[k] = if k == n - 2 {
            var_pos_steps[k]
        } else {
            builder.push_step(L0Rule::MulPos(var_pos_steps[k], u_pos_steps[k + 1]))
        };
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
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };

    let wanted = m_sub.mul(&target_poly, limits).ok()?;
    let diff = wanted.sub(&sub_proved_poly, limits).ok()?;
    let ideal_terms = if diff.is_zero() {
        vec![]
    } else {
        let q = exact_div_by_prod_minus_one(&diff, eq_poly, limits)?;
        vec![(q.to_expr(), eq_step)]
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: wanted.to_expr(),
        base: Some(sub_concl_step),
        ideal_terms,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: m_pos,
        quotient: target_poly.to_expr(),
    });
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

    let mut u_pos_steps: Vec<usize> = vec![0; n];
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    u_pos_steps[n - 1] = one_pos;
    for k in (0..n - 1).rev() {
        let step_k = if k == n - 2 {
            var_pos_steps[k]
        } else {
            builder.push_step(L0Rule::MulPos(var_pos_steps[k], u_pos_steps[k + 1]))
        };
        u_pos_steps[k] = step_k;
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
        let q_poly = exact_div_by_prod_minus_one(&diff, eq_poly, limits)?;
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

    let sub_cert = prove_via_titu_cauchy(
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
        prove_inequality_sos(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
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
