//! Deterministic Multi-Step Pure-L0 Reasoning Engine (No AI Yet, Budgeted Depth <= 2).
//!
//! Chains sound, certificate-preserving mathematical transformations so that multi-step
//! competition proofs (e.g., `sqrt-var substitution -> Titu/Cauchy -> SOS`, or
//! `general reciprocal substitution -> tangent/auto-homog -> SOS`, or `goal splitting`)
//! compile down to a single 100% pure-L0 `verify::ProofCert` verified by `verify::verify_proof`.

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use std::collections::{BTreeMap, BTreeSet};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Entry point for budgeted multi-step pure-L0 reasoning.
pub fn prove_multistep(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if config.max_multistep_depth == 0 {
        return None;
    }
    let mut sub_config = config.clone();
    sub_config.max_multistep_depth = config.max_multistep_depth - 1;

    // Step A: Square-root variable substitution `v_i = u_i^2` (`u_i > 0`) for problems containing
    // monomial square roots `sqrt(v_i)`, `sqrt(v_i*v_j)`, `sqrt(v_i/v_j)`.
    if let Some(cert) = prove_via_sqrt_var_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step A2: Cube-root variable substitution `v_i = u_i^3` (`u_i > 0`) for problems containing
    // monomial cube roots `v_i^(1/3)` or `(v_0 * v_1 * v_2)^(1/3)`.
    if let Some(cert) = prove_via_cbrt_var_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step B: General reciprocal substitution `v_i = 1 / u_i` (`u_i > 0`) for reciprocal-sum
    // constraints (`1/a + 1/b + ... = K`, `a+b+c = abc`, `ab+bc+ca = K*abc`).
    if let Some(cert) = prove_via_general_recip_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step C: Linear inequality shift (`v_k >= E(other vars)` -> `v_k = E + t`, `t >= 0`),
    // e.g., `a >= b + c` -> `a = b + c + t`.
    if let Some(cert) = prove_via_linear_ineq_shift(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step D: Pure-L0 Goal Splitting (`sum_1 + sum_2 >= C_1 + C_2`, e.g., 4-var dual Nesbitt sums).
    if let Some(cert) = prove_via_goal_split(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step E: Pure-L0 4-var Subset Decomposition (`sum_{3 of 4} f(S) >= c * sum x_i^d`).
    if let Some(cert) = prove_via_subset_decomp(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step F: Pure-L0 Homogeneous Inequality-Assumption Relaxation (`A >= B > 0` with `deg(A) != deg(B)`).
    if let Some(cert) = prove_via_homog_ineq_relax(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step G: Pure-L0 Signed / Odd-Degree Square Lift (`B > 0 && B^2 - A^2 >= 0 => A <= B`).
    if let Some(cert) = prove_via_abs_square_lift(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step H: Pure-L0 Positive Variable Rescaling (`v_i = r_i * u_i`, centering rational equality point to `(1,...,1)`).
    if let Some(cert) = prove_via_pos_rescale(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    None
}

/// Replace `sqrt(monomial_ratio)` with exact expressions in `u_i = sqrt(v_i)`:
/// - `sqrt(v_i) -> u_i`
/// - `sqrt(v_i * v_j) -> u_i * u_j`
/// - `sqrt(v_i / v_j) -> u_i / u_j`
/// - `v_i -> u_i^2` (for remaining occurrences)
fn rewrite_expr_sqrt_vars(e: &Expr, var_to_u: &BTreeMap<String, String>) -> Expr {
    match e {
        Expr::Num(_) => e.clone(),
        Expr::Var(v) => {
            if let Some(u) = var_to_u.get(v) {
                Expr::mk_pow(Expr::Var(u.clone()), Expr::int(2))
            } else {
                e.clone()
            }
        }
        Expr::Neg(a) => Expr::mk_neg(rewrite_expr_sqrt_vars(a, var_to_u)),
        Expr::Add(a, b) => Expr::mk_add(
            rewrite_expr_sqrt_vars(a, var_to_u),
            rewrite_expr_sqrt_vars(b, var_to_u),
        ),
        Expr::Sub(a, b) => Expr::mk_sub(
            rewrite_expr_sqrt_vars(a, var_to_u),
            rewrite_expr_sqrt_vars(b, var_to_u),
        ),
        Expr::Mul(a, b) => Expr::mk_mul(
            rewrite_expr_sqrt_vars(a, var_to_u),
            rewrite_expr_sqrt_vars(b, var_to_u),
        ),
        Expr::Div(a, b) => Expr::mk_div(
            rewrite_expr_sqrt_vars(a, var_to_u),
            rewrite_expr_sqrt_vars(b, var_to_u),
        ),
        Expr::Pow(a, b) => Expr::mk_pow(
            rewrite_expr_sqrt_vars(a, var_to_u),
            rewrite_expr_sqrt_vars(b, var_to_u),
        ),
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            if let Some(simplified) = simplify_sqrt_monomial(&args[0], var_to_u) {
                simplified
            } else {
                Expr::Call(
                    name.clone(),
                    vec![rewrite_expr_sqrt_vars(&args[0], var_to_u)],
                )
            }
        }
        Expr::Call(name, args) => Expr::Call(
            name.clone(),
            args.iter()
                .map(|a| rewrite_expr_sqrt_vars(a, var_to_u))
                .collect(),
        ),
    }
}

/// If `e` is a product/quotient of variables in `var_to_u` (and positive perfect-square rationals),
/// return its exact square root in `u_i = sqrt(v_i)`.
fn simplify_sqrt_monomial(e: &Expr, var_to_u: &BTreeMap<String, String>) -> Option<Expr> {
    match e {
        Expr::Var(v) => var_to_u.get(v).map(|u| Expr::Var(u.clone())),
        Expr::Num(r) if r.is_positive() => {
            let rn = r.numer().sqrt();
            let rd = r.denom().sqrt();
            if &rn * &rn == *r.numer() && &rd * &rd == *r.denom() {
                Some(Expr::Num(BigRational::new(rn, rd)))
            } else {
                None
            }
        }
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            simplify_sqrt_monomial(a, var_to_u)?,
            simplify_sqrt_monomial(b, var_to_u)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            simplify_sqrt_monomial(a, var_to_u)?,
            simplify_sqrt_monomial(b, var_to_u)?,
        )),
        _ => None,
    }
}

/// Pure-L0 Multi-Step Square-Root Variable Substitution (`v_i = u_i^2`, `u_i > 0`):
/// Eliminates all monomial square roots (`sqrt(a)`, `sqrt(a*b)`, `sqrt(a/b)`), recursively invokes
/// the full `strategy` (unlocking Titu, Tangent, Subst, SOS on the rationalized problem!), and
/// back-substitutes `u_i = sqrt(v_i)` via `RadicalLift` into a 100% pure-L0 `ProofCert`.
fn prove_via_sqrt_var_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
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
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Require every variable to be strictly positive (`v_i > 0`) so `u_i = sqrt(v_i) > 0`.
    let mut var_pos: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__sq{i}")).collect();
    let var_to_u: BTreeMap<String, String> = problem
        .variables
        .iter()
        .cloned()
        .zip(u_vars.iter().cloned())
        .collect();

    let new_lhs = rewrite_expr_sqrt_vars(&problem.goal.lhs, &var_to_u);
    let new_rhs = rewrite_expr_sqrt_vars(&problem.goal.rhs, &var_to_u);
    // Only proceed if at least one radical was eliminated (and preferably all!).
    if new_lhs.has_radicals() || new_rhs.has_radicals() {
        return None;
    }

    // Rewrite assumptions cleanly:
    // - `v_i > 0` -> `u_i > 0`
    // - `prod(v_i) = 1` -> `prod(u_i) = 1` (since `u_i > 0` and `(prod u_i)^2 = 1 => prod u_i = 1`!)
    // - other assumptions -> substitute `v_i -> u_i^2` and `sqrt(monomial) -> u_monomial`.
    let mut prod_v = Poly::one();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
    }
    let mut new_assumps: Vec<Relation> = Vec::new();
    // Track how each `new_assumps[j]` maps back to a step in `builder`!
    let mut back_maps: Vec<SqrtAssumpBackMap> = Vec::new();

    for (i, u) in u_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        back_maps.push(SqrtAssumpBackMap::RadNonNeg(i));
    }

    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        // Skip bare `v_i > 0` / `v_i >= 0` (already represented by `u_i > 0`).
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && var_to_u.contains_key(v)
        {
            continue;
        }
        // Check `prod(v_i) = 1` -> `prod(u_i) = 1`!
        if a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && let (Ok(pl), Ok(pr)) = (
                Poly::from_expr(&a.lhs, limits),
                Poly::from_expr(&a.rhs, limits),
            )
            && let Ok(diff) = pl.sub(&pr, limits)
            && (diff == prod_v.sub(&Poly::one(), limits).ok()?
                || diff == Poly::one().sub(&prod_v, limits).ok()?)
        {
            let prod_u_expr = u_vars
                .iter()
                .map(|u| Expr::Var(u.clone()))
                .reduce(Expr::mk_mul)?;
            new_assumps.push(Relation {
                lhs: prod_u_expr,
                op: RelOp::Eq,
                rhs: Expr::int(1),
            });
            back_maps.push(SqrtAssumpBackMap::ProdOneFromSq(orig_i));
            continue;
        }
        let al = rewrite_expr_sqrt_vars(&a.lhs, &var_to_u);
        let ar = rewrite_expr_sqrt_vars(&a.rhs, &var_to_u);
        if al.has_radicals() || ar.has_radicals() {
            return None;
        }
        new_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        back_maps.push(SqrtAssumpBackMap::OrigAssump(orig_i));
    }

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };

    let SolveOutcome::Proved(sub_cert) = strategy.solve(&sub_prob, sub_config) else {
        return None;
    };
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_sqrt_var_cert(
        problem, &sub_prob, &sub_cert, &u_vars, &var_to_u, &back_maps, limits,
    )
}

#[derive(Clone, Copy)]
pub(crate) enum SqrtAssumpBackMap {
    RadNonNeg(usize),               // u_i > 0 -> RadicalNonNeg(i)
    ProdOneFromSq(usize),           // prod(u_i) - 1 = 0 derived from prod(v_i) - 1 = 0
    OrigAssump(usize),              // original assumption index `orig_idx`
    DiffSplit(usize, usize, usize), // `Assume(orig_idx)` is `v_hi - v_lo >= 0` -> `u_hi - u_lo >= 0` via `DivPosFactor` on `u_hi + u_lo > 0`
}

/// Detect if `e` is `u_hi - u_lo` (exact difference of two variables in `u_vars`).
fn match_var_diff(e: &Expr, u_vars: &[String], limits: PolyLimits) -> Option<(usize, usize)> {
    let p = Poly::from_expr(e, limits).ok()?;
    if p.terms().len() != 2 {
        return None;
    }
    let mut hi: Option<usize> = None;
    let mut lo: Option<usize> = None;
    for (m, c) in p.terms() {
        if m.degree() != 1 {
            return None;
        }
        let v = m.powers().keys().next()?;
        let idx = u_vars.iter().position(|u| u == v)?;
        if c.is_one() {
            hi = Some(idx);
        } else if *c == -BigRational::one() {
            lo = Some(idx);
        } else {
            return None;
        }
    }
    Some((hi?, lo?))
}

#[allow(clippy::too_many_arguments)]
fn replay_sqrt_var_cert(
    problem: &Problem,
    sub_prob: &Problem,
    sub_cert: &ProofCert,
    u_vars: &[String],
    var_to_u: &BTreeMap<String, String>,
    back_maps: &[SqrtAssumpBackMap],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let (hi, lo) = match_var_diff(&cs.split_expr, u_vars, limits)?;
        let mapped_split = Expr::mk_sub(
            Expr::Var(problem.variables[hi].clone()),
            Expr::Var(problem.variables[lo].clone()),
        );
        let new_orig_idx = problem.assumptions.len();

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut nn_maps = back_maps.to_vec();
        nn_maps.push(SqrtAssumpBackMap::DiffSplit(new_orig_idx, hi, lo));
        let nonneg_branch = replay_sqrt_var_cert(
            &nn_prob,
            sub_prob,
            &cs.nonneg_branch,
            u_vars,
            var_to_u,
            &nn_maps,
            limits,
        )?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut np_maps = back_maps.to_vec();
        np_maps.push(SqrtAssumpBackMap::DiffSplit(new_orig_idx, lo, hi));
        let nonpos_branch = replay_sqrt_var_cert(
            &np_prob,
            sub_prob,
            &cs.nonpos_branch,
            u_vars,
            var_to_u,
            &np_maps,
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
    let mut var_pos = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }
    let mut prod_v = Poly::one();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
    }

    // Back-substitute in 100% pure L0!
    // Lift every original variable `v_i` -> `u_i = sqrt(v_i)` (`u_i^2 - v_i = 0`, `u_i > 0`)!
    let mut u_pos_steps = Vec::with_capacity(n);
    let mut u_eq_steps = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: u_vars[i].clone(),
            radicand: Expr::Var(v.clone()),
            nonneg_step: var_pos[i],
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&u_vars[i]), r_pos);
        builder.nonneg_steps.insert(Poly::var(&u_vars[i]), r_pos);
        u_pos_steps.push(r_pos);
        u_eq_steps.push(r_eq);
    }

    // Also lift any compound monomial radicands appearing directly in `problem` (e.g., `sqrt(a/b)` or `sqrt(b*c)`)
    // and prove `r_compound - u_monomial == 0` via `DivPosFactor` on `(r_compound + u_monomial) > 0`!
    let mut extra_rad_eqs: Vec<(String, Poly, usize)> = Vec::new();
    let mut all_orig_rads: Vec<Expr> = problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
        .collect();
    for a in &problem.assumptions {
        all_orig_rads.extend(a.lhs.sqrt_radicands());
        all_orig_rads.extend(a.rhs.sqrt_radicands());
    }
    let mut seen_extra = std::collections::BTreeSet::new();
    let mut extra_cnt = 0usize;
    for rad in all_orig_rads {
        if matches!(&rad, Expr::Var(v) if var_to_u.contains_key(v)) {
            continue;
        }
        if !seen_extra.insert(rad.clone()) {
            continue;
        }
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let nn_step = builder.prove_pos(&rn.to_expr())?;
        let r_var = format!("__sr{extra_cnt}");
        extra_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: r_var.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&r_var), r_pos);
        builder.nonneg_steps.insert(Poly::var(&r_var), r_pos);

        // Relate `r_var` to `u_expr = simplify_sqrt_monomial(&rad)`:
        // `d_u * r_var = n_u` since `(d_u * r_var)^2 - n_u^2 = 0` modulo `u_i^2 - v_i = 0` and `rd * r_var^2 - rn = 0`!
        let u_expr = simplify_sqrt_monomial(&rad, var_to_u)?;
        let (nu, du) = Poly::rational_from_expr(&u_expr, limits).ok()?;
        let du_r = du.mul(&Poly::var(&r_var), limits).ok()?;
        let diff_p = du_r.sub(&nu, limits).ok()?;
        let sum_p = du_r.add(&nu, limits).ok()?;
        let sum_pos = builder.prove_pos(&sum_p.to_expr())?;
        // Express `du^2 * r_var^2 - nu^2 = rd * r_var^2 - rn + sum h_i * (u_i^2 - v_i)`!
        // Notice: `rd` is a monomial in `v_i` equal to `du^2` modulo `u_i^2 - v_i = 0`, and `rn` equals `nu^2`!
        let prod_p = sum_p.mul(&diff_p, limits).ok()?;
        // Build exact ideal terms: `1 * (rd * r_var^2 - rn)` + reduction of `(du^2 - rd) * r_var^2 - (nu^2 - rn)` mod `u_i^2 - v_i`!
        let rd_r2_rn = rd
            .mul(&Poly::var(&r_var).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        let rem = prod_p.sub(&rd_r2_rn, limits).ok()?;
        let mut ideal_terms: Vec<(Expr, usize)> = vec![(Expr::int(1), r_eq)];
        if !rem.is_zero() {
            let (qs, final_rem) = reduce_mod_u_sq_eqs(&rem, &problem.variables, u_vars, limits)?;
            if !final_rem.is_zero() {
                return None;
            }
            for (i, q) in qs.into_iter().enumerate() {
                if !q.is_zero() {
                    ideal_terms.push((q.to_expr(), u_eq_steps[i]));
                }
            }
        }
        let prod_zero = builder.push_step(L0Rule::PolyIdentity {
            target: prod_p.to_expr(),
            base: None,
            ideal_terms,
        });
        let eq_rel = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_zero,
            pos_factor_step: sum_pos,
            quotient: diff_p.to_expr(),
        });
        extra_rad_eqs.push((r_var, diff_p, eq_rel));
    }

    // Pre-build mapped assumption steps in `builder`!
    let mut assump_steps: Vec<usize> = Vec::with_capacity(back_maps.len());
    for bm in back_maps {
        match bm {
            SqrtAssumpBackMap::RadNonNeg(i) => assump_steps.push(u_pos_steps[*i]),
            SqrtAssumpBackMap::ProdOneFromSq(orig_i) => {
                // Derive `prod(u_i) - 1 = 0` from `prod(v_i) - 1 = 0` via `DivPosFactor` by `prod(u_i) + 1 > 0`!
                let orig_step = builder.push_step(L0Rule::Assume(*orig_i));
                let mut prod_u = Poly::one();
                let mut prod_u_pos = u_pos_steps[0];
                for (i, u) in u_vars.iter().enumerate() {
                    prod_u = prod_u.mul(&Poly::var(u), limits).ok()?;
                    if i > 0 {
                        prod_u_pos = builder.push_step(L0Rule::MulPos(prod_u_pos, u_pos_steps[i]));
                    }
                }
                let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
                let sum_pos = builder.push_step(L0Rule::AddNonNeg(prod_u_pos, one_pos));
                let prod_u_sq_m1 = prod_u.pow(2, limits).ok()?.sub(&Poly::one(), limits).ok()?;
                // Express `prod(u_i)^2 - 1` modulo `prod(v_i) - 1` and `u_i^2 - v_i`!
                let a_rel = &problem.assumptions[*orig_i];
                let orig_diff = Poly::from_expr(&a_rel.lhs, limits)
                    .ok()?
                    .sub(&Poly::from_expr(&a_rel.rhs, limits).ok()?, limits)
                    .ok()?;
                let sign_orig = if orig_diff == prod_v.sub(&Poly::one(), limits).ok()? {
                    1i64
                } else {
                    -1i64
                };
                let rem = prod_u_sq_m1
                    .sub(&prod_v.sub(&Poly::one(), limits).ok()?, limits)
                    .ok()?;
                let (qs, final_rem) =
                    reduce_mod_u_sq_eqs(&rem, &problem.variables, u_vars, limits)?;
                if !final_rem.is_zero() {
                    return None;
                }
                let mut ideal_terms = vec![(Expr::int(sign_orig), orig_step)];
                for (i, q) in qs.into_iter().enumerate() {
                    if !q.is_zero() {
                        ideal_terms.push((q.to_expr(), u_eq_steps[i]));
                    }
                }
                let sq_zero = builder.push_step(L0Rule::PolyIdentity {
                    target: prod_u_sq_m1.to_expr(),
                    base: None,
                    ideal_terms,
                });
                let prod_u_m1 = prod_u.sub(&Poly::one(), limits).ok()?;
                let eq_u = builder.push_step(L0Rule::DivPosFactor {
                    product_step: sq_zero,
                    pos_factor_step: sum_pos,
                    quotient: prod_u_m1.to_expr(),
                });
                assump_steps.push(eq_u);
            }
            SqrtAssumpBackMap::OrigAssump(orig_i) => {
                // Convert original assumption (with `v_i` and compound rads) into `u_i` form via `PolyIdentity`!
                let orig_step = builder.push_step(L0Rule::Assume(*orig_i));
                let a = &problem.assumptions[*orig_i];
                let mut al_orig = a.lhs.clone();
                let mut ar_orig = a.rhs.clone();
                for lift in &builder.radical_lifts {
                    al_orig = al_orig.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
                    ar_orig = ar_orig.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
                }
                let (n1o, d1o) = Poly::rational_from_expr(&al_orig, limits).ok()?;
                let (n2o, d2o) = Poly::rational_from_expr(&ar_orig, limits).ok()?;
                if d1o != Poly::one() || d2o != Poly::one() {
                    return None;
                }
                let orig_p = match a.op {
                    RelOp::Eq | RelOp::Ge | RelOp::Gt => n1o.sub(&n2o, limits).ok()?,
                    RelOp::Le | RelOp::Lt => n2o.sub(&n1o, limits).ok()?,
                    RelOp::Ne => return None,
                };
                let al_u = rewrite_expr_sqrt_vars(&a.lhs, var_to_u);
                let ar_u = rewrite_expr_sqrt_vars(&a.rhs, var_to_u);
                let (n1u, d1u) = Poly::rational_from_expr(&al_u, limits).ok()?;
                let (n2u, d2u) = Poly::rational_from_expr(&ar_u, limits).ok()?;
                if d1u != Poly::one() || d2u != Poly::one() {
                    return None;
                }
                let u_p = match a.op {
                    RelOp::Eq | RelOp::Ge | RelOp::Gt => n1u.sub(&n2u, limits).ok()?,
                    RelOp::Le | RelOp::Lt => n2u.sub(&n1u, limits).ok()?,
                    RelOp::Ne => return None,
                };
                let diff = u_p.sub(&orig_p, limits).ok()?;
                let (ideal_terms, rem) = reduce_mod_all_eqs(
                    &diff,
                    &problem.variables,
                    u_vars,
                    &u_eq_steps,
                    &extra_rad_eqs,
                    limits,
                )?;
                if !rem.is_zero() {
                    return None;
                }
                let mapped = builder.push_step(L0Rule::PolyIdentity {
                    target: u_p.to_expr(),
                    base: Some(orig_step),
                    ideal_terms,
                });
                assump_steps.push(mapped);
            }
            SqrtAssumpBackMap::DiffSplit(orig_i, hi, lo) => {
                // `Assume(orig_i)` is `v_hi - v_lo >= 0`; derive `u_hi^2 - u_lo^2 >= 0` mod `u_eq`,
                // then `DivPosFactor` by `u_hi + u_lo > 0` -> `u_hi - u_lo >= 0`!
                let orig_step = builder.push_step(L0Rule::Assume(*orig_i));
                let sum_pos =
                    builder.push_step(L0Rule::AddNonNeg(u_pos_steps[*hi], u_pos_steps[*lo]));
                let u_sq_diff = Poly::var(&u_vars[*hi])
                    .pow(2, limits)
                    .ok()?
                    .sub(&Poly::var(&u_vars[*lo]).pow(2, limits).ok()?, limits)
                    .ok()?;
                let sq_step = builder.push_step(L0Rule::PolyIdentity {
                    target: u_sq_diff.to_expr(),
                    base: Some(orig_step),
                    ideal_terms: vec![
                        (Expr::int(1), u_eq_steps[*hi]),
                        (Expr::int(-1), u_eq_steps[*lo]),
                    ],
                });
                let u_diff = Poly::var(&u_vars[*hi])
                    .sub(&Poly::var(&u_vars[*lo]), limits)
                    .ok()?;
                let diff_step = builder.push_step(L0Rule::DivPosFactor {
                    product_step: sq_step,
                    pos_factor_step: sum_pos,
                    quotient: u_diff.to_expr(),
                });
                assump_steps.push(diff_step);
            }
        }
    }

    // Splice `sub_cert.steps` verbatim (variables are already `u_vars = __sq{i}`!), remapping `Assume(j)`!
    let mut step_remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let new_id = match rule {
            L0Rule::Assume(j) => *assump_steps.get(*j)?,
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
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
                target: target.clone(),
                base: base.map(|b| step_remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), step_remap[*id]))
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
                quotient: quotient.clone(),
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
    let sub_concl = step_remap[sub_cert.conclusion];

    // Link `sub_prob`'s cleared goal polynomial to `problem`'s cleared goal polynomial modulo `u_i^2 - v_i = 0` & `extra_rad_eqs`!
    let (snl, sdl) = Poly::rational_from_expr(&sub_prob.goal.lhs, limits).ok()?;
    let (snr, sdr) = Poly::rational_from_expr(&sub_prob.goal.rhs, limits).ok()?;
    let sub_raw = snl
        .mul(&sdr, limits)
        .ok()?
        .sub(&snr.mul(&sdl, limits).ok()?, limits)
        .ok()?;
    let sub_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => sub_raw,
        RelOp::Le | RelOp::Lt => sub_raw.neg(),
        _ => return None,
    };

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
        return None;
    }
    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    let goal_raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => goal_raw,
        RelOp::Le | RelOp::Lt => goal_raw.neg(),
        _ => return None,
    };

    // If `sub_prob` has extra denominator factors (e.g., `sqrt(a/b)` -> `u0/u1` has denom `u1`, whereas `r_var` has denom `1`),
    // multiply `goal_target` by `d_sub = sdl * sdr` (or divide `sub_concl` by `d_sub / d_goal`)!
    let d_sub = sdl.mul(&sdr, limits).ok()?;
    let d_goal = gdl.mul(&gdr, limits).ok()?;
    let diff = goal_target.sub(&sub_target, limits).ok()?;
    let concl = if let Some((ideal_terms, rem)) = reduce_mod_all_eqs(
        &diff,
        &problem.variables,
        u_vars,
        &u_eq_steps,
        &extra_rad_eqs,
        limits,
    ) && rem.is_zero()
    {
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(sub_concl),
            ideal_terms,
        })
    } else if d_sub != d_goal {
        // General case: `d_sub * goal_target == d_goal * sub_target` modulo ideal!
        let d_sub_pos = builder.prove_pos(&d_sub.to_expr())?;
        let d_goal_pos = builder.prove_pos(&d_goal.to_expr())?;
        let scaled_sub = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
            builder.push_step(L0Rule::MulPos(sub_concl, d_goal_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(sub_concl, d_goal_pos))
        };
        let lhs_p = d_sub.mul(&goal_target, limits).ok()?;
        let rhs_p = d_goal.mul(&sub_target, limits).ok()?;
        let gap = lhs_p.sub(&rhs_p, limits).ok()?;
        let (ideal_terms, rem) = reduce_mod_all_eqs(
            &gap,
            &problem.variables,
            u_vars,
            &u_eq_steps,
            &extra_rad_eqs,
            limits,
        )?;
        if !rem.is_zero() {
            return None;
        }
        let prod_step = builder.push_step(L0Rule::PolyIdentity {
            target: lhs_p.to_expr(),
            base: Some(scaled_sub),
            ideal_terms,
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: d_sub_pos,
            quotient: goal_target.to_expr(),
        })
    } else {
        return None;
    };

    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Reduce `poly` modulo `u_i^2 - v_i = 0` (replacing `u_i^2 -> v_i`), returning `(quotients, remainder)`.
fn reduce_mod_u_sq_eqs(
    poly: &Poly,
    vars: &[String],
    u_vars: &[String],
    limits: PolyLimits,
) -> Option<(Vec<Poly>, Poly)> {
    let n = vars.len();
    let mut rem = poly.clone();
    let mut quots = vec![Poly::zero(); n];
    for i in 0..n {
        let eq_i = Poly::var(&u_vars[i])
            .pow(2, limits)
            .ok()?
            .sub(&Poly::var(&vars[i]), limits)
            .ok()?;
        for _ in 0..12 {
            let mut q_step = Poly::zero();
            for (m, c) in rem.terms() {
                let eu = m.powers().get(&u_vars[i]).copied().unwrap_or(0);
                if eu >= 2 {
                    let mut rest = Poly::constant(c.clone());
                    for (v, &e) in m.powers() {
                        let ne = if v == &u_vars[i] { e - 2 } else { e };
                        if ne > 0 {
                            rest = rest.mul(&Poly::var(v).pow(ne, limits).ok()?, limits).ok()?;
                        }
                    }
                    q_step = q_step.add(&rest, limits).ok()?;
                }
            }
            if q_step.is_zero() {
                break;
            }
            quots[i] = quots[i].add(&q_step, limits).ok()?;
            rem = rem.sub(&q_step.mul(&eq_i, limits).ok()?, limits).ok()?;
        }
    }
    Some((quots, rem))
}

/// Reduce `poly` modulo `extra_rad_eqs` (eliminating `r_var` linear terms) and then `u_i^2 - v_i = 0`.
fn reduce_mod_all_eqs(
    poly: &Poly,
    vars: &[String],
    u_vars: &[String],
    u_eq_steps: &[usize],
    extra_rad_eqs: &[(String, Poly, usize)],
    limits: PolyLimits,
) -> Option<(Vec<(Expr, usize)>, Poly)> {
    let mut rem = poly.clone();
    let mut ideal: Vec<(Expr, usize)> = Vec::new();
    // First eliminate each `r_var` using `diff_p = du * r_var - nu` (when `du == 1` or divides cleanly).
    for (r_var, diff_p, eq_step) in extra_rad_eqs {
        // Extract coefficient of `r_var` in `diff_p` (which is `du`, a monomial in `u_vars`).
        let mut du_poly = Poly::zero();
        for (m, c) in diff_p.terms() {
            if m.powers().get(r_var).copied().unwrap_or(0) == 1 {
                let mut rest = Poly::constant(c.clone());
                for (v, &e) in m.powers() {
                    if v != r_var {
                        rest = rest.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                    }
                }
                du_poly = du_poly.add(&rest, limits).ok()?;
            }
        }
        if du_poly.num_terms() != 1 {
            continue;
        }
        let (du_m, du_c) = du_poly.terms().iter().next()?;
        let mut q_total = Poly::zero();
        for _ in 0..8 {
            let mut q_step = Poly::zero();
            for (m, c) in rem.terms() {
                let er = m.powers().get(r_var).copied().unwrap_or(0);
                if er >= 1 {
                    // Check if `du_m` divides `m / r_var`.
                    let mut ok_div = true;
                    let mut rest = Poly::constant(c / du_c);
                    for (dv, &de) in du_m.powers() {
                        if m.powers().get(dv).copied().unwrap_or(0) < de {
                            ok_div = false;
                            break;
                        }
                    }
                    if !ok_div {
                        continue;
                    }
                    for (v, &e) in m.powers() {
                        let sub_e = if v == r_var {
                            1
                        } else {
                            du_m.powers().get(v).copied().unwrap_or(0)
                        };
                        let ne = e - sub_e;
                        if ne > 0 {
                            rest = rest.mul(&Poly::var(v).pow(ne, limits).ok()?, limits).ok()?;
                        }
                    }
                    q_step = q_step.add(&rest, limits).ok()?;
                }
            }
            if q_step.is_zero() {
                break;
            }
            q_total = q_total.add(&q_step, limits).ok()?;
            rem = rem.sub(&q_step.mul(diff_p, limits).ok()?, limits).ok()?;
        }
        if !q_total.is_zero() {
            ideal.push((q_total.to_expr(), *eq_step));
        }
    }

    let (qs, final_rem) = reduce_mod_u_sq_eqs(&rem, vars, u_vars, limits)?;
    for (i, q) in qs.into_iter().enumerate() {
        if !q.is_zero() {
            ideal.push((q.to_expr(), u_eq_steps[i]));
        }
    }
    Some((ideal, final_rem))
}

/// Pure-L0 Multi-Step General Reciprocal Substitution (`v_i = 1 / u_i`, `u_i > 0`):
/// Converts reciprocal-sum constraints (`1/a + 1/b + ... = K`, `ab+bc+ca = K*abc`, `a+b+c = abc`)
/// into linear sum constraints (`u_1 + u_2 + ... = K`) or `e_2 = 1`, invokes the full `strategy`
/// recursively (unlocking Tangent, Auto-Homog, Titu, SOS!), and back-substitutes `u_i = 1/v_i`
/// cleared by `prod v_i^{d_i} > 0` in 100% pure L0!
fn prove_via_general_recip_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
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
    if !(3..=4).contains(&n) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    // Trigger ONLY when an equality assumption simplifies under `v_i = 1 / u_i`:
    // specifically `1/v_1 + ... + 1/v_n = K`, or `sum v_i = prod v_i`, or `e_{n-1} = K * prod v_i`!
    let mut prod_v = Poly::one();
    let mut sum_v = Poly::zero();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
        sum_v = sum_v.add(&Poly::var(v), limits).ok()?;
    }
    let mut e_nm1 = Poly::zero();
    for i in 0..n {
        let mut t = Poly::one();
        for (j, vj) in problem.variables.iter().enumerate() {
            if i != j {
                t = t.mul(&Poly::var(vj), limits).ok()?;
            }
        }
        e_nm1 = e_nm1.add(&t, limits).ok()?;
    }

    let mut has_recip_trigger = false;
    for a in &problem.assumptions {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok((n1, d1)), Ok((n2, d2))) = (
            Poly::rational_from_expr(&a.lhs, limits),
            Poly::rational_from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(diff) = n1
            .mul(&d2, limits)
            .and_then(|x| n2.mul(&d1, limits).and_then(|y| x.sub(&y, limits)))
        else {
            continue;
        };
        // Check `sum_v - prod_v == 0` (`a+b+c = abc`) or `e_{n-1} - K * prod_v == 0` (`1/a+1/b+1/c = K`)!
        if diff == sum_v.sub(&prod_v, limits).ok()? || diff == prod_v.sub(&sum_v, limits).ok()? {
            has_recip_trigger = true;
            break;
        }
        if let Some((m0, c0)) = e_nm1.terms().iter().next()
            && let Some(dc) = diff.terms().get(m0)
            && !c0.is_zero()
        {
            let scale = dc / c0;
            if let Ok(rem) = diff.sub(&e_nm1.scale(&scale), limits)
                && rem.num_terms() == 1
                && let Some((mp, _)) = rem.terms().iter().next()
                && prod_v.terms().contains_key(mp)
            {
                has_recip_trigger = true;
                break;
            }
        }
    }
    if !has_recip_trigger {
        return None;
    }

    // Substitute `v_i -> 1 / u_i`!
    let u_vars: Vec<String> = (0..n).map(|i| format!("__rc{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    let mut back_sub: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        fwd_sub.insert(
            v.clone(),
            Expr::mk_div(Expr::int(1), Expr::Var(u_vars[i].clone())),
        );
        back_sub.insert(
            u_vars[i].clone(),
            Expr::mk_div(Expr::int(1), Expr::Var(v.clone())),
        );
    }

    let mut new_assumps: Vec<Relation> = Vec::new();
    let mut orig_assump_map: Vec<Option<usize>> = Vec::new();
    for u in &u_vars {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        orig_assump_map.push(None);
    }
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && fwd_sub.contains_key(v)
        {
            continue;
        }
        // Clear denominators of substituted assumption cleanly into polynomial form!
        let al = a.lhs.substitute(&fwd_sub);
        let ar = a.rhs.substitute(&fwd_sub);
        let (Ok((n1, d1)), Ok((n2, d2))) = (
            Poly::rational_from_expr(&al, limits),
            Poly::rational_from_expr(&ar, limits),
        ) else {
            return None;
        };
        let Ok(lhs_c) = n1.mul(&d2, limits) else {
            return None;
        };
        let Ok(rhs_c) = n2.mul(&d1, limits) else {
            return None;
        };
        // Strip common monomial GCD of `lhs_c` and `rhs_c` in `u_vars` (so `u0*u1*u2*(u0+u1+u2 - 1) = 0` becomes `u0+u1+u2 = 1`!)
        let (lhs_s, rhs_s) = strip_common_monom_pair(&lhs_c, &rhs_c, &u_vars, limits);
        new_assumps.push(Relation {
            lhs: lhs_s.to_expr(),
            op: a.op,
            rhs: rhs_s.to_expr(),
        });
        orig_assump_map.push(Some(orig_i));
    }

    let simplify_rat_expr = |e: &Expr| -> Expr {
        let Ok((np, dp)) = Poly::rational_from_expr(e, limits) else {
            return e.clone();
        };
        let (ns, ds) = strip_common_monom_pair(&np, &dp, &u_vars, limits);
        if ds == Poly::one() {
            ns.to_expr()
        } else {
            Expr::mk_div(ns.to_expr(), ds.to_expr())
        }
    };
    let simplify_rat_sum = |e: &Expr| -> Expr {
        fn flat(x: &Expr, out: &mut Vec<Expr>) {
            if let Expr::Add(a, b) = x {
                flat(a, out);
                flat(b, out);
            } else {
                out.push(x.clone());
            }
        }
        let mut terms = Vec::new();
        flat(e, &mut terms);
        terms
            .into_iter()
            .map(|t| simplify_rat_expr(&t))
            .reduce(Expr::mk_add)
            .unwrap_or_else(|| e.clone())
    };

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: simplify_rat_sum(&problem.goal.lhs.substitute(&fwd_sub)),
            op: problem.goal.op,
            rhs: simplify_rat_sum(&problem.goal.rhs.substitute(&fwd_sub)),
        },
    };

    let SolveOutcome::Proved(sub_cert) = strategy.solve(&sub_prob, sub_config) else {
        return None;
    };
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    // Back-substitute `u_i -> 1 / v_i` into a 100% pure-L0 polynomial proof by clearing every
    // step's polynomial with `M_k = prod_i v_i^{d_i}`!
    replay_recip_cert_in_l0(
        problem,
        &sub_prob,
        &sub_cert,
        &u_vars,
        &orig_assump_map,
        &var_pos,
        limits,
    )
}

fn strip_common_monom_pair(
    a: &Poly,
    b: &Poly,
    vars: &[String],
    limits: PolyLimits,
) -> (Poly, Poly) {
    let mut min_e: BTreeMap<String, u32> = BTreeMap::new();
    for v in vars {
        let mut me = u32::MAX;
        for m in a.terms().keys().chain(b.terms().keys()) {
            me = me.min(m.powers().get(v).copied().unwrap_or(0));
        }
        if me > 0 && me < u32::MAX {
            min_e.insert(v.clone(), me);
        }
    }
    if min_e.is_empty() {
        return (a.clone(), b.clone());
    }
    let strip = |p: &Poly| -> Option<Poly> {
        let mut out = Poly::zero();
        for (m, c) in p.terms() {
            let mut t = Poly::constant(c.clone());
            for (v, &e) in m.powers() {
                let ne = e - min_e.get(v).copied().unwrap_or(0);
                if ne > 0 {
                    t = t.mul(&Poly::var(v).pow(ne, limits).ok()?, limits).ok()?;
                }
            }
            out = out.add(&t, limits).ok()?;
        }
        Some(out)
    };
    match (strip(a), strip(b)) {
        (Some(sa), Some(sb)) => (sa, sb),
        _ => (a.clone(), b.clone()),
    }
}

/// Replay a rational-free polynomial `sub_cert` in `u_vars` under `u_i = 1 / v_i` into a 100% pure-L0
/// `ProofCert` on `problem` by clearing denominators with positive monomials `prod v_i^{e_i} > 0`!
fn replay_recip_cert_in_l0(
    problem: &Problem,
    sub_prob: &Problem,
    sub_cert: &ProofCert,
    u_vars: &[String],
    orig_assump_map: &[Option<usize>],
    var_pos: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let split_p = Poly::from_expr(&cs.split_expr, limits).ok()?;
        let mut max_e = vec![0u32; n];
        for m in split_p.terms().keys() {
            for (i, u) in u_vars.iter().enumerate() {
                let e = m.powers().get(u).copied().unwrap_or(0);
                if e > max_e[i] {
                    max_e[i] = e;
                }
            }
        }
        let mut mapped_split_poly = Poly::zero();
        for (m, c) in split_p.terms() {
            let mut t = Poly::constant(c.clone());
            for (i, u) in u_vars.iter().enumerate() {
                let deg = max_e[i] - m.powers().get(u).copied().unwrap_or(0);
                if deg > 0 {
                    t = t
                        .mul(
                            &Poly::var(&problem.variables[i]).pow(deg, limits).ok()?,
                            limits,
                        )
                        .ok()?;
                }
            }
            mapped_split_poly = mapped_split_poly.add(&t, limits).ok()?;
        }
        let mapped_split_expr = mapped_split_poly.to_expr();
        let new_orig_idx = problem.assumptions.len();
        let mut next_map = orig_assump_map.to_vec();
        next_map.push(Some(new_orig_idx));

        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: mapped_split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut nonneg_sub = sub_prob.clone();
        nonneg_sub.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_recip_cert_in_l0(
            &nonneg_prob,
            &nonneg_sub,
            &cs.nonneg_branch,
            u_vars,
            &next_map,
            var_pos,
            limits,
        )?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut nonpos_sub = sub_prob.clone();
        nonpos_sub.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_recip_cert_in_l0(
            &nonpos_prob,
            &nonpos_sub,
            &cs.nonpos_branch,
            u_vars,
            &next_map,
            var_pos,
            limits,
        )?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split_expr,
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
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Helper: build positive monomial `prod v_i^{exps[i]}` and its `Gt` step in `builder`.
    let build_monom_pos = |exps: &[u32], b: &mut CertBuilder| -> Option<(Poly, usize)> {
        let mut p = Poly::one();
        let mut s: Option<usize> = None;
        for (i, &e) in exps.iter().enumerate() {
            if e > 0 {
                p = p
                    .mul(
                        &Poly::var(&problem.variables[i]).pow(e, limits).ok()?,
                        limits,
                    )
                    .ok()?;
                for _ in 0..e {
                    s = Some(match s {
                        None => var_pos[i],
                        Some(prev) => b.push_step(L0Rule::MulPos(prev, var_pos[i])),
                    });
                }
            }
        }
        let step = match s {
            Some(id) => id,
            None => b.push_step(L0Rule::ConstPos(BigRational::one())),
        };
        Some((p, step))
    };

    // Helper: convert `P(u)` -> `(Q(v), exps)` such that `Q(v) = prod(v_i^{exps[i]}) * P(1/v)`.
    let clear_u_poly = |p_u: &Poly| -> Option<(Poly, Vec<u32>)> {
        let mut exps = vec![0u32; n];
        for m in p_u.terms().keys() {
            for (i, u) in u_vars.iter().enumerate() {
                let e = m.powers().get(u).copied().unwrap_or(0);
                if e > exps[i] {
                    exps[i] = e;
                }
            }
        }
        let mut q_v = Poly::zero();
        for (m, c) in p_u.terms() {
            let mut t = Poly::constant(c.clone());
            for (i, u) in u_vars.iter().enumerate() {
                let eu = m.powers().get(u).copied().unwrap_or(0);
                let ev = exps[i] - eu;
                if ev > 0 {
                    t = t
                        .mul(
                            &Poly::var(&problem.variables[i]).pow(ev, limits).ok()?,
                            limits,
                        )
                        .ok()?;
                }
            }
            q_v = q_v.add(&t, limits).ok()?;
        }
        Some((q_v, exps))
    };

    // Scale a step `(step_id, cur_exps)` up to `target_exps` (elementwise `>= cur_exps`).
    let scale_step_to = |step_id: usize,
                         cur_exps: &[u32],
                         target_exps: &[u32],
                         is_strict_or_eq: bool,
                         b: &mut CertBuilder|
     -> Option<usize> {
        let diff: Vec<u32> = (0..n).map(|i| target_exps[i] - cur_exps[i]).collect();
        if diff.iter().all(|&d| d == 0) {
            return Some(step_id);
        }
        let (_, m_pos) = build_monom_pos(&diff, b)?;
        if is_strict_or_eq {
            Some(b.push_step(L0Rule::MulPos(step_id, m_pos)))
        } else {
            Some(b.push_step(L0Rule::MulNonNeg(step_id, m_pos)))
        }
    };

    // Track for each step in `sub_cert`: `(new_step_id, q_v, exps, is_eq, is_strict)`.
    let mut mapped: Vec<(usize, Poly, Vec<u32>, bool, bool)> =
        Vec::with_capacity(sub_cert.steps.len());

    for rule in &sub_cert.steps {
        let entry = match rule {
            L0Rule::Assume(j) => {
                if *j < n {
                    // `u_j > 0` => `1 / v_j > 0` => `1 > 0` with `exps[j] = 1`!
                    let one_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
                    let mut exps = vec![0u32; n];
                    exps[*j] = 1;
                    (one_s, Poly::one(), exps, false, true)
                } else {
                    let orig_i = (*orig_assump_map.get(*j)?)?;
                    let sub_a = &sub_prob.assumptions[*j];
                    let (n1s, d1s) = Poly::rational_from_expr(&sub_a.lhs, limits).ok()?;
                    let (n2s, d2s) = Poly::rational_from_expr(&sub_a.rhs, limits).ok()?;
                    if d1s != Poly::one() || d2s != Poly::one() {
                        return None;
                    }
                    let sub_p = match sub_a.op {
                        RelOp::Eq | RelOp::Ge | RelOp::Gt => n1s.sub(&n2s, limits).ok()?,
                        RelOp::Le | RelOp::Lt => n2s.sub(&n1s, limits).ok()?,
                        RelOp::Ne => return None,
                    };
                    let (q_v, exps) = clear_u_poly(&sub_p)?;
                    // Link `q_v` to `Assume(orig_i)` (exact polynomial multiple by a positive monomial!).
                    let orig_step = builder.push_step(L0Rule::Assume(orig_i));
                    let orig_a = &problem.assumptions[orig_i];
                    let (n1o, d1o) = Poly::rational_from_expr(&orig_a.lhs, limits).ok()?;
                    let (n2o, d2o) = Poly::rational_from_expr(&orig_a.rhs, limits).ok()?;
                    let raw_o = n1o
                        .mul(&d2o, limits)
                        .ok()?
                        .sub(&n2o.mul(&d1o, limits).ok()?, limits)
                        .ok()?;
                    let orig_p = match orig_a.op {
                        RelOp::Eq | RelOp::Ge | RelOp::Gt => raw_o,
                        RelOp::Le | RelOp::Lt => raw_o.neg(),
                        RelOp::Ne => return None,
                    };
                    let is_eq = orig_a.op == RelOp::Eq;
                    let is_strict = matches!(orig_a.op, RelOp::Gt | RelOp::Lt);
                    let final_s = if q_v == orig_p {
                        orig_step
                    } else if is_eq && q_v == orig_p.neg() {
                        builder.push_step(L0Rule::PolyIdentity {
                            target: q_v.to_expr(),
                            base: None,
                            ideal_terms: vec![(Expr::int(-1), orig_step)],
                        })
                    } else {
                        return None;
                    };
                    (final_s, q_v, exps, is_eq, is_strict)
                }
            }
            L0Rule::ConstPos(c) => {
                let s = builder.push_step(L0Rule::ConstPos(c.clone()));
                (s, Poly::constant(c.clone()), vec![0; n], false, true)
            }
            L0Rule::ConstZero => {
                let s = builder.push_step(L0Rule::ConstZero);
                (s, Poly::zero(), vec![0; n], true, false)
            }
            L0Rule::SquareNonNeg(e) => {
                let p_u = Poly::from_expr(e, limits).ok()?;
                let (q_v, e1) = clear_u_poly(&p_u)?;
                let e2: Vec<u32> = e1.iter().map(|x| x * 2).collect();
                let s = builder.push_step(L0Rule::SquareNonNeg(q_v.to_expr()));
                (s, q_v.pow(2, limits).ok()?, e2, false, false)
            }
            L0Rule::AddNonNeg(a, b) => {
                let (sa, qa, ea, _, sta) = mapped[*a].clone();
                let (sb, qb, eb, _, stb) = mapped[*b].clone();
                let emax: Vec<u32> = (0..n).map(|i| ea[i].max(eb[i])).collect();
                let sa2 = scale_step_to(sa, &ea, &emax, sta, &mut builder)?;
                let sb2 = scale_step_to(sb, &eb, &emax, stb, &mut builder)?;
                let (ma, _) = build_monom_pos(
                    &(0..n).map(|i| emax[i] - ea[i]).collect::<Vec<_>>(),
                    &mut builder,
                )?;
                let (mb, _) = build_monom_pos(
                    &(0..n).map(|i| emax[i] - eb[i]).collect::<Vec<_>>(),
                    &mut builder,
                )?;
                let q_sum = qa
                    .mul(&ma, limits)
                    .ok()?
                    .add(&qb.mul(&mb, limits).ok()?, limits)
                    .ok()?;
                let s = builder.push_step(L0Rule::AddNonNeg(sa2, sb2));
                (s, q_sum, emax, false, sta || stb)
            }
            L0Rule::MulNonNeg(a, b) => {
                let (sa, qa, ea, _, _) = mapped[*a].clone();
                let (sb, qb, eb, _, _) = mapped[*b].clone();
                let esum: Vec<u32> = (0..n).map(|i| ea[i] + eb[i]).collect();
                let s = builder.push_step(L0Rule::MulNonNeg(sa, sb));
                (s, qa.mul(&qb, limits).ok()?, esum, false, false)
            }
            L0Rule::MulPos(a, b) => {
                let (sa, qa, ea, _, _) = mapped[*a].clone();
                let (sb, qb, eb, _, _) = mapped[*b].clone();
                let esum: Vec<u32> = (0..n).map(|i| ea[i] + eb[i]).collect();
                let s = builder.push_step(L0Rule::MulPos(sa, sb));
                (s, qa.mul(&qb, limits).ok()?, esum, false, true)
            }
            L0Rule::WeakenGtToGe(a) => {
                let (sa, qa, ea, _, _) = mapped[*a].clone();
                let s = builder.push_step(L0Rule::WeakenGtToGe(sa));
                (s, qa, ea, false, false)
            }
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => {
                let t_u = Poly::from_expr(target, limits).ok()?;
                let (qt0, et0) = clear_u_poly(&t_u)?;
                let mut emax = et0.clone();
                if let Some(b_id) = base {
                    for i in 0..n {
                        emax[i] = emax[i].max(mapped[*b_id].2[i]);
                    }
                }
                let mut cleared_ideals: Vec<(Poly, Vec<u32>, usize)> =
                    Vec::with_capacity(ideal_terms.len());
                for (h_e, eq_id) in ideal_terms {
                    let h_u = Poly::from_expr(h_e, limits).ok()?;
                    let (qh, eh) = clear_u_poly(&h_u)?;
                    let e_tot: Vec<u32> = (0..n).map(|i| eh[i] + mapped[*eq_id].2[i]).collect();
                    for i in 0..n {
                        emax[i] = emax[i].max(e_tot[i]);
                    }
                    cleared_ideals.push((qh, e_tot, *eq_id));
                }
                // Re-scale `qt0` to `emax`!
                let diff_t: Vec<u32> = (0..n).map(|i| emax[i] - et0[i]).collect();
                let (mt, _) = build_monom_pos(&diff_t, &mut builder)?;
                let q_t = qt0.mul(&mt, limits).ok()?;

                let (mapped_base, is_eq, is_strict) = if let Some(b_id) = base {
                    let (sb, _, eb, beq, bstr) = mapped[*b_id].clone();
                    let sb2 = if beq {
                        // Scale equality via `PolyIdentity`!
                        let diff_b: Vec<u32> = (0..n).map(|i| emax[i] - eb[i]).collect();
                        let (mb, _) = build_monom_pos(&diff_b, &mut builder)?;
                        builder.push_step(L0Rule::PolyIdentity {
                            target: mapped[*b_id].1.mul(&mb, limits).ok()?.to_expr(),
                            base: None,
                            ideal_terms: vec![(mb.to_expr(), sb)],
                        })
                    } else {
                        scale_step_to(sb, &eb, &emax, bstr, &mut builder)?
                    };
                    (Some(sb2), beq, bstr)
                } else {
                    (None, true, false)
                };

                let mut new_ideals: Vec<(Expr, usize)> = Vec::with_capacity(cleared_ideals.len());
                for (qh, e_tot, eq_id) in cleared_ideals {
                    let diff_h: Vec<u32> = (0..n).map(|i| emax[i] - e_tot[i]).collect();
                    let (mh, _) = build_monom_pos(&diff_h, &mut builder)?;
                    let h_scaled = qh.mul(&mh, limits).ok()?;
                    new_ideals.push((h_scaled.to_expr(), mapped[eq_id].0));
                }
                let s = builder.push_step(L0Rule::PolyIdentity {
                    target: q_t.to_expr(),
                    base: mapped_base,
                    ideal_terms: new_ideals,
                });
                (s, q_t, emax, is_eq, is_strict)
            }
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => {
                let (sp, _, ep, peq, pstr) = mapped[*product_step].clone();
                let (sm, _, em, _, _) = mapped[*pos_factor_step].clone();
                let q_u = Poly::from_expr(quotient, limits).ok()?;
                let (qq, eq) = clear_u_poly(&q_u)?;
                let mut e_prod = vec![0u32; n];
                for i in 0..n {
                    e_prod[i] = ep[i].max(em[i] + eq[i]);
                }
                let sp2 = scale_step_to(sp, &ep, &e_prod, pstr, &mut builder)?;
                let eq_adj: Vec<u32> = (0..n).map(|i| e_prod[i] - em[i]).collect();
                let diff_q: Vec<u32> = (0..n).map(|i| eq_adj[i] - eq[i]).collect();
                let (mq, _) = build_monom_pos(&diff_q, &mut builder)?;
                let qq_adj = qq.mul(&mq, limits).ok()?;
                let s = builder.push_step(L0Rule::DivPosFactor {
                    product_step: sp2,
                    pos_factor_step: sm,
                    quotient: qq_adj.to_expr(),
                });
                (s, qq_adj, eq_adj, peq, pstr)
            }
            _ => return None,
        };
        mapped.push(entry);
    }

    let (concl_s, concl_q, _, _, _) = mapped[sub_cert.conclusion].clone();
    // Match `goal_target` of `problem`: `concl_q == m_extra * goal_target` for a positive monomial `m_extra`!
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_goal = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_goal,
        RelOp::Le | RelOp::Lt => raw_goal.neg(),
        _ => return None,
    };

    let final_concl = if concl_q == goal_target {
        concl_s
    } else {
        // Compute exact monomial factor `concl_q / goal_target`!
        let (m1, c1) = concl_q.terms().iter().next()?;
        let (m2, c2) = goal_target.terms().iter().next()?;
        if c2.is_zero() {
            return None;
        }
        let ratio = c1 / c2;
        if !ratio.is_positive() {
            return None;
        }
        let mut exps = vec![0u32; n];
        for (i, v) in problem.variables.iter().enumerate() {
            let e1 = m1.powers().get(v).copied().unwrap_or(0);
            let e2 = m2.powers().get(v).copied().unwrap_or(0);
            if e1 < e2 {
                return None;
            }
            exps[i] = e1 - e2;
        }
        let (m_poly, m_pos) = build_monom_pos(&exps, &mut builder)?;
        let full_factor = m_poly.scale(&ratio);
        if full_factor.mul(&goal_target, limits).ok()? != concl_q {
            return None;
        }
        let factor_pos = if ratio.is_one() {
            m_pos
        } else {
            let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
            builder.push_step(L0Rule::MulPos(r_pos, m_pos))
        };
        builder.push_step(L0Rule::DivPosFactor {
            product_step: concl_s,
            pos_factor_step: factor_pos,
            quotient: goal_target.to_expr(),
        })
    };

    let cert = builder.finish(final_concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Extract monomial cube roots `(a*b*c)^(1/3) -> u_a*u_b*u_c`, `a^(1/3) -> u_a`, `v_i -> u_i^3`.
fn rewrite_expr_cbrt_vars(e: &Expr, var_to_u: &BTreeMap<String, String>) -> Expr {
    match e {
        Expr::Num(_) => e.clone(),
        Expr::Var(v) => {
            if let Some(u) = var_to_u.get(v) {
                Expr::mk_pow(Expr::Var(u.clone()), Expr::int(3))
            } else {
                e.clone()
            }
        }
        Expr::Neg(a) => Expr::mk_neg(rewrite_expr_cbrt_vars(a, var_to_u)),
        Expr::Add(a, b) => Expr::mk_add(
            rewrite_expr_cbrt_vars(a, var_to_u),
            rewrite_expr_cbrt_vars(b, var_to_u),
        ),
        Expr::Sub(a, b) => Expr::mk_sub(
            rewrite_expr_cbrt_vars(a, var_to_u),
            rewrite_expr_cbrt_vars(b, var_to_u),
        ),
        Expr::Mul(a, b) => Expr::mk_mul(
            rewrite_expr_cbrt_vars(a, var_to_u),
            rewrite_expr_cbrt_vars(b, var_to_u),
        ),
        Expr::Div(a, b) => Expr::mk_div(
            rewrite_expr_cbrt_vars(a, var_to_u),
            rewrite_expr_cbrt_vars(b, var_to_u),
        ),
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r == BigRational::new(1.into(), 3.into())
                && let Some(u_mon) = simplify_cbrt_monomial(base, var_to_u)
            {
                return u_mon;
            }
            Expr::mk_pow(
                rewrite_expr_cbrt_vars(base, var_to_u),
                rewrite_expr_cbrt_vars(exp, var_to_u),
            )
        }
        Expr::Call(name, args) => Expr::Call(
            name.clone(),
            args.iter()
                .map(|a| rewrite_expr_cbrt_vars(a, var_to_u))
                .collect(),
        ),
    }
}

fn simplify_cbrt_monomial(e: &Expr, var_to_u: &BTreeMap<String, String>) -> Option<Expr> {
    match e {
        Expr::Var(v) => var_to_u.get(v).map(|u| Expr::Var(u.clone())),
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            simplify_cbrt_monomial(a, var_to_u)?,
            simplify_cbrt_monomial(b, var_to_u)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            simplify_cbrt_monomial(a, var_to_u)?,
            simplify_cbrt_monomial(b, var_to_u)?,
        )),
        _ => None,
    }
}

fn collect_cbrt_radicands(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r == BigRational::new(1.into(), 3.into())
            {
                out.push((**base).clone());
                return;
            }
            collect_cbrt_radicands(base, out);
            collect_cbrt_radicands(exp, out);
        }
        Expr::Neg(a) => collect_cbrt_radicands(a, out),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            collect_cbrt_radicands(a, out);
            collect_cbrt_radicands(b, out);
        }
        Expr::Call(_, args) => {
            for a in args {
                collect_cbrt_radicands(a, out);
            }
        }
        Expr::Num(_) | Expr::Var(_) => {}
    }
}

/// Reduce `poly` modulo `u_i^3 - v_i = 0` (`v_i -> u_i^3`) and `extra_rad_eqs`.
fn reduce_mod_cbrt_eqs(
    poly: &Poly,
    orig_vars: &[String],
    u_vars: &[String],
    u_eq_steps: &[usize],
    extra_rad_eqs: &[(String, Poly, usize)],
    limits: PolyLimits,
) -> Option<(Vec<(Expr, usize)>, Poly)> {
    let mut rem = poly.clone();
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
    // 1. Eliminate each `extra_rad` variable `r_var` via `r_var - u_mon = 0`.
    for (r_var, u_mon, eq_step) in extra_rad_eqs {
        let mut q_r = Poly::zero();
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(r_var).copied().unwrap_or(0);
                if e >= 1 {
                    let mut term = Poly::constant(c.clone());
                    for (v, &pw) in m.powers() {
                        let np = if v == r_var { pw - 1 } else { pw };
                        if np > 0 {
                            term = term.mul(&Poly::var(v).pow(np, limits).ok()?, limits).ok()?;
                        }
                    }
                    step_q = step_q.add(&term, limits).ok()?;
                }
            }
            if step_q.is_zero() {
                break;
            }
            q_r = q_r.add(&step_q, limits).ok()?;
            let eq_p = Poly::var(r_var).sub(u_mon, limits).ok()?;
            rem = rem.sub(&step_q.mul(&eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_r.is_zero() {
            ideal_terms.push((q_r.to_expr(), *eq_step));
        }
    }
    // 2. Eliminate each `v_i` via `u_i^3 - v_i = 0` (so `v_i = u_i^3 - (u_i^3 - v_i)`!).
    for (i, v_name) in orig_vars.iter().enumerate() {
        let mut q_v = Poly::zero();
        let eq_p = Poly::var(&u_vars[i])
            .pow(3, limits)
            .ok()?
            .sub(&Poly::var(v_name), limits)
            .ok()?;
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(v_name).copied().unwrap_or(0);
                if e >= 1 {
                    let mut term = Poly::constant(c.clone());
                    for (v, &pw) in m.powers() {
                        let np = if v == v_name { pw - 1 } else { pw };
                        if np > 0 {
                            term = term.mul(&Poly::var(v).pow(np, limits).ok()?, limits).ok()?;
                        }
                    }
                    step_q = step_q.add(&term, limits).ok()?;
                }
            }
            if step_q.is_zero() {
                break;
            }
            // `rem += step_q * (u_i^3 - v_i)` cancels `v_i`!
            q_v = q_v.sub(&step_q, limits).ok()?;
            rem = rem.add(&step_q.mul(&eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_v.is_zero() {
            ideal_terms.push((q_v.to_expr(), u_eq_steps[i]));
        }
    }
    Some((ideal_terms, rem))
}

/// Cube-root variable substitution `v_i = u_i^3` (`u_i > 0`) for problems containing
/// monomial cube roots `(a*b*c)^(1/3)` or `a^(1/3)`, with `CaseSplitCert` lifting!
fn prove_via_cbrt_var_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    let mut cbrt_rads = Vec::new();
    collect_cbrt_radicands(&problem.goal.lhs, &mut cbrt_rads);
    collect_cbrt_radicands(&problem.goal.rhs, &mut cbrt_rads);
    if cbrt_rads.is_empty() {
        return None;
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__cb{i}")).collect();
    let mut var_to_u = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        var_to_u.insert(v.clone(), u_vars[i].clone());
    }

    // Ensure every cube-root radicand is a monomial in `problem.variables`!
    for rad in &cbrt_rads {
        simplify_cbrt_monomial(rad, &var_to_u)?;
    }

    let new_lhs = rewrite_expr_cbrt_vars(&problem.goal.lhs, &var_to_u);
    let new_rhs = rewrite_expr_cbrt_vars(&problem.goal.rhs, &var_to_u);
    if new_lhs.has_radicals() || new_rhs.has_radicals() {
        return None;
    }

    let mut check_b = CertBuilder::new(limits);
    check_b.seed_assumptions(problem);
    for v in &problem.variables {
        check_b.pos_steps.get(&Poly::var(v))?;
    }

    let mut prod_v = Poly::one();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
    }

    let mut new_assumps = Vec::new();
    let mut back_maps: Vec<SqrtAssumpBackMap> = Vec::new();
    for (i, u) in u_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        back_maps.push(SqrtAssumpBackMap::RadNonNeg(i));
    }
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && var_to_u.contains_key(v)
        {
            continue;
        }
        if a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && let (Ok(pl), Ok(pr)) = (
                Poly::from_expr(&a.lhs, limits),
                Poly::from_expr(&a.rhs, limits),
            )
            && let Ok(diff) = pl.sub(&pr, limits)
            && (diff == prod_v.sub(&Poly::one(), limits).ok()?
                || diff == Poly::one().sub(&prod_v, limits).ok()?)
        {
            let prod_u_expr = u_vars
                .iter()
                .map(|u| Expr::Var(u.clone()))
                .reduce(Expr::mk_mul)?;
            new_assumps.push(Relation {
                lhs: prod_u_expr,
                op: RelOp::Eq,
                rhs: Expr::int(1),
            });
            back_maps.push(SqrtAssumpBackMap::ProdOneFromSq(orig_i));
            continue;
        }
        let al = rewrite_expr_cbrt_vars(&a.lhs, &var_to_u);
        let ar = rewrite_expr_cbrt_vars(&a.rhs, &var_to_u);
        if al.has_radicals() || ar.has_radicals() {
            return None;
        }
        new_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        back_maps.push(SqrtAssumpBackMap::OrigAssump(orig_i));
    }

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    let SolveOutcome::Proved(sub_cert) = strategy.solve(&sub_prob, sub_config) else {
        return None;
    };
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_cbrt_var_cert(
        problem, &sub_prob, &sub_cert, &u_vars, &var_to_u, &back_maps, limits,
    )
}

#[allow(clippy::too_many_arguments)]
fn replay_cbrt_var_cert(
    problem: &Problem,
    sub_prob: &Problem,
    sub_cert: &ProofCert,
    u_vars: &[String],
    var_to_u: &BTreeMap<String, String>,
    back_maps: &[SqrtAssumpBackMap],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if let Some(cs) = &sub_cert.case_split {
        let (hi, lo) = match_var_diff(&cs.split_expr, u_vars, limits)?;
        let mapped_split = Expr::mk_sub(
            Expr::Var(problem.variables[hi].clone()),
            Expr::Var(problem.variables[lo].clone()),
        );
        let new_orig_idx = problem.assumptions.len();

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut nn_maps = back_maps.to_vec();
        nn_maps.push(SqrtAssumpBackMap::DiffSplit(new_orig_idx, hi, lo));
        let nonneg_branch = replay_cbrt_var_cert(
            &nn_prob,
            sub_prob,
            &cs.nonneg_branch,
            u_vars,
            var_to_u,
            &nn_maps,
            limits,
        )?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut np_maps = back_maps.to_vec();
        np_maps.push(SqrtAssumpBackMap::DiffSplit(new_orig_idx, lo, hi));
        let nonpos_branch = replay_cbrt_var_cert(
            &np_prob,
            sub_prob,
            &cs.nonpos_branch,
            u_vars,
            var_to_u,
            &np_maps,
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
    let mut var_pos = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    let mut u_pos_steps = Vec::with_capacity(n);
    let mut u_eq_steps = Vec::with_capacity(n);
    for (i, v) in problem.variables.iter().enumerate() {
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: u_vars[i].clone(),
            radicand: Expr::Var(v.clone()),
            nonneg_step: var_pos[i],
            degree: 3,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&u_vars[i]), r_pos);
        builder.nonneg_steps.insert(Poly::var(&u_vars[i]), r_pos);
        u_pos_steps.push(r_pos);
        u_eq_steps.push(r_eq);
    }

    // Lift any compound cube-root radicands (e.g. `(a*b*c)^(1/3)`), proving `r - u_mon == 0`
    // via `DivPosFactor` on `r^2 + r*u_mon + u_mon^2 > 0`!
    let mut extra_rad_eqs: Vec<(String, Poly, usize)> = Vec::new();
    let mut all_rads = Vec::new();
    collect_cbrt_radicands(&problem.goal.lhs, &mut all_rads);
    collect_cbrt_radicands(&problem.goal.rhs, &mut all_rads);
    let mut seen = std::collections::BTreeSet::new();
    let mut extra_cnt = 0usize;
    for rad in all_rads {
        if matches!(&rad, Expr::Var(v) if var_to_u.contains_key(v)) {
            continue;
        }
        if !seen.insert(rad.clone()) {
            continue;
        }
        let rad_p = Poly::from_expr(&rad, limits).ok()?;
        let rad_pos = builder.prove_pos(&rad_p.to_expr())?;
        let r_var = format!("__cr{extra_cnt}");
        extra_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: r_var.clone(),
            radicand: rad.clone(),
            nonneg_step: rad_pos,
            degree: 3,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&r_var), r_pos);
        builder.nonneg_steps.insert(Poly::var(&r_var), r_pos);

        let u_expr = simplify_cbrt_monomial(&rad, var_to_u)?;
        let u_mon = Poly::from_expr(&u_expr, limits).ok()?;
        // `r^3 - u_mon^3 = (r^3 - rad) + (rad - u_mon^3)` where `rad - u_mon^3 == 0 mod (u_i^3 - v_i)`!
        let r_p = Poly::var(&r_var);
        let diff_cube = r_p
            .pow(3, limits)
            .ok()?
            .sub(&u_mon.pow(3, limits).ok()?, limits)
            .ok()?;
        let r3_m_rad = r_p.pow(3, limits).ok()?.sub(&rad_p, limits).ok()?;
        let rem_cube = diff_cube.sub(&r3_m_rad, limits).ok()?;
        let (mut id_terms, rem_after) = reduce_mod_cbrt_eqs(
            &rem_cube,
            &problem.variables,
            u_vars,
            &u_eq_steps,
            &[],
            limits,
        )?;
        if !rem_after.is_zero() {
            return None;
        }
        id_terms.push((Expr::int(1), r_eq));
        let cube_zero = builder.push_step(L0Rule::PolyIdentity {
            target: diff_cube.to_expr(),
            base: None,
            ideal_terms: id_terms,
        });
        let fac = r_p
            .pow(2, limits)
            .ok()?
            .add(&r_p.mul(&u_mon, limits).ok()?, limits)
            .ok()?
            .add(&u_mon.pow(2, limits).ok()?, limits)
            .ok()?;
        let fac_pos = builder.prove_pos(&fac.to_expr())?;
        let r_eq_u = builder.push_step(L0Rule::DivPosFactor {
            product_step: cube_zero,
            pos_factor_step: fac_pos,
            quotient: r_p.sub(&u_mon, limits).ok()?.to_expr(),
        });
        extra_rad_eqs.push((r_var, u_mon, r_eq_u));
    }

    // Build `assump_steps` for `sub_cert`:
    let mut assump_steps = Vec::with_capacity(back_maps.len());
    for bm in back_maps {
        match bm {
            SqrtAssumpBackMap::RadNonNeg(i) => assump_steps.push(u_pos_steps[*i]),
            SqrtAssumpBackMap::ProdOneFromSq(orig_i) => {
                let orig_eq = builder.push_step(L0Rule::Assume(*orig_i));
                let mut prod_u = Poly::one();
                for u in u_vars {
                    prod_u = prod_u.mul(&Poly::var(u), limits).ok()?;
                }
                let prod_u_cube_m1 = prod_u.pow(3, limits).ok()?.sub(&Poly::one(), limits).ok()?;
                let orig_a = &problem.assumptions[*orig_i];
                let orig_p = Poly::from_expr(&orig_a.lhs, limits)
                    .ok()?
                    .sub(&Poly::from_expr(&orig_a.rhs, limits).ok()?, limits)
                    .ok()?;
                let mut prod_v = Poly::one();
                for v in &problem.variables {
                    prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
                }
                let eq_sign = if orig_p == prod_v.sub(&Poly::one(), limits).ok()? {
                    1i64
                } else {
                    -1i64
                };
                let diff_c = prod_u_cube_m1
                    .sub(&prod_v.sub(&Poly::one(), limits).ok()?, limits)
                    .ok()?;
                let (mut id_terms, rem) = reduce_mod_cbrt_eqs(
                    &diff_c,
                    &problem.variables,
                    u_vars,
                    &u_eq_steps,
                    &[],
                    limits,
                )?;
                if !rem.is_zero() {
                    return None;
                }
                id_terms.push((Expr::int(eq_sign), orig_eq));
                let cube_zero = builder.push_step(L0Rule::PolyIdentity {
                    target: prod_u_cube_m1.to_expr(),
                    base: None,
                    ideal_terms: id_terms,
                });
                let fac = prod_u
                    .pow(2, limits)
                    .ok()?
                    .add(&prod_u, limits)
                    .ok()?
                    .add(&Poly::one(), limits)
                    .ok()?;
                let fac_pos = builder.prove_pos(&fac.to_expr())?;
                let eq_u = builder.push_step(L0Rule::DivPosFactor {
                    product_step: cube_zero,
                    pos_factor_step: fac_pos,
                    quotient: prod_u.sub(&Poly::one(), limits).ok()?.to_expr(),
                });
                assump_steps.push(eq_u);
            }
            SqrtAssumpBackMap::OrigAssump(orig_i) => {
                let orig_step = builder.push_step(L0Rule::Assume(*orig_i));
                let a = &problem.assumptions[*orig_i];
                let (n1o, d1o) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
                let (n2o, d2o) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
                if d1o != Poly::one() || d2o != Poly::one() {
                    return None;
                }
                let orig_p = match a.op {
                    RelOp::Eq | RelOp::Ge | RelOp::Gt => n1o.sub(&n2o, limits).ok()?,
                    RelOp::Le | RelOp::Lt => n2o.sub(&n1o, limits).ok()?,
                    RelOp::Ne => return None,
                };
                let al_u = rewrite_expr_cbrt_vars(&a.lhs, var_to_u);
                let ar_u = rewrite_expr_cbrt_vars(&a.rhs, var_to_u);
                let u_p = match a.op {
                    RelOp::Eq | RelOp::Ge | RelOp::Gt => Poly::from_expr(&al_u, limits)
                        .ok()?
                        .sub(&Poly::from_expr(&ar_u, limits).ok()?, limits)
                        .ok()?,
                    RelOp::Le | RelOp::Lt => Poly::from_expr(&ar_u, limits)
                        .ok()?
                        .sub(&Poly::from_expr(&al_u, limits).ok()?, limits)
                        .ok()?,
                    RelOp::Ne => return None,
                };
                let diff = u_p.sub(&orig_p, limits).ok()?;
                let (id_terms, rem) = reduce_mod_cbrt_eqs(
                    &diff,
                    &problem.variables,
                    u_vars,
                    &u_eq_steps,
                    &extra_rad_eqs,
                    limits,
                )?;
                if !rem.is_zero() {
                    return None;
                }
                let mapped = builder.push_step(L0Rule::PolyIdentity {
                    target: u_p.to_expr(),
                    base: Some(orig_step),
                    ideal_terms: id_terms,
                });
                assump_steps.push(mapped);
            }
            SqrtAssumpBackMap::DiffSplit(orig_i, hi, lo) => {
                // `Assume(orig_i)` is `v_hi - v_lo >= 0` -> `u_hi^3 - u_lo^3 >= 0` -> `DivPosFactor` by `u_hi^2 + u_hi*u_lo + u_lo^2 > 0`!
                let orig_step = builder.push_step(L0Rule::Assume(*orig_i));
                let u_hi = Poly::var(&u_vars[*hi]);
                let u_lo = Poly::var(&u_vars[*lo]);
                let u_cube_diff = u_hi
                    .pow(3, limits)
                    .ok()?
                    .sub(&u_lo.pow(3, limits).ok()?, limits)
                    .ok()?;
                let cube_step = builder.push_step(L0Rule::PolyIdentity {
                    target: u_cube_diff.to_expr(),
                    base: Some(orig_step),
                    ideal_terms: vec![
                        (Expr::int(1), u_eq_steps[*hi]),
                        (Expr::int(-1), u_eq_steps[*lo]),
                    ],
                });
                let fac = u_hi
                    .pow(2, limits)
                    .ok()?
                    .add(&u_hi.mul(&u_lo, limits).ok()?, limits)
                    .ok()?
                    .add(&u_lo.pow(2, limits).ok()?, limits)
                    .ok()?;
                let fac_pos = builder.prove_pos(&fac.to_expr())?;
                let diff_step = builder.push_step(L0Rule::DivPosFactor {
                    product_step: cube_step,
                    pos_factor_step: fac_pos,
                    quotient: u_hi.sub(&u_lo, limits).ok()?.to_expr(),
                });
                assump_steps.push(diff_step);
            }
        }
    }

    // Splice `sub_cert.steps` verbatim!
    let mut step_remap = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let new_id = match rule {
            L0Rule::Assume(j) => *assump_steps.get(*j)?,
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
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
                target: target.clone(),
                base: base.map(|b| step_remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), step_remap[*id]))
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
                quotient: quotient.clone(),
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
    let sub_concl = step_remap[sub_cert.conclusion];

    // Link `sub_prob`'s goal polynomial to `problem`'s lifted goal polynomial!
    let (snl, sdl) = Poly::rational_from_expr(&sub_prob.goal.lhs, limits).ok()?;
    let (snr, sdr) = Poly::rational_from_expr(&sub_prob.goal.rhs, limits).ok()?;
    let sub_raw = snl
        .mul(&sdr, limits)
        .ok()?
        .sub(&snr.mul(&sdl, limits).ok()?, limits)
        .ok()?;
    let sub_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => sub_raw,
        RelOp::Le | RelOp::Lt => sub_raw.neg(),
        _ => return None,
    };

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
        return None;
    }
    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    let goal_raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => goal_raw,
        RelOp::Le | RelOp::Lt => goal_raw.neg(),
        _ => return None,
    };

    let diff = goal_target.sub(&sub_target, limits).ok()?;
    let (id_terms, rem) = reduce_mod_cbrt_eqs(
        &diff,
        &problem.variables,
        u_vars,
        &u_eq_steps,
        &extra_rad_eqs,
        limits,
    )?;
    if !rem.is_zero() {
        return None;
    }
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(sub_concl),
        ideal_terms: id_terms,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Linear Inequality Shift:
/// When an assumption has the form `v_k >= E(other_vars)` (e.g., `a >= b + c`),
/// substitutes `v_k = E + __t` with `__t >= 0`, solves the resulting positive-orthant problem
/// via `strategy.solve`, and back-substitutes `__t -> v_k - E` (including `CaseSplitCert`!).
fn prove_via_linear_ineq_shift(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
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
    if problem.variables.len() < 2 || problem.variables.len() > 4 {
        return None;
    }

    // Look for an assumption `v_k >= E` (or `E <= v_k`) where `E` is a non-zero positive linear combination of other vars.
    let mut found: Option<(usize, String, Expr)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (cand_v, cand_e) = match a.op {
            RelOp::Ge | RelOp::Gt => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone())
                } else {
                    continue;
                }
            }
            RelOp::Le | RelOp::Lt => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone())
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if !problem.variables.contains(&cand_v) || cand_e.has_radicals() {
            continue;
        }
        let Ok(ep) = Poly::from_expr(&cand_e, limits) else {
            continue;
        };
        if ep.degree() != 1 || ep.terms().keys().any(|m| m.powers().contains_key(&cand_v)) {
            continue;
        }
        if ep.terms().values().all(Signed::is_positive) {
            found = Some((idx, cand_v, cand_e));
            break;
        }
    }
    let (assump_idx, shift_var, base_expr) = found?;
    let t_var = "__sht".to_string();
    let mut fwd_sub = BTreeMap::new();
    fwd_sub.insert(
        shift_var.clone(),
        Expr::mk_add(base_expr.clone(), Expr::Var(t_var.clone())),
    );
    let mut back_sub = BTreeMap::new();
    back_sub.insert(
        t_var.clone(),
        Expr::mk_sub(Expr::Var(shift_var.clone()), base_expr),
    );

    let new_vars: Vec<String> = problem
        .variables
        .iter()
        .map(|v| {
            if v == &shift_var {
                t_var.clone()
            } else {
                v.clone()
            }
        })
        .collect();
    let mut new_assumps = Vec::new();
    let mut orig_map: Vec<usize> = Vec::new();
    for (i, a) in problem.assumptions.iter().enumerate() {
        if i == assump_idx {
            let op = match a.op {
                RelOp::Ge | RelOp::Le => RelOp::Ge,
                RelOp::Gt | RelOp::Lt => RelOp::Gt,
                _ => return None,
            };
            new_assumps.push(Relation {
                lhs: Expr::Var(t_var.clone()),
                op,
                rhs: Expr::int(0),
            });
            orig_map.push(i);
            continue;
        }
        // Skip bare `shift_var > 0` / `>= 0` (redundant once other vars > 0 and t >= 0).
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && v == &shift_var
            && r.is_zero()
        {
            continue;
        }
        new_assumps.push(Relation {
            lhs: a.lhs.substitute(&fwd_sub),
            op: a.op,
            rhs: a.rhs.substitute(&fwd_sub),
        });
        orig_map.push(i);
    }
    let sub_prob = Problem {
        variables: new_vars,
        assumptions: new_assumps,
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_sub),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_sub),
        },
    };
    let SolveOutcome::Proved(sub_cert) = strategy.solve(&sub_prob, sub_config) else {
        return None;
    };
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_linear_shift_cert(problem, &sub_cert, &back_sub, &orig_map, limits)
}

fn replay_linear_shift_cert(
    problem: &Problem,
    sub_cert: &ProofCert,
    back_sub: &BTreeMap<String, Expr>,
    orig_map: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(back_sub);
        let new_orig_idx = problem.assumptions.len();
        let mut next_map = orig_map.to_vec();
        next_map.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            replay_linear_shift_cert(&nn_prob, &cs.nonneg_branch, back_sub, &next_map, limits)?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            replay_linear_shift_cert(&np_prob, &cs.nonpos_branch, back_sub, &next_map, limits)?;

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
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut remap = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*orig_map.get(*idx)?)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => {
                builder.push_step(L0Rule::SquareNonNeg(e.substitute(back_sub)))
            }
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.substitute(back_sub),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.substitute(back_sub), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.substitute(back_sub),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: remap[*lhs_nonneg],
                rhs_nonneg: remap[*rhs_nonneg],
                sq_diff: remap[*sq_diff],
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let cert = builder.finish(remap[sub_cert.conclusion]);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn flatten_add_ms(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add_ms(a, out);
            flatten_add_ms(b, out);
        }
        other => out.push(other.clone()),
    }
}

/// Pure-L0 Goal Splitting:
/// For `sum_{i=1}^{2m} T_i >= C` (or `<= C`) with `2m in {4, 6, 8}` and constant `C`,
/// splits into `G_1 >= C_1` and `G_2 >= C_2` (where `C_1 = G_1(1,...,1)`, `C_2 = G_2(1,...,1)`,
/// `C_1 + C_2 == C`), proves both subgoals recursively, and combines them with `AddNonNeg`!
fn prove_via_goal_split(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let (sum_side, const_val, is_ge_sum) = match problem.goal.op {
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
    flatten_add_ms(sum_side, &mut terms);
    let k = terms.len();
    if !(4..=12).contains(&k) || !k.is_multiple_of(2) {
        return None;
    }
    let half = k / 2;
    let g1 = terms[..half].iter().cloned().reduce(Expr::mk_add)?;
    let g2 = terms[half..].iter().cloned().reduce(Expr::mk_add)?;

    // Evaluate at `(1, ..., 1)` to get exact rational split `C_1 + C_2 = C`.
    let env1: BTreeMap<String, BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), BigRational::one()))
        .collect();
    let c1 = g1.eval_rational(&env1).ok()?;
    let c2 = g2.eval_rational(&env1).ok()?;
    if &c1 + &c2 != const_val {
        return None;
    }

    let op = if is_ge_sum { RelOp::Ge } else { RelOp::Le };
    let p1 = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: g1.clone(),
            op,
            rhs: Expr::Num(c1.clone()),
        },
    };
    let p2 = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: g2.clone(),
            op,
            rhs: Expr::Num(c2.clone()),
        },
    };

    let SolveOutcome::Proved(cert1) = strategy.solve(&p1, sub_config) else {
        return None;
    };
    if cert1.case_split.is_some()
        || cert1.homogenization.is_some()
        || !cert1.radical_lifts.is_empty()
    {
        return None;
    }
    let SolveOutcome::Proved(cert2) = strategy.solve(&p2, sub_config) else {
        return None;
    };
    if cert2.case_split.is_some()
        || cert2.homogenization.is_some()
        || !cert2.radical_lifts.is_empty()
    {
        return None;
    }

    // Splice `cert1` and `cert2` into `builder` and combine via `d2 * goal1 + d1 * goal2`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let splice = |cert: &ProofCert, b: &mut CertBuilder| -> Option<usize> {
        let mut remap = Vec::with_capacity(cert.steps.len());
        for rule in &cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => b.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => b.push_step(L0Rule::SquareNonNeg(e.clone())),
                L0Rule::AddNonNeg(x, y) => b.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
                L0Rule::MulNonNeg(x, y) => b.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
                L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => b.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: base.map(|bs| remap[bs]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.clone(), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => b.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.clone(),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        Some(remap[cert.conclusion])
    };
    let s1 = splice(&cert1, &mut builder)?;
    let s2 = splice(&cert2, &mut builder)?;

    let (_, d1) = Poly::rational_from_expr(&g1, limits).ok()?;
    let (_, d2) = Poly::rational_from_expr(&g2, limits).ok()?;
    let d1_pos = builder.prove_pos(&d1.to_expr())?;
    let d2_pos = builder.prove_pos(&d2.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(d2_pos, s1));
    let t2 = builder.push_step(L0Rule::MulNonNeg(d1_pos, s2));
    let sum_s = builder.push_step(L0Rule::AddNonNeg(t1, t2));

    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let d_all = d1.mul(&d2, limits).ok()?;
    let d_goal = gld.mul(&grd, limits).ok()?;
    let base_step = if d_all == d_goal {
        sum_s
    } else if let (Some((m1, cc1)), Some((m2, cc2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !cc2.is_zero()
        && (cc1 / cc2).is_positive()
        && d_goal.scale(&(cc1 / cc2)) == d_all
    {
        let c_pos = builder.push_step(L0Rule::ConstPos(cc2 / cc1));
        builder.push_step(L0Rule::MulNonNeg(c_pos, sum_s))
    } else {
        return None;
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-variable 3-subset decomposition:
/// For `sum_{S of size 3 in {a,b,c,d}} f(S) >= C * (a^d + b^d + c^d + d^d)` (e.g.
/// `sum (a^3+b^3+c^3)/(a+b+c) >= a^2+b^2+c^2+d^2`), proves the 3-var template
/// `f(u,v,w) >= (C/3) * (u^d + v^d + w^d)` and sums over all 4 triples!
fn prove_via_subset_decomp(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) || problem.variables.len() != 4 {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    // Only handle unconstrained positive-orthant 4-var problems.
    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    if !base_b.eq_steps.is_empty() {
        return None;
    }
    for v in &problem.variables {
        base_b.pos_steps.get(&Poly::var(v))?;
    }

    let (sum_side, other_side, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };
    let mut terms = Vec::new();
    flatten_add_ms(sum_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    // Check that each term uses exactly 3 of the 4 variables, covering all 4 triples!
    let mut triples: Vec<([usize; 3], Expr)> = Vec::with_capacity(4);
    for t in &terms {
        let fvs = t.free_vars();
        if fvs.len() != 3 {
            return None;
        }
        let mut idxs = Vec::with_capacity(3);
        for (i, v) in problem.variables.iter().enumerate() {
            if fvs.contains(v) {
                idxs.push(i);
            }
        }
        if idxs.len() != 3 {
            return None;
        }
        triples.push(([idxs[0], idxs[1], idxs[2]], t.clone()));
    }
    // Check `other_side` is `c * (a^d + b^d + c^d + d^d)` (`d in 1..=4`).
    let other_p = Poly::from_expr(other_side, limits).ok()?;
    let d_pow = other_p.is_homogeneous()?;
    if !(1..=4).contains(&d_pow) || other_p.terms().len() != 4 {
        return None;
    }
    let mut pow_sum = Poly::zero();
    for v in &problem.variables {
        pow_sum = pow_sum
            .add(&Poly::var(v).pow(d_pow, limits).ok()?, limits)
            .ok()?;
    }
    let (_, c_rhs) = other_p.terms().iter().next()?;
    if pow_sum.scale(c_rhs) != other_p {
        return None;
    }
    // Canonicalize `triples[0]` to `(__s0, __s1, __s2)` and check all 4 triples match it!
    let s_vars = ["__s0", "__s1", "__s2"];
    let mut c_map = BTreeMap::new();
    for (k, &vi) in triples[0].0.iter().enumerate() {
        c_map.insert(
            problem.variables[vi].clone(),
            Expr::Var(s_vars[k].to_string()),
        );
    }
    let tmpl = triples[0].1.substitute(&c_map);
    let (tn, td) = Poly::rational_from_expr(&tmpl, limits).ok()?;
    for (idxs, t_expr) in &triples[1..] {
        let mut sub = BTreeMap::new();
        for (k, &vi) in idxs.iter().enumerate() {
            sub.insert(
                s_vars[k].to_string(),
                Expr::Var(problem.variables[vi].clone()),
            );
        }
        let exp_e = tmpl.substitute(&sub);
        let (en, ed) = Poly::rational_from_expr(&exp_e, limits).ok()?;
        let (an, ad) = Poly::rational_from_expr(t_expr, limits).ok()?;
        if an.mul(&ed, limits).ok()? != en.mul(&ad, limits).ok()? {
            return None;
        }
    }
    let _ = tn;

    let c_per_triple = c_rhs / BigRational::from_integer(3.into());
    let mut rhs3 = Poly::zero();
    for sv in &s_vars {
        rhs3 = rhs3
            .add(&Poly::var(*sv).pow(d_pow, limits).ok()?, limits)
            .ok()?;
    }
    let sub_prob = Problem {
        variables: s_vars.iter().map(|s| (*s).to_string()).collect(),
        assumptions: s_vars
            .iter()
            .map(|s| Relation {
                lhs: Expr::Var((*s).to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            })
            .collect(),
        goal: Relation {
            lhs: tmpl.clone(),
            op: RelOp::Ge,
            rhs: rhs3.scale(&c_per_triple).to_expr(),
        },
    };
    let sub_cert = match strategy.solve(&sub_prob, sub_config) {
        SolveOutcome::Proved(c)
            if c.case_split.is_none()
                && c.homogenization.is_none()
                && c.radical_lifts.is_empty() =>
        {
            c
        }
        _ => crate::sos::prove_inequality_sos(&sub_prob, 2, 6, 3, limits)?,
    };
    if sub_cert.case_split.is_some()
        || sub_cert.homogenization.is_some()
        || !sub_cert.radical_lifts.is_empty()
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
    let v_pos: Vec<usize> = problem
        .variables
        .iter()
        .map(|v| builder.pos_steps.get(&Poly::var(v)).copied())
        .collect::<Option<Vec<_>>>()?;

    let mut inst_concls = Vec::with_capacity(4);
    let mut inst_den_steps = Vec::with_capacity(4);
    let mut d_all = Poly::one();
    for (idxs, _) in &triples {
        let mut sub_map = BTreeMap::new();
        for (k, &vi) in idxs.iter().enumerate() {
            sub_map.insert(
                s_vars[k].to_string(),
                Expr::Var(problem.variables[vi].clone()),
            );
        }
        let mut remap = Vec::with_capacity(sub_cert.steps.len());
        for rule in &sub_cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => v_pos[idxs[*idx]],
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(x, y) => {
                    builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulNonNeg(x, y) => {
                    builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|b| remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        let d_i_expr = td.to_expr().substitute(&sub_map);
        let d_i_step = builder.prove_pos(&d_i_expr)?;
        let d_i_poly = Poly::from_expr(&d_i_expr, limits).ok()?;
        d_all = d_all.mul(&d_i_poly, limits).ok()?;
        inst_concls.push(remap[sub_cert.conclusion]);
        inst_den_steps.push(d_i_step);
    }

    let mut sum_step: Option<usize> = None;
    for (i, &ic) in inst_concls.iter().enumerate() {
        let mut t = ic;
        for (j, &dj_s) in inst_den_steps.iter().enumerate() {
            if i != j {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj_s));
            }
        }
        sum_step = Some(match sum_step {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let acc_step = sum_step?;
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let d_goal = gld.mul(&grd, limits).ok()?;
    let base_step = if d_all == d_goal {
        acc_step
    } else if let (Some((m1, cc1)), Some((m2, cc2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !cc2.is_zero()
        && (cc1 / cc2).is_positive()
        && d_goal.scale(&(cc1 / cc2)) == d_all
    {
        let c_pos = builder.push_step(L0Rule::ConstPos(cc2 / cc1));
        builder.push_step(L0Rule::MulNonNeg(c_pos, acc_step))
    } else {
        return None;
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Homogeneous Inequality-Assumption Relaxation:
/// Given a positive-orthant inequality `P >= Q` (with `P, Q` homogeneous of degrees `d_P != d_Q`)
/// and an inequality assumption `A >= B` (with `A, B` positive homogeneous of degrees `d_A != d_B`):
/// - Integer `r = (d_P - d_Q) / (d_A - d_B)` (`1..=3`): proves `B^r * P >= A^r * Q`.
/// - Rational `r = 1/k` (`k in {2, 3}`): proves `B * P^k >= A * Q^k`.
fn prove_via_homog_ineq_relax(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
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
    let (hi_e, lo_e) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let (p_num, p_den) = Poly::rational_from_expr(hi_e, limits).ok()?;
    let (q_num, q_den) = Poly::rational_from_expr(lo_e, limits).ok()?;
    let (Some(dpn), Some(dpd), Some(dqn), Some(dqd)) = (
        p_num.is_homogeneous(),
        p_den.is_homogeneous(),
        q_num.is_homogeneous(),
        q_den.is_homogeneous(),
    ) else {
        return None;
    };
    let deg_p = dpn as i32 - dpd as i32;
    let deg_q = dqn as i32 - dqd as i32;
    let delta_g = deg_p - deg_q;
    if delta_g == 0 {
        return None;
    }

    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    if !base_b.guard_all_denominators(hi_e) || !base_b.guard_all_denominators(lo_e) {
        return None;
    }
    if base_b.prove_nonneg(&q_num.to_expr()).is_none()
        || base_b.prove_pos(&q_den.to_expr()).is_none()
        || base_b.prove_pos(&p_den.to_expr()).is_none()
    {
        return None;
    }

    for (a_idx, assump) in problem.assumptions.iter().enumerate() {
        if assump.lhs.has_radicals() || assump.rhs.has_radicals() {
            continue;
        }
        let (a_e, b_e) = match assump.op {
            RelOp::Ge | RelOp::Gt => (&assump.lhs, &assump.rhs),
            RelOp::Le | RelOp::Lt => (&assump.rhs, &assump.lhs),
            _ => continue,
        };
        let (Ok((an, ad)), Ok((bn, bd))) = (
            Poly::rational_from_expr(a_e, limits),
            Poly::rational_from_expr(b_e, limits),
        ) else {
            continue;
        };
        let (Some(dan), Some(dad), Some(dbn), Some(dbd)) = (
            an.is_homogeneous(),
            ad.is_homogeneous(),
            bn.is_homogeneous(),
            bd.is_homogeneous(),
        ) else {
            continue;
        };
        let deg_a = dan as i32 - dad as i32;
        let deg_b = dbn as i32 - dbd as i32;
        let delta_a = deg_a - deg_b;
        if delta_a == 0 || (delta_g > 0) != (delta_a > 0) {
            continue;
        }
        let a_cleared = an.mul(&bd, limits).ok()?;
        let b_cleared = bn.mul(&ad, limits).ok()?;
        if base_b.prove_pos(&a_cleared.to_expr()).is_none()
            || base_b.prove_pos(&b_cleared.to_expr()).is_none()
        {
            continue;
        }

        let abs_g = delta_g.unsigned_abs();
        let abs_a = delta_a.unsigned_abs();
        if abs_g.is_multiple_of(abs_a) && abs_g / abs_a <= 3 {
            let r = abs_g / abs_a;
            let lhs_hom = b_cleared
                .pow(r, limits)
                .ok()?
                .mul(&p_num, limits)
                .ok()?
                .mul(&q_den, limits)
                .ok()?;
            let rhs_hom = a_cleared
                .pow(r, limits)
                .ok()?
                .mul(&q_num, limits)
                .ok()?
                .mul(&p_den, limits)
                .ok()?;
            let hom_assumps: Vec<Relation> = problem
                .assumptions
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != a_idx)
                .map(|(_, rel)| rel.clone())
                .collect();
            let orig_idx_map: Vec<usize> = (0..problem.assumptions.len())
                .filter(|&i| i != a_idx)
                .collect();
            let hom_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: hom_assumps,
                goal: Relation {
                    lhs: lhs_hom.to_expr(),
                    op: RelOp::Ge,
                    rhs: rhs_hom.to_expr(),
                },
            };
            let SolveOutcome::Proved(hom_cert) = strategy.solve(&hom_prob, sub_config) else {
                continue;
            };
            if hom_cert.homogenization.is_some() || !hom_cert.radical_lifts.is_empty() {
                continue;
            }
            if let Some(cert) = replay_homog_ineq_relax_int(
                problem,
                &hom_cert,
                &orig_idx_map,
                a_idx,
                &a_cleared,
                &b_cleared,
                r,
                &p_num,
                &p_den,
                &q_num,
                &q_den,
                limits,
            ) {
                return Some(cert);
            }
        } else if (abs_a == 2 * abs_g || abs_a == 3 * abs_g)
            && base_b.prove_pos(&p_num.to_expr()).is_some()
            && base_b.prove_pos(&q_num.to_expr()).is_some()
        {
            let k = abs_a / abs_g;
            let pq = p_num.mul(&q_den, limits).ok()?;
            let qp = q_num.mul(&p_den, limits).ok()?;
            let lhs_hom = b_cleared.mul(&pq.pow(k, limits).ok()?, limits).ok()?;
            let rhs_hom = a_cleared.mul(&qp.pow(k, limits).ok()?, limits).ok()?;
            let hom_assumps: Vec<Relation> = problem
                .assumptions
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != a_idx)
                .map(|(_, rel)| rel.clone())
                .collect();
            let orig_idx_map: Vec<usize> = (0..problem.assumptions.len())
                .filter(|&i| i != a_idx)
                .collect();
            let hom_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: hom_assumps,
                goal: Relation {
                    lhs: lhs_hom.to_expr(),
                    op: RelOp::Ge,
                    rhs: rhs_hom.to_expr(),
                },
            };
            let SolveOutcome::Proved(hom_cert) = strategy.solve(&hom_prob, sub_config) else {
                continue;
            };
            if hom_cert.homogenization.is_some() || !hom_cert.radical_lifts.is_empty() {
                continue;
            }
            if let Some(cert) = replay_homog_ineq_relax_pow(
                problem,
                &hom_cert,
                &orig_idx_map,
                a_idx,
                &b_cleared,
                k,
                &pq,
                &qp,
                limits,
            ) {
                return Some(cert);
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn replay_homog_ineq_relax_int(
    problem: &Problem,
    hom_cert: &ProofCert,
    orig_idx_map: &[usize],
    a_idx: usize,
    a_cleared: &Poly,
    b_cleared: &Poly,
    r: u32,
    p_num: &Poly,
    p_den: &Poly,
    q_num: &Poly,
    q_den: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &hom_cert.case_split {
        let new_orig_idx = problem.assumptions.len();
        let mut next_map = orig_idx_map.to_vec();
        next_map.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_homog_ineq_relax_int(
            &nn_prob,
            &cs.nonneg_branch,
            &next_map,
            a_idx,
            a_cleared,
            b_cleared,
            r,
            p_num,
            p_den,
            q_num,
            q_den,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_homog_ineq_relax_int(
            &np_prob,
            &cs.nonpos_branch,
            &next_map,
            a_idx,
            a_cleared,
            b_cleared,
            r,
            p_num,
            p_den,
            q_num,
            q_den,
            limits,
        )?;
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut remap = Vec::with_capacity(hom_cert.steps.len());
    for rule in &hom_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*orig_idx_map.get(*idx)?)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let hom_s = remap[hom_cert.conclusion];

    let a_ge_b = builder.push_step(L0Rule::Assume(a_idx));
    let mut geom_p = Poly::zero();
    for j in 0..r {
        let t = a_cleared
            .pow(j, limits)
            .ok()?
            .mul(&b_cleared.pow(r - 1 - j, limits).ok()?, limits)
            .ok()?;
        geom_p = geom_p.add(&t, limits).ok()?;
    }
    let geom_pos = builder.prove_pos(&geom_p.to_expr())?;
    let ar_m_br = builder.push_step(L0Rule::MulNonNeg(a_ge_b, geom_pos));
    let q_pden = q_num.mul(p_den, limits).ok()?;
    let q_pden_nn = builder.prove_nonneg(&q_pden.to_expr())?;
    let extra_ge = builder.push_step(L0Rule::MulNonNeg(ar_m_br, q_pden_nn));
    let total = builder.push_step(L0Rule::AddNonNeg(hom_s, extra_ge));

    let br = b_cleared.pow(r, limits).ok()?;
    let br_pos = builder.prove_pos(&br.to_expr())?;
    let target = p_num.mul(q_den, limits).ok()?.sub(&q_pden, limits).ok()?;
    let lifted = br.mul(&target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: br_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn replay_homog_ineq_relax_pow(
    problem: &Problem,
    hom_cert: &ProofCert,
    orig_idx_map: &[usize],
    a_idx: usize,
    b_cleared: &Poly,
    k: u32,
    pq: &Poly,
    qp: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &hom_cert.case_split {
        let new_orig_idx = problem.assumptions.len();
        let mut next_map = orig_idx_map.to_vec();
        next_map.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_homog_ineq_relax_pow(
            &nn_prob,
            &cs.nonneg_branch,
            &next_map,
            a_idx,
            b_cleared,
            k,
            pq,
            qp,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_homog_ineq_relax_pow(
            &np_prob,
            &cs.nonpos_branch,
            &next_map,
            a_idx,
            b_cleared,
            k,
            pq,
            qp,
            limits,
        )?;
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut remap = Vec::with_capacity(hom_cert.steps.len());
    for rule in &hom_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*orig_idx_map.get(*idx)?)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let hom_s = remap[hom_cert.conclusion];

    let a_ge_b = builder.push_step(L0Rule::Assume(a_idx));
    let qp_k = qp.pow(k, limits).ok()?;
    let qp_k_nn = builder.prove_nonneg(&qp_k.to_expr())?;
    let extra = builder.push_step(L0Rule::MulNonNeg(a_ge_b, qp_k_nn));
    let total = builder.push_step(L0Rule::AddNonNeg(hom_s, extra));

    let mut geom = Poly::zero();
    for j in 0..k {
        let t = pq
            .pow(j, limits)
            .ok()?
            .mul(&qp.pow(k - 1 - j, limits).ok()?, limits)
            .ok()?;
        geom = geom.add(&t, limits).ok()?;
    }
    let b_pos = builder.prove_pos(&b_cleared.to_expr())?;
    let geom_pos = builder.prove_pos(&geom.to_expr())?;
    let full_fac_pos = builder.push_step(L0Rule::MulPos(b_pos, geom_pos));
    let full_fac_p = b_cleared.mul(&geom, limits).ok()?;
    let target = pq.sub(qp, limits).ok()?;
    let lifted = full_fac_p.mul(&target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: full_fac_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Step G: Pure-L0 Signed / Odd-Degree Square Lift (`B > 0 && B^2 - A^2 >= 0 => A <= B`).
///
/// Handles two high-leverage families:
/// 1. **Sphere / Quadratic-Constraint Cubic Inequalities** (e.g. `x^2+y^2+z^2 = 2 |- x+y+z <= xyz + 2`,
///    `a^2+b^2+c^2 = 9 |- 2(a+b+c) - abc <= 10`): rewrites `big - small = C - P(x)` with constant `C > 0`,
///    proves `C^2 - P(x)^2 >= 0` (degree-6 SOS mod the quadratic constraint), and lifts back via a
///    2-branch `CaseSplitCert` on `P(x) >= 0` vs `-P(x) >= 0` (works even when `P(x)` changes sign!).
/// 2. **Odd-Degree Rational Homogenization with Even-Degree Constraint** (e.g. `ab+bc+ca = 1 |-
///    1/(a+b)+1/(b+c)+1/(c+a)-1/(a+b+c) >= 2`): proves `big > 0`, `small > 0`, and `big^2 >= small^2`
///    (which now homogenizes cleanly against `ab+bc+ca = 1`!), then divides out `big + small > 0`.
fn prove_via_abs_square_lift(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Ge | RelOp::Lt | RelOp::Gt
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
    // Require a degree-2 equality constraint (sphere, `ab+bc+ca = k`, etc.).
    let has_quad_eq = problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                .is_ok_and(|(num, _)| num.degree() == 2)
    });
    if !has_quad_eq {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let (big_p, small_p) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (nl.mul(&dr, limits).ok()?, nr.mul(&dl, limits).ok()?),
        RelOp::Le | RelOp::Lt => (nr.mul(&dl, limits).ok()?, nl.mul(&dr, limits).ok()?),
        _ => return None,
    };

    // Case 1: Polynomial goal (`dl == 1 && dr == 1`) with `big_p - small_p = C - P(x)` (`C > 0`, `deg(P) == 3`).
    if dl == Poly::one() && dr == Poly::one() {
        let diff = big_p.sub(&small_p, limits).ok()?;
        let c_val = diff
            .terms()
            .get(&expr::Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if c_val.is_positive() && diff.degree() == 3 {
            let p_poly = Poly::constant(c_val.clone()).sub(&diff, limits).ok()?;
            let c_sq = Poly::constant(&c_val * &c_val);
            let p_sq = p_poly.pow(2, limits).ok()?;
            let sq_target = c_sq.sub(&p_sq, limits).ok()?;
            let sq_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: sq_target.to_expr(),
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            };
            if let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, sub_config)
                && sq_cert.homogenization.is_none()
                && sq_cert.radical_lifts.is_empty()
                && let Some(cert) = assemble_signed_square_lift(
                    problem,
                    &sq_cert,
                    &Poly::constant(c_val),
                    &p_poly,
                    &diff,
                    limits,
                )
            {
                return Some(cert);
            }
        }
    }

    // Case 2: Odd-degree rational / polynomial goal where `big_p` and `small_p` are both homogeneous
    // of different degrees (`d_b != d_s`) and `big_p > 0, small_p > 0` (e.g., `ab+bc+ca = 1 |- sum 1/(a+b) - 1/(a+b+c) >= 2`).
    if let (Some(db), Some(ds)) = (big_p.is_homogeneous(), small_p.is_homogeneous())
        && db != ds
        && 2 * db.max(ds) <= 12
    {
        let mut check_b = CertBuilder::new(limits);
        check_b.seed_assumptions(problem);
        if check_b.prove_pos(&big_p.to_expr()).is_some()
            && check_b.prove_pos(&small_p.to_expr()).is_some()
        {
            let big_sq = Expr::mk_pow(big_p.to_expr(), Expr::int(2));
            let small_sq = Expr::mk_pow(small_p.to_expr(), Expr::int(2));
            let sq_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: big_sq,
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: small_sq,
                },
            };
            if let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, sub_config)
                && sq_cert.homogenization.is_none()
                && sq_cert.radical_lifts.is_empty()
                && let Some(cert) =
                    assemble_pos_square_lift(problem, &sq_cert, &big_p, &small_p, limits)
            {
                return Some(cert);
            }
        }
    }

    None
}

fn assemble_signed_square_lift(
    problem: &Problem,
    sq_cert: &ProofCert,
    c_poly: &Poly,
    p_poly: &Poly,
    target_diff: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sq_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = assemble_signed_square_lift(
            &nn_prob,
            &cs.nonneg_branch,
            c_poly,
            p_poly,
            target_diff,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = assemble_signed_square_lift(
            &np_prob,
            &cs.nonpos_branch,
            c_poly,
            p_poly,
            target_diff,
            limits,
        )?;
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
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let split_expr = p_poly.to_expr();
    let new_idx = problem.assumptions.len();

    // Branch 1 (`P >= 0`): `C + P > 0`, so `C - P = (C^2 - P^2) / (C + P) >= 0`!
    let mut b1 = CertBuilder::new(limits);
    let mut nn_prob = problem.clone();
    nn_prob.assumptions.push(Relation {
        lhs: split_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    b1.seed_assumptions(&nn_prob);
    let off = b1.steps.len();
    for (de, sid) in &sq_cert.denom_guards {
        b1.denom_guards.push((de.clone(), sid + off));
    }
    for rule in &sq_cert.steps {
        b1.push_step(proof::relocate::shift_rule(rule, off));
    }
    let sq_s = sq_cert.conclusion + off;
    let c_pos = b1.prove_pos(&c_poly.to_expr())?;
    let p_nn = b1.push_step(L0Rule::Assume(new_idx));
    let c_plus_p_pos = b1.push_step(L0Rule::AddNonNeg(c_pos, p_nn));
    let conj_p = c_poly.add(p_poly, limits).ok()?;
    let lifted_prod = conj_p.mul(target_diff, limits).ok()?;
    let pid = b1.push_step(L0Rule::PolyIdentity {
        target: lifted_prod.to_expr(),
        base: Some(sq_s),
        ideal_terms: vec![],
    });
    let concl1 = b1.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: c_plus_p_pos,
        quotient: target_diff.to_expr(),
    });
    let nonneg_branch = b1.finish(concl1);

    // Branch 2 (`-P >= 0`): `C > 0` and `-P >= 0`, so `C - P = C + (-P) > 0`!
    let mut b2 = CertBuilder::new(limits);
    let mut np_prob = problem.clone();
    np_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(split_expr.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    b2.seed_assumptions(&np_prob);
    let c_pos2 = b2.prove_pos(&c_poly.to_expr())?;
    let neg_p_nn = b2.push_step(L0Rule::Assume(new_idx));
    let sum2 = b2.push_step(L0Rule::AddNonNeg(c_pos2, neg_p_nn));
    let concl2 = b2.push_step(L0Rule::PolyIdentity {
        target: target_diff.to_expr(),
        base: Some(sum2),
        ideal_terms: vec![],
    });
    let nonpos_branch = b2.finish(concl2);

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg_branch),
            nonpos_branch: Box::new(nonpos_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}

fn assemble_pos_square_lift(
    problem: &Problem,
    sq_cert: &ProofCert,
    big_p: &Poly,
    small_p: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sq_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            assemble_pos_square_lift(&nn_prob, &cs.nonneg_branch, big_p, small_p, limits)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            assemble_pos_square_lift(&np_prob, &cs.nonpos_branch, big_p, small_p, limits)?;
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
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let off = builder.steps.len();
    for (de, sid) in &sq_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + off));
    }
    for rule in &sq_cert.steps {
        builder.push_step(proof::relocate::shift_rule(rule, off));
    }
    let sq_s = sq_cert.conclusion + off;
    let big_pos = builder.prove_pos(&big_p.to_expr())?;
    let small_pos = builder.prove_pos(&small_p.to_expr())?;
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(big_pos, small_pos));
    let conj_p = big_p.add(small_p, limits).ok()?;
    let target = big_p.sub(small_p, limits).ok()?;
    let lifted = conj_p.mul(&target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(sq_s),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: conj_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}

/// Step H: Pure-L0 Positive Variable Rescaling (`v_i = r_i * u_i`, `r_i > 0` rational).
///
/// For 2–4 variable positive-orthant inequalities whose equality point `(r_1, ..., r_n)` is a
/// non-unit positive rational tuple (e.g., `(2, 4, 8)` in `abc / ((1+a)(a+b)(b+c)(c+16)) <= 1/81`),
/// rescales `v_i = r_i * u_i` so equality moves to `(1, ..., 1)`, solves the centered problem,
/// and replays the exact linear isomorphism `u_i = (1/r_i) * v_i` back into pure L0!
fn prove_via_pos_rescale(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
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
    // Skip if there is an equality constraint (handled by homogenization/subst).
    if problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || a.lhs.has_transcendental()
            || a.rhs.has_transcendental()
    }) {
        return None;
    }

    // Require every variable to have a simple `v_i > 0` or `v_i >= 0` assumption.
    let mut simple_sign_idx: BTreeMap<usize, (String, bool)> = BTreeMap::new();
    let mut covered_vars: BTreeSet<String> = BTreeSet::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if let Expr::Var(v) = &a.lhs
            && a.rhs == Expr::int(0)
            && matches!(a.op, RelOp::Gt | RelOp::Ge)
        {
            simple_sign_idx.insert(idx, (v.clone(), a.op == RelOp::Gt));
            covered_vars.insert(v.clone());
        }
    }
    if covered_vars.len() != n {
        return None;
    }

    // Clear goal to `F(v) >= 0`.
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let goal_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    // If `(1, ..., 1)` is already a zero, no rescaling needed.
    let ones_pt: BTreeMap<String, BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), BigRational::one()))
        .collect();
    let goal_expr = goal_poly.to_expr();
    if goal_expr.eval_rational(&ones_pt).is_ok_and(|v| v.is_zero()) {
        return None;
    }

    // Collect non-sign inequality assumptions as `A_j(v) >= 0`.
    let mut ineq_exprs: Vec<Expr> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if simple_sign_idx.contains_key(&idx) {
            continue;
        }
        let e = match a.op {
            RelOp::Ge | RelOp::Gt => Expr::mk_sub(a.lhs.clone(), a.rhs.clone()),
            RelOp::Le | RelOp::Lt => Expr::mk_sub(a.rhs.clone(), a.lhs.clone()),
            _ => continue,
        };
        ineq_exprs.push(e);
    }

    // Fast log-space coordinate descent on the ORIGINAL rational difference `|lhs(v) - rhs(v)|`
    // (NOT the cleared polynomial, which may have spurious zeros at the boundary `v_i -> 0`!).
    let raw_diff_expr = Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone());
    let eval_obj = |t: &[f64]| -> f64 {
        let mut env = BTreeMap::new();
        for (v, &ti) in problem.variables.iter().zip(t.iter()) {
            env.insert(v.clone(), ti.exp());
        }
        let Some(fv) = raw_diff_expr.eval_f64(&env) else {
            return 1e30;
        };
        if !fv.is_finite() {
            return 1e30;
        }
        let mut pen = 0.0;
        for ie in &ineq_exprs {
            let Some(iv) = ie.eval_f64(&env) else {
                return 1e30;
            };
            if !iv.is_finite() {
                return 1e30;
            }
            if iv < 0.0 {
                pen += 1e6 * iv * iv + 1e3 * (-iv);
            }
        }
        fv.abs() + pen
    };

    let seeds: Vec<Vec<f64>> = vec![
        vec![0.0; n],
        (0..n).map(|i| 0.5 * (i as f64 + 1.0)).collect(),
        (0..n).map(|i| -0.5 * (i as f64 + 1.0)).collect(),
        vec![1.0; n],
    ];
    let mut best_t = vec![0.0; n];
    let mut best_val = f64::INFINITY;
    for mut t in seeds {
        let mut cur = eval_obj(&t);
        let mut step = 1.0f64;
        for _ in 0..40 {
            let mut improved = false;
            for i in 0..n {
                for dir in [-1.0, 1.0] {
                    let old = t[i];
                    t[i] = (old + dir * step).clamp(-4.0, 4.0);
                    let v = eval_obj(&t);
                    if v < cur {
                        cur = v;
                        improved = true;
                    } else {
                        t[i] = old;
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-6 {
                    break;
                }
            }
        }
        if cur < best_val {
            best_val = cur;
            best_t = t;
        }
    }

    // Snap each `exp(best_t[i])` to a small positive rational `p / q` (`1 <= q <= 12, 1 <= p <= 32`).
    let mut scales: BTreeMap<String, BigRational> = BTreeMap::new();
    for (v, &ti) in problem.variables.iter().zip(best_t.iter()) {
        let xf = ti.exp();
        let mut best_r: Option<(f64, BigRational)> = None;
        for q in 1..=12i64 {
            let p = (xf * q as f64).round() as i64;
            if !(1..=32).contains(&p) {
                continue;
            }
            let err = (p as f64 / q as f64 - xf).abs() / (1.0 + xf);
            if err < 0.02 && best_r.as_ref().is_none_or(|(be, _)| err < *be) {
                best_r = Some((err, BigRational::new(BigInt::from(p), BigInt::from(q))));
            }
        }
        scales.insert(v.clone(), best_r?.1);
    }

    // Verify exact zero at `scales` and not all equal to `1`.
    if scales.values().all(One::is_one) {
        return None;
    }
    if !goal_expr
        .eval_rational(&scales)
        .is_ok_and(|val| val.is_zero())
    {
        return None;
    }
    for ie in &ineq_exprs {
        if !ie
            .eval_rational(&scales)
            .is_ok_and(|val| !val.is_negative())
        {
            return None;
        }
    }

    // Build `rescaled_prob`: substitute `v_i -> r_i * v_i` in goal and non-sign assumptions.
    let fwd_map: BTreeMap<String, Expr> = scales
        .iter()
        .map(|(v, r)| {
            (
                v.clone(),
                Expr::mk_mul(Expr::Num(r.clone()), Expr::Var(v.clone())),
            )
        })
        .collect();
    let inv_map: BTreeMap<String, Expr> = scales
        .iter()
        .map(|(v, r)| {
            (
                v.clone(),
                Expr::mk_mul(Expr::Num(r.recip()), Expr::Var(v.clone())),
            )
        })
        .collect();

    let mut rescaled_assumps = Vec::with_capacity(problem.assumptions.len());
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if simple_sign_idx.contains_key(&idx) {
            rescaled_assumps.push(a.clone());
        } else {
            rescaled_assumps.push(Relation {
                lhs: subst_expr(&a.lhs, &fwd_map),
                op: a.op,
                rhs: subst_expr(&a.rhs, &fwd_map),
            });
        }
    }
    let rescaled_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: rescaled_assumps,
        goal: Relation {
            lhs: subst_expr(&problem.goal.lhs, &fwd_map),
            op: problem.goal.op,
            rhs: subst_expr(&problem.goal.rhs, &fwd_map),
        },
    };

    let SolveOutcome::Proved(rescaled_cert) = strategy.solve(&rescaled_prob, sub_config) else {
        return None;
    };
    if rescaled_cert.homogenization.is_some() || !rescaled_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_pos_rescale_cert(
        problem,
        &rescaled_cert,
        &simple_sign_idx,
        &scales,
        &inv_map,
        limits,
    )
}

fn replay_pos_rescale_cert(
    problem: &Problem,
    rescaled_cert: &ProofCert,
    simple_sign_idx: &BTreeMap<usize, (String, bool)>,
    scales: &BTreeMap<String, BigRational>,
    inv_map: &BTreeMap<String, Expr>,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &rescaled_cert.case_split {
        let mapped_split = subst_expr(&cs.split_expr, inv_map);
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_pos_rescale_cert(
            &nn_prob,
            &cs.nonneg_branch,
            simple_sign_idx,
            scales,
            inv_map,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_pos_rescale_cert(
            &np_prob,
            &cs.nonpos_branch,
            simple_sign_idx,
            scales,
            inv_map,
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
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut remap: Vec<usize> = Vec::with_capacity(rescaled_cert.steps.len());
    for rule in &rescaled_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => {
                let raw = builder.push_step(L0Rule::Assume(*idx));
                if let Some((v, is_strict)) = simple_sign_idx.get(idx) {
                    let inv_r = scales[v].recip();
                    let c_step = builder.push_step(L0Rule::ConstPos(inv_r));
                    if *is_strict {
                        builder.push_step(L0Rule::MulPos(c_step, raw))
                    } else {
                        builder.push_step(L0Rule::MulNonNeg(c_step, raw))
                    }
                } else {
                    raw
                }
            }
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => {
                builder.push_step(L0Rule::SquareNonNeg(subst_expr(e, inv_map)))
            }
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: subst_expr(target, inv_map),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (subst_expr(h, inv_map), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: subst_expr(quotient, inv_map),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let concl = remap[rescaled_cert.conclusion];
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}

fn subst_expr(e: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    match e {
        Expr::Num(_) => e.clone(),
        Expr::Var(v) => map.get(v).cloned().unwrap_or_else(|| e.clone()),
        Expr::Neg(a) => Expr::mk_neg(subst_expr(a, map)),
        Expr::Add(a, b) => Expr::mk_add(subst_expr(a, map), subst_expr(b, map)),
        Expr::Sub(a, b) => Expr::mk_sub(subst_expr(a, map), subst_expr(b, map)),
        Expr::Mul(a, b) => Expr::mk_mul(subst_expr(a, map), subst_expr(b, map)),
        Expr::Div(a, b) => Expr::mk_div(subst_expr(a, map), subst_expr(b, map)),
        Expr::Pow(a, b) => Expr::mk_pow(subst_expr(a, map), subst_expr(b, map)),
        Expr::Call(name, args) => Expr::Call(
            name.clone(),
            args.iter().map(|a| subst_expr(a, map)).collect(),
        ),
    }
}

// ---------------------------------------------------------------------------
// StepEnv Composable Subgoal & Pure-L0 Replay Exports
// ---------------------------------------------------------------------------

pub(crate) type RootVarStepPlan = (
    Problem,
    Vec<String>,
    BTreeMap<String, String>,
    Vec<SqrtAssumpBackMap>,
);

pub(crate) type RecipStepPlan = (Problem, Vec<String>, Vec<Option<usize>>, Vec<usize>);

pub(crate) fn step_build_sqrt_var(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<RootVarStepPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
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
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    for v in &problem.variables {
        builder.pos_steps.get(&Poly::var(v))?;
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__sq{i}")).collect();
    let var_to_u: BTreeMap<String, String> = problem
        .variables
        .iter()
        .cloned()
        .zip(u_vars.iter().cloned())
        .collect();

    let new_lhs = rewrite_expr_sqrt_vars(&problem.goal.lhs, &var_to_u);
    let new_rhs = rewrite_expr_sqrt_vars(&problem.goal.rhs, &var_to_u);
    if new_lhs.has_radicals() || new_rhs.has_radicals() {
        return None;
    }

    let mut prod_v = Poly::one();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
    }
    let mut new_assumps: Vec<Relation> = Vec::new();
    let mut back_maps: Vec<SqrtAssumpBackMap> = Vec::new();

    for (i, u) in u_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        back_maps.push(SqrtAssumpBackMap::RadNonNeg(i));
    }

    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && var_to_u.contains_key(v)
        {
            continue;
        }
        if a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && let (Ok(pl), Ok(pr)) = (
                Poly::from_expr(&a.lhs, limits),
                Poly::from_expr(&a.rhs, limits),
            )
            && let Ok(diff) = pl.sub(&pr, limits)
            && (diff == prod_v.sub(&Poly::one(), limits).ok()?
                || diff == Poly::one().sub(&prod_v, limits).ok()?)
        {
            let prod_u_expr = u_vars
                .iter()
                .map(|u| Expr::Var(u.clone()))
                .reduce(Expr::mk_mul)?;
            new_assumps.push(Relation {
                lhs: prod_u_expr,
                op: RelOp::Eq,
                rhs: Expr::int(1),
            });
            back_maps.push(SqrtAssumpBackMap::ProdOneFromSq(orig_i));
            continue;
        }
        let al = rewrite_expr_sqrt_vars(&a.lhs, &var_to_u);
        let ar = rewrite_expr_sqrt_vars(&a.rhs, &var_to_u);
        if al.has_radicals() || ar.has_radicals() {
            return None;
        }
        new_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        back_maps.push(SqrtAssumpBackMap::OrigAssump(orig_i));
    }

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    Some((sub_prob, u_vars, var_to_u, back_maps))
}

pub(crate) fn step_compose_sqrt_var(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (sub_prob, u_vars, var_to_u, back_maps) = step_build_sqrt_var(problem, limits)?;
    replay_sqrt_var_cert(
        problem, &sub_prob, child_cert, &u_vars, &var_to_u, &back_maps, limits,
    )
}

pub(crate) fn step_build_cbrt_var(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<RootVarStepPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }
    let mut cbrt_rads = Vec::new();
    collect_cbrt_radicands(&problem.goal.lhs, &mut cbrt_rads);
    collect_cbrt_radicands(&problem.goal.rhs, &mut cbrt_rads);
    if cbrt_rads.is_empty() {
        return None;
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__cb{i}")).collect();
    let mut var_to_u = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        var_to_u.insert(v.clone(), u_vars[i].clone());
    }
    for rad in &cbrt_rads {
        simplify_cbrt_monomial(rad, &var_to_u)?;
    }

    let new_lhs = rewrite_expr_cbrt_vars(&problem.goal.lhs, &var_to_u);
    let new_rhs = rewrite_expr_cbrt_vars(&problem.goal.rhs, &var_to_u);
    if new_lhs.has_radicals() || new_rhs.has_radicals() {
        return None;
    }

    let mut check_b = CertBuilder::new(limits);
    check_b.seed_assumptions(problem);
    for v in &problem.variables {
        check_b.pos_steps.get(&Poly::var(v))?;
    }

    let mut prod_v = Poly::one();
    for v in &problem.variables {
        prod_v = prod_v.mul(&Poly::var(v), limits).ok()?;
    }

    let mut new_assumps = Vec::new();
    let mut back_maps: Vec<SqrtAssumpBackMap> = Vec::new();
    for (i, u) in u_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        back_maps.push(SqrtAssumpBackMap::RadNonNeg(i));
    }
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && var_to_u.contains_key(v)
        {
            continue;
        }
        if a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && let (Ok(pl), Ok(pr)) = (
                Poly::from_expr(&a.lhs, limits),
                Poly::from_expr(&a.rhs, limits),
            )
            && let Ok(diff) = pl.sub(&pr, limits)
            && (diff == prod_v.sub(&Poly::one(), limits).ok()?
                || diff == Poly::one().sub(&prod_v, limits).ok()?)
        {
            let prod_u_expr = u_vars
                .iter()
                .map(|u| Expr::Var(u.clone()))
                .reduce(Expr::mk_mul)?;
            new_assumps.push(Relation {
                lhs: prod_u_expr,
                op: RelOp::Eq,
                rhs: Expr::int(1),
            });
            back_maps.push(SqrtAssumpBackMap::ProdOneFromSq(orig_i));
            continue;
        }
        let al = rewrite_expr_cbrt_vars(&a.lhs, &var_to_u);
        let ar = rewrite_expr_cbrt_vars(&a.rhs, &var_to_u);
        if al.has_radicals() || ar.has_radicals() {
            return None;
        }
        new_assumps.push(Relation {
            lhs: al,
            op: a.op,
            rhs: ar,
        });
        back_maps.push(SqrtAssumpBackMap::OrigAssump(orig_i));
    }

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    Some((sub_prob, u_vars, var_to_u, back_maps))
}

pub(crate) fn step_compose_cbrt_var(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (sub_prob, u_vars, var_to_u, back_maps) = step_build_cbrt_var(problem, limits)?;
    replay_cbrt_var_cert(
        problem, &sub_prob, child_cert, &u_vars, &var_to_u, &back_maps, limits,
    )
}

pub(crate) fn step_build_recip(problem: &Problem, limits: PolyLimits) -> Option<RecipStepPlan> {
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
    if !(2..=6).contains(&n) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    let u_vars: Vec<String> = (0..n).map(|i| format!("__rc{i}")).collect();
    let mut fwd_sub: BTreeMap<String, Expr> = BTreeMap::new();
    for (i, v) in problem.variables.iter().enumerate() {
        fwd_sub.insert(
            v.clone(),
            Expr::mk_div(Expr::int(1), Expr::Var(u_vars[i].clone())),
        );
    }

    let mut new_assumps: Vec<Relation> = Vec::new();
    let mut orig_assump_map: Vec<Option<usize>> = Vec::new();
    for u in &u_vars {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        orig_assump_map.push(None);
    }
    for (orig_i, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && r.is_zero()
            && fwd_sub.contains_key(v)
        {
            continue;
        }
        let al = a.lhs.substitute(&fwd_sub);
        let ar = a.rhs.substitute(&fwd_sub);
        let (Ok((n1, d1)), Ok((n2, d2))) = (
            Poly::rational_from_expr(&al, limits),
            Poly::rational_from_expr(&ar, limits),
        ) else {
            return None;
        };
        let lhs_c = n1.mul(&d2, limits).ok()?;
        let rhs_c = n2.mul(&d1, limits).ok()?;
        let (lhs_s, rhs_s) = strip_common_monom_pair(&lhs_c, &rhs_c, &u_vars, limits);
        new_assumps.push(Relation {
            lhs: lhs_s.to_expr(),
            op: a.op,
            rhs: rhs_s.to_expr(),
        });
        orig_assump_map.push(Some(orig_i));
    }

    let simplify_rat_expr = |e: &Expr| -> Expr {
        let Ok((np, dp)) = Poly::rational_from_expr(e, limits) else {
            return e.clone();
        };
        let (ns, ds) = strip_common_monom_pair(&np, &dp, &u_vars, limits);
        if ds == Poly::one() {
            ns.to_expr()
        } else {
            Expr::mk_div(ns.to_expr(), ds.to_expr())
        }
    };
    let simplify_rat_sum = |e: &Expr| -> Expr {
        fn flat(x: &Expr, out: &mut Vec<Expr>) {
            if let Expr::Add(a, b) = x {
                flat(a, out);
                flat(b, out);
            } else {
                out.push(x.clone());
            }
        }
        let mut terms = Vec::new();
        flat(e, &mut terms);
        terms
            .into_iter()
            .map(|t| simplify_rat_expr(&t))
            .reduce(Expr::mk_add)
            .unwrap_or_else(|| e.clone())
    };

    let sub_prob = Problem {
        variables: u_vars.clone(),
        assumptions: new_assumps,
        goal: Relation {
            lhs: simplify_rat_sum(&problem.goal.lhs.substitute(&fwd_sub)),
            op: problem.goal.op,
            rhs: simplify_rat_sum(&problem.goal.rhs.substitute(&fwd_sub)),
        },
    };
    Some((sub_prob, u_vars, orig_assump_map, var_pos))
}

pub(crate) fn step_compose_recip(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (sub_prob, u_vars, orig_assump_map, var_pos) = step_build_recip(problem, limits)?;
    replay_recip_cert_in_l0(
        problem,
        &sub_prob,
        child_cert,
        &u_vars,
        &orig_assump_map,
        &var_pos,
        limits,
    )
}

pub(crate) fn step_build_linear_shift(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<(Problem, BTreeMap<String, Expr>, Vec<usize>)> {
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
    if problem.variables.is_empty() || problem.variables.len() > 6 {
        return None;
    }

    // Match either `v_k >= E(other_vars)` or `v_k >= c` (`c > 0` constant, e.g. `a >= 1`).
    let mut shifts: Vec<(usize, String, Expr, RelOp)> = Vec::new();
    let mut shifted_vars: BTreeSet<String> = BTreeSet::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (cand_v, cand_e, norm_op) = match a.op {
            RelOp::Ge => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone(), RelOp::Ge)
                } else {
                    continue;
                }
            }
            RelOp::Gt => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone(), RelOp::Gt)
                } else {
                    continue;
                }
            }
            RelOp::Le => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone(), RelOp::Ge)
                } else {
                    continue;
                }
            }
            RelOp::Lt => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone(), RelOp::Gt)
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if !problem.variables.contains(&cand_v)
            || shifted_vars.contains(&cand_v)
            || cand_e.has_radicals()
        {
            continue;
        }
        let Ok(ep) = Poly::from_expr(&cand_e, limits) else {
            continue;
        };
        if ep.is_zero() || ep.degree() > 1 {
            continue;
        }
        if ep.terms().keys().any(|m| {
            m.powers()
                .keys()
                .any(|v| v == &cand_v || shifted_vars.contains(v))
        }) {
            continue;
        }
        // Only shift linear expressions of other variables synchronously (1 variable) or constant shifts on all matching variables!
        if ep.degree() == 1 && !shifts.is_empty() {
            continue;
        }
        if shifts
            .iter()
            .any(|(_, _, e, _)| Poly::from_expr(e, limits).is_ok_and(|p| p.degree() == 1))
        {
            continue;
        }
        if ep.terms().values().all(Signed::is_positive) {
            shifted_vars.insert(cand_v.clone());
            shifts.push((idx, cand_v, cand_e, norm_op));
            if ep.degree() == 1 {
                break;
            }
        }
    }
    if shifts.is_empty() {
        return None;
    }

    let mut fwd_sub = BTreeMap::new();
    let mut back_sub = BTreeMap::new();
    let mut var_rename = BTreeMap::new();
    let mut assump_to_t = BTreeMap::new();
    for (si, (idx, sv, base_e, op)) in shifts.iter().enumerate() {
        let tv = format!("__sht{si}");
        fwd_sub.insert(
            sv.clone(),
            Expr::mk_add(base_e.clone(), Expr::Var(tv.clone())),
        );
        back_sub.insert(
            tv.clone(),
            Expr::mk_sub(Expr::Var(sv.clone()), base_e.clone()),
        );
        var_rename.insert(sv.clone(), tv.clone());
        assump_to_t.insert(*idx, (tv, *op));
    }

    let new_vars: Vec<String> = problem
        .variables
        .iter()
        .map(|v| var_rename.get(v).cloned().unwrap_or_else(|| v.clone()))
        .collect();
    let mut new_assumps = Vec::new();
    let mut orig_map: Vec<usize> = Vec::new();
    for (i, a) in problem.assumptions.iter().enumerate() {
        if let Some((tv, op)) = assump_to_t.get(&i) {
            new_assumps.push(Relation {
                lhs: Expr::Var(tv.clone()),
                op: *op,
                rhs: Expr::int(0),
            });
            orig_map.push(i);
            continue;
        }
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && var_rename.contains_key(v)
            && r.is_zero()
        {
            continue;
        }
        new_assumps.push(Relation {
            lhs: a.lhs.substitute(&fwd_sub),
            op: a.op,
            rhs: a.rhs.substitute(&fwd_sub),
        });
        orig_map.push(i);
    }
    let sub_prob = Problem {
        variables: new_vars,
        assumptions: new_assumps,
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_sub),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_sub),
        },
    };
    Some((sub_prob, back_sub, orig_map))
}

pub(crate) fn step_compose_linear_shift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, back_sub, orig_map) = step_build_linear_shift(problem, limits)?;
    replay_linear_shift_cert(problem, child_cert, &back_sub, &orig_map, limits)
}
