//! Deterministic Multi-Step Pure-L0 Reasoning Engine (No AI Yet, Budgeted Depth <= 2).
//!
//! Chains sound, certificate-preserving mathematical transformations so that multi-step
//! competition proofs (e.g., `sqrt-var substitution -> Titu/Cauchy -> SOS`, or
//! `general reciprocal substitution -> tangent/auto-homog -> SOS`, or `goal splitting`)
//! compile down to a single 100% pure-L0 `verify::ProofCert` verified by `verify::verify_proof`.

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;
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

    // Step B: General reciprocal substitution `v_i = 1 / u_i` (`u_i > 0`) for reciprocal-sum
    // constraints (`1/a + 1/b + ... = K`, `a+b+c = abc`, `ab+bc+ca = K*abc`).
    if let Some(cert) = prove_via_general_recip_subst(problem, strategy, &sub_config, limits) {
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
    enum AssumpBackMap {
        RadNonNeg(usize),     // u_i > 0 -> RadicalNonNeg(i)
        ProdOneFromSq(usize), // prod(u_i) - 1 = 0 derived from prod(v_i) - 1 = 0
        OrigAssump(usize),    // original assumption index `orig_idx`
    }
    let mut back_maps: Vec<AssumpBackMap> = Vec::new();

    for (i, u) in u_vars.iter().enumerate() {
        new_assumps.push(Relation {
            lhs: Expr::Var(u.clone()),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        back_maps.push(AssumpBackMap::RadNonNeg(i));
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
            back_maps.push(AssumpBackMap::ProdOneFromSq(orig_i));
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
        back_maps.push(AssumpBackMap::OrigAssump(orig_i));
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
    if sub_cert.homogenization.is_some()
        || !sub_cert.radical_lifts.is_empty()
        || sub_cert.case_split.is_some()
    {
        return None;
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
        let u_expr = simplify_sqrt_monomial(&rad, &var_to_u)?;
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
            let (qs, final_rem) = reduce_mod_u_sq_eqs(&rem, &problem.variables, &u_vars, limits)?;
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

    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Pre-build mapped assumption steps in `builder`!
    let mut assump_steps: Vec<usize> = Vec::with_capacity(back_maps.len());
    for bm in &back_maps {
        match bm {
            AssumpBackMap::RadNonNeg(i) => assump_steps.push(u_pos_steps[*i]),
            AssumpBackMap::ProdOneFromSq(orig_i) => {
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
                    reduce_mod_u_sq_eqs(&rem, &problem.variables, &u_vars, limits)?;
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
            AssumpBackMap::OrigAssump(orig_i) => {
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
                let al_u = rewrite_expr_sqrt_vars(&a.lhs, &var_to_u);
                let ar_u = rewrite_expr_sqrt_vars(&a.rhs, &var_to_u);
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
                    &u_vars,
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
        &u_vars,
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
            &u_vars,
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

    let sub_prob = Problem {
        variables: u_vars.clone(),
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
