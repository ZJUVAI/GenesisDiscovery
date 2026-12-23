use super::*;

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
pub(super) fn prove_via_sqrt_var_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() > 4 {
        return None;
    }
    let (sub_prob, u_vars, var_to_u, back_maps) = step_build_sqrt_var(problem, limits)?;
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
pub(super) fn reduce_mod_u_sq_eqs(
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
