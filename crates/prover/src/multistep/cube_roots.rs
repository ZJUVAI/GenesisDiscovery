use super::*;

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
pub(super) fn prove_via_cbrt_var_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() > 4 {
        return None;
    }
    let (sub_prob, u_vars, var_to_u, back_maps) = step_build_cbrt_var(problem, limits)?;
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
