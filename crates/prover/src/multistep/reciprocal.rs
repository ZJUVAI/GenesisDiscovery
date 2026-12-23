use super::*;

/// Pure-L0 Multi-Step General Reciprocal Substitution (`v_i = 1 / u_i`, `u_i > 0`):
/// Converts reciprocal-sum constraints (`1/a + 1/b + ... = K`, `ab+bc+ca = K*abc`, `a+b+c = abc`)
/// into linear sum constraints (`u_1 + u_2 + ... = K`) or `e_2 = 1`, invokes the full `strategy`
/// recursively (unlocking Tangent, Auto-Homog, Titu, SOS!), and back-substitutes `u_i = 1/v_i`
/// cleared by `prod v_i^{d_i} > 0` in 100% pure L0!
pub(super) fn prove_via_general_recip_subst(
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
    let (sub_prob, u_vars, orig_assump_map, var_pos) = step_build_recip(problem, limits)?;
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
