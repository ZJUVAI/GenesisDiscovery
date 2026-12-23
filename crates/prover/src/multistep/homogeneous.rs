use super::*;

/// Pure-L0 Homogeneous Inequality-Assumption Relaxation:
/// Given a positive-orthant inequality `P >= Q` (with `P, Q` homogeneous of degrees `d_P != d_Q`)
/// and an inequality assumption `A >= B` (with `A, B` positive homogeneous of degrees `d_A != d_B`):
/// - Integer `r = (d_P - d_Q) / (d_A - d_B)` (`1..=3`): proves `B^r * P >= A^r * Q`.
/// - Rational `r = 1/k` (`k in {2, 3}`): proves `B * P^k >= A * Q^k`.
pub(super) fn prove_via_homog_ineq_relax(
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
