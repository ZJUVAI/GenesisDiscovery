use super::*;

/// Pure-L0 `abc >= 1 |- sum 1/(a^4 + b^3 + c^2) <= 1` Engine:
/// 1. Exact 3-term Cauchy-Schwarz: `(a^4 + b^3 + c^2)*(1 + b + c^2) - (a^2 + b^2 + c^2)^2 = b*(a^2 - b)^2 + c^2*(a^2 - 1)^2 + b*c^2*(b - 1)^2 >= 0`.
/// 2. Sum over cyclic: `sum 1/(a^4 + b^3 + c^2) <= (3 + s_1 + S_2) / S_2^2`.
/// 3. Under `abc >= 1`: `S_2 >= 3` (3-term AM-GM + cubic `NonNegSquareDiff`) and `S_2 >= s_1`,
///    so `S_2^2 - S_2 - s_1 - 3 = (S_2 - 3)*(S_2 + 1) + (S_2 - s_1) >= 0`!
pub fn prove_abc_ge_1_recip_pow432(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(1))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let abc_m_1 = abc.sub(&Poly::one(), limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            (d == abc_m_1).then_some(idx)
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        if Poly::from_expr(num, limits).ok()? != Poly::one() {
            return None;
        }
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_d = pv[i]
                .pow(4, limits)
                .ok()?
                .add(&pv[j].pow(3, limits).ok()?, limits)
                .ok()?
                .add(&pv[k].pow(2, limits).ok()?, limits)
                .ok()?;
            if dp == exp_d && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let a2 = pv[0].pow(2, limits).ok()?;
    let b2 = pv[1].pow(2, limits).ok()?;
    let c2 = pv[2].pow(2, limits).ok()?;
    let s2 = a2.add(&b2, limits).ok()?.add(&c2, limits).ok()?;
    let s2_pos = builder.prove_pos(&s2.to_expr())?;
    let s2_sq = s2.pow(2, limits).ok()?;
    let s2_sq_pos = builder.push_step(L0Rule::MulPos(s2_pos, s2_pos));

    // Step 1: Prove `S_2 - 3 >= 0` via `S_2^3 - 27 = (1/2)*S_2*sum(a^2-b^2)^2 + 3*sum a^2*(b^2-c^2)^2 + 27*(abc-1)*(abc+1) >= 0`!
    let sq_a2b2 = builder.push_step(L0Rule::SquareNonNeg(a2.sub(&b2, limits).ok()?.to_expr()));
    let sq_b2c2 = builder.push_step(L0Rule::SquareNonNeg(b2.sub(&c2, limits).ok()?.to_expr()));
    let sq_c2a2 = builder.push_step(L0Rule::SquareNonNeg(c2.sub(&a2, limits).ok()?.to_expr()));
    let sq2_12 = builder.push_step(L0Rule::AddNonNeg(sq_a2b2, sq_b2c2));
    let sq2_all = builder.push_step(L0Rule::AddNonNeg(sq2_12, sq_c2a2));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let half_s2 = builder.push_step(L0Rule::MulPos(half, s2_pos));
    let p_am1 = builder.push_step(L0Rule::MulNonNeg(half_s2, sq2_all));
    let a2_p = builder.prove_pos(&a2.to_expr())?;
    let b2_p = builder.prove_pos(&b2.to_expr())?;
    let c2_p = builder.prove_pos(&c2.to_expr())?;
    let wa1 = builder.push_step(L0Rule::MulNonNeg(a2_p, sq_b2c2));
    let wa2 = builder.push_step(L0Rule::MulNonNeg(b2_p, sq_c2a2));
    let wa3 = builder.push_step(L0Rule::MulNonNeg(c2_p, sq_a2b2));
    let wa12 = builder.push_step(L0Rule::AddNonNeg(wa1, wa2));
    let w_am2 = builder.push_step(L0Rule::AddNonNeg(wa12, wa3));
    let c3 = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let p_am2 = builder.push_step(L0Rule::MulNonNeg(c3, w_am2));
    let c27 = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let abc_p_1_pos = builder.prove_pos(&abc.add(&Poly::one(), limits).ok()?.to_expr())?;
    let c27_abc = builder.push_step(L0Rule::MulPos(c27, abc_p_1_pos));
    let p_abc = builder.push_step(L0Rule::MulNonNeg(c27_abc, abc_ge_1));
    let p_am12 = builder.push_step(L0Rule::AddNonNeg(p_am1, p_am2));
    let cube_sum = builder.push_step(L0Rule::AddNonNeg(p_am12, p_abc));
    let s2_cube_diff = builder.push_step(L0Rule::PolyIdentity {
        target: s2
            .pow(3, limits)
            .ok()?
            .sub(&Poly::constant(c_int(27)), limits)
            .ok()?
            .to_expr(),
        base: Some(cube_sum),
        ideal_terms: vec![],
    });
    let s2_ge_3 = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s2_pos,
        rhs_nonneg: c3,
        sq_diff: s2_cube_diff,
    });

    // Step 2: Prove `S_2 - s_1 >= 0` via `S_2^2 - s_1^2 = S_2*(S_2 - 3) + ((a-b)^2+(b-c)^2+(c-a)^2) >= 0`!
    let sq01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq1_12 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq1_all = builder.push_step(L0Rule::AddNonNeg(sq1_12, sq20));
    let s2_m3_mul = builder.push_step(L0Rule::MulNonNeg(s2_pos, s2_ge_3));
    let s2_sq_s1 = builder.push_step(L0Rule::AddNonNeg(s2_m3_mul, sq1_all));
    let s2_sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: s2_sq.sub(&s1.pow(2, limits).ok()?, limits).ok()?.to_expr(),
        base: Some(s2_sq_s1),
        ideal_terms: vec![],
    });
    let s1_pos = builder.prove_pos(&s1.to_expr())?;
    let s2_ge_s1 = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s2_pos,
        rhs_nonneg: s1_pos,
        sq_diff: s2_sq_diff,
    });

    // Step 3: `S_2^2 - S_2 - s_1 - 3 = (S_2 - 3)*(S_2 + 1) + (S_2 - s_1) >= 0`!
    let s2_p_1_pos = builder.prove_pos(&s2.add(&Poly::one(), limits).ok()?.to_expr())?;
    let s2_m3_p1 = builder.push_step(L0Rule::MulNonNeg(s2_ge_3, s2_p_1_pos));
    let top_raw = builder.push_step(L0Rule::AddNonNeg(s2_m3_p1, s2_ge_s1));
    let top_p = s2_sq
        .sub(&s2, limits)
        .ok()?
        .sub(&s1, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?;
    let top_s = builder.push_step(L0Rule::PolyIdentity {
        target: top_p.to_expr(),
        base: Some(top_raw),
        ideal_terms: vec![],
    });

    // Step 4: For each `i`, `D_i*(1 + v_j + v_k^2) - S_2^2 = v_j*(v_i^2 - v_j)^2 + v_k^2*(v_i^2 - 1)^2 + v_j*v_k^2*(v_j - 1)^2 >= 0`!
    let mut d_pos = Vec::with_capacity(3);
    let mut loc_s = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let di = pv[i]
            .pow(4, limits)
            .ok()?
            .add(&pv[j].pow(3, limits).ok()?, limits)
            .ok()?
            .add(&pv[k].pow(2, limits).ok()?, limits)
            .ok()?;
        d_pos.push(builder.prove_pos(&di.to_expr())?);
        let vj_p = builder.prove_pos(&pv[j].to_expr())?;
        let vk2_p = builder.prove_pos(&pv[k].pow(2, limits).ok()?.to_expr())?;
        let sq_sa = builder.push_step(L0Rule::SquareNonNeg(
            pv[i]
                .pow(2, limits)
                .ok()?
                .sub(&pv[j], limits)
                .ok()?
                .to_expr(),
        ));
        let s_a = builder.push_step(L0Rule::MulNonNeg(vj_p, sq_sa));
        let sq_sb = builder.push_step(L0Rule::SquareNonNeg(
            pv[i]
                .pow(2, limits)
                .ok()?
                .sub(&Poly::one(), limits)
                .ok()?
                .to_expr(),
        ));
        let s_b = builder.push_step(L0Rule::MulNonNeg(vk2_p, sq_sb));
        let vj_vk2 = builder.push_step(L0Rule::MulPos(vj_p, vk2_p));
        let sq_sc = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let s_c = builder.push_step(L0Rule::MulNonNeg(vj_vk2, sq_sc));
        let s_ab = builder.push_step(L0Rule::AddNonNeg(s_a, s_b));
        loc_s.push(builder.push_step(L0Rule::AddNonNeg(s_ab, s_c)));
    }

    // Combine: `prod(D) * top_s + sum_i loc_s[i] * prod_{j!=i} D_j = S_2^2 * (prod(D) - sum D_j*D_k)`!
    let prod_d_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(d_pos[0], d_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, d_pos[2]))
    };
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, top_s));
    for (i, &li) in loc_s.iter().enumerate() {
        let mut t = li;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: s2_sq.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: s2_sq_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `ab+bc+ca = 3 |- sum 1/(1 + a^2*(b+c)) <= 1/(a*b*c)` Engine:
/// 1. `1 - abc >= 0` from `(ab+bc+ca)^3 - 27*(abc)^2 >= 0` -> `1 - (abc)^2 >= 0` -> `1 - abc >= 0`.
/// 2. `1 + a^2*(b+c) - 3*a = (1 - abc) + a*(ab+bc+ca - 3) >= 0` -> `1/(1 + a^2*(b+c)) <= 1/(3*a)`.
/// 3. `sum 1/(3*a) = (ab+bc+ca)/(3*abc) = 1/(abc)`!
pub fn prove_e2_3_recip_quad_sum(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let abc = ab.mul(&pv[2], limits).ok()?;
    let e2_m_3 = e2.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == e2_m_3 {
                Some((idx, 1i64))
            } else if n == e2_m_3.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (rn, rd) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rn != Poly::one() || rd != abc {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        if Poly::from_expr(num, limits).ok()? != Poly::one() {
            return None;
        }
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_d = Poly::one()
                .add(
                    &pv[i]
                        .pow(2, limits)
                        .ok()?
                        .mul(&pv[j].add(&pv[k], limits).ok()?, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            if dp == exp_d && !matched[i] {
                matched[i] = true;
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Step 1: `1 - abc >= 0` from `e2^3 - 27*(abc)^2 >= 0`!
    let sq1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq_12, sq3));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let half_e2 = builder.push_step(L0Rule::MulPos(half, e2_pos));
    let p1 = builder.push_step(L0Rule::MulNonNeg(half_e2, sq_all));
    let ab_p = builder.prove_pos(&ab.to_expr())?;
    let bc_p = builder.prove_pos(&bc.to_expr())?;
    let ca_p = builder.prove_pos(&ca.to_expr())?;
    let c3_s = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let q1 = builder.push_step(L0Rule::MulNonNeg(ab_p, sq2));
    let q2 = builder.push_step(L0Rule::MulNonNeg(bc_p, sq3));
    let q3 = builder.push_step(L0Rule::MulNonNeg(ca_p, sq1));
    let q12 = builder.push_step(L0Rule::AddNonNeg(q1, q2));
    let q123 = builder.push_step(L0Rule::AddNonNeg(q12, q3));
    let p2 = builder.push_step(L0Rule::MulNonNeg(c3_s, q123));
    let am_e2 = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let q_e2 = e2
        .pow(2, limits)
        .ok()?
        .add(&e2.scale(&c_int(3)), limits)
        .ok()?
        .add(&Poly::constant(c_int(9)), limits)
        .ok()?
        .scale(&c_int(-eq_sign));
    let one_m_abc2 = Poly::one().sub(&abc.pow(2, limits).ok()?, limits).ok()?;
    let prod27 = builder.push_step(L0Rule::PolyIdentity {
        target: one_m_abc2.scale(&c_int(27)).to_expr(),
        base: Some(am_e2),
        ideal_terms: vec![(q_e2.to_expr(), eq_step)],
    });
    let c27_pos = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let sq_diff = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod27,
        pos_factor_step: c27_pos,
        quotient: one_m_abc2.to_expr(),
    });
    let one_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    let abc_pos = builder.prove_pos(&abc.to_expr())?;
    let one_ge_abc = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: one_pos,
        rhs_nonneg: abc_pos,
        sq_diff,
    });

    // Step 2: `D_i - 3*v_i = (1 - abc) + v_i*(e2 - 3) >= 0`!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos = Vec::with_capacity(3);
    let mut loc_s = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let di = Poly::one()
            .add(
                &pv[i]
                    .pow(2, limits)
                    .ok()?
                    .mul(&pv[j].add(&pv[k], limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        d_pos.push(builder.prove_pos(&di.to_expr())?);
        let gap_i = builder.push_step(L0Rule::PolyIdentity {
            target: di.sub(&pv[i].scale(&c_int(3)), limits).ok()?.to_expr(),
            base: Some(one_ge_abc),
            ideal_terms: vec![(pv[i].scale(&c_int(eq_sign)).to_expr(), eq_step)],
        });
        // Multiply by `v_j*v_k`:
        let vjk_pos = builder.prove_pos(&pv[j].mul(&pv[k], limits).ok()?.to_expr())?;
        loc_s.push(builder.push_step(L0Rule::MulNonNeg(vjk_pos, gap_i)));
        d_polys.push(di);
    }

    // Combine: `sum_i loc_s[i] * prod_{j!=i} D_j - prod(D) * (e2 - 3) = 3 * goal_target`!
    let mut total: Option<usize> = None;
    for (i, &li) in loc_s.iter().enumerate() {
        let mut t = li;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = Some(match total {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let total_s = total?;
    let prod_d = d_polys[0]
        .mul(&d_polys[1], limits)
        .ok()?
        .mul(&d_polys[2], limits)
        .ok()?;
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.scale(&c_int(3)).to_expr(),
        base: Some(total_s),
        ideal_terms: vec![(prod_d.scale(&c_int(-eq_sign)).to_expr(), eq_step)],
    });
    let c3_pos = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: c3_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
