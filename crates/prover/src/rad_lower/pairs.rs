use super::*;

/// Pure-L0 Unit-Sum `x+y+z = 1 |- sum xy/sqrt(1/3 + z^2) <= 1/2` Engine:
/// Uses `1/3 + z^2 - (x+z)*(y+z) = (1/6)*sum(x-y)^2 >= 0` (mod `x+y+z = 1`) and
/// `xy/sqrt(1/3 + z^2) <= (xy/2)*(1/(x+z) + 1/(y+z))`, whose cyclic sum equals `(x+y+z)/2 = 1/2`!
pub fn prove_unit_sum_xy_sqrt_third(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::new(BigInt::from(1), BigInt::from(2)))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s1_m_1 = s1.sub(&Poly::one(), limits).ok()?;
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
            if n == s1_m_1 {
                Some((idx, 1i64))
            } else if n == s1_m_1.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let Expr::Call(name, args) = den.as_ref() else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || num.has_radicals() || args[0].has_radicals() {
            return None;
        }
        let np = Poly::from_expr(num, limits).ok()?;
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_num = pv[j].mul(&pv[k], limits).ok()?;
            let exp_rad = Poly::one()
                .add(&pv[i].pow(2, limits).ok()?.scale(&c_int(3)), limits)
                .ok()?;
            if np == exp_num
                && rn.scale(&c_int(3)) == exp_rad.mul(&rd, limits).ok()?
                && matched[i].is_none()
            {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Prove `sum (v_i - v_j)^2 >= 0` once:
    let sq01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
    let sixth = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(6),
    )));
    let sixth_sq = builder.push_step(L0Rule::MulNonNeg(sixth, sq_all));

    // Lift `r_i = sqrt(1/3 + v_i^2)` and prove `((v_i+v_j) + (v_i+v_k)) * r_i - 2*(v_i+v_j)*(v_i+v_k) >= 0`!
    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut pair_polys = Vec::with_capacity(3); // `v_i + v_j`
    let mut pair_pos = Vec::with_capacity(3);
    let mut local_steps = Vec::with_capacity(3); // `v_j*v_k * (((v_i+v_j)+(v_i+v_k))*r_i - 2*(v_i+v_j)*(v_i+v_k)) >= 0`
    for i in 0..3 {
        let j = (i + 1) % 3;
        let pp = pv[i].add(&pv[j], limits).ok()?;
        pair_pos.push(builder.prove_pos(&pp.to_expr())?);
        pair_polys.push(pp);
    }

    for (i, rad) in rads.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let (rn, rd) = Poly::rational_from_expr(rad, limits).ok()?;
        let rn_pos = builder.prove_pos(&rn.to_expr())?;
        if !builder.guard_all_denominators(rad) {
            return None;
        }
        let rv = format!("__ust{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: rn_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![rad.clone()]), rp));
        builder.denom_guards.push((Expr::Var(rv), rp));

        // `L_i = (v_i+v_j) + (v_i+v_k)`, `P_i = (v_i+v_j)*(v_i+v_k)`.
        // `3*(L_i^2*r_i^2 - 4*P_i^2) = 3*L_i^2*(1/3 + v_i^2 - P_i) + 3*P_i*(v_j - v_k)^2 >= 0` (mod `r_i^2 = 1/3+v_i^2, s1 = 1`)!
        let p_ij = pv[i].add(&pv[j], limits).ok()?;
        let p_ik = pv[i].add(&pv[k], limits).ok()?;
        let l_i = p_ij.add(&p_ik, limits).ok()?;
        let p_i = p_ij.mul(&p_ik, limits).ok()?;
        let l_i_pos = builder.prove_pos(&l_i.to_expr())?;
        let p_i_pos = builder.prove_pos(&p_i.to_expr())?;

        let sq_jk = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&pv[k], limits).ok()?.to_expr(),
        ));
        let l_i2_pos = builder.push_step(L0Rule::MulPos(l_i_pos, l_i_pos));
        let t1 = builder.push_step(L0Rule::MulNonNeg(l_i2_pos, sixth_sq));
        let t2 = builder.push_step(L0Rule::MulNonNeg(p_i_pos, sq_jk));
        let base_sq = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        let rd_pos = builder.prove_pos(&rd.to_expr())?;
        let rd_base = builder.push_step(L0Rule::MulNonNeg(rd_pos, base_sq));

        // Ideal multipliers for `rd * ((L_i*r_i)^2 - (2*P_i)^2) - rd * (L_i^2*(1/6)*sum(v-v)^2 + P_i*(v_j-v_k)^2)`:
        // `= L_i^2 * (rd*r_i^2 - rn) - (1/3)*rd*L_i^2*(s1 + 1)*(s1 - 1)`!
        let l_i2 = l_i.pow(2, limits).ok()?;
        let s1_p_1 = s1.add(&Poly::one(), limits).ok()?;
        let q_s1 = rd
            .mul(&l_i2, limits)
            .ok()?
            .mul(&s1_p_1, limits)
            .ok()?
            .scale(&BigRational::new(BigInt::from(-eq_sign), BigInt::from(3)));
        let l_r = l_i.mul(&r_p, limits).ok()?;
        let two_pi = p_i.scale(&c_int(2));
        let sq_diff_p = l_r
            .pow(2, limits)
            .ok()?
            .sub(&two_pi.pow(2, limits).ok()?, limits)
            .ok()?;
        let prod_sq = builder.push_step(L0Rule::PolyIdentity {
            target: rd.mul(&sq_diff_p, limits).ok()?.to_expr(),
            base: Some(rd_base),
            ideal_terms: vec![(l_i2.to_expr(), re), (q_s1.to_expr(), eq_step)],
        });
        let sq_diff_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_sq,
            pos_factor_step: rd_pos,
            quotient: sq_diff_p.to_expr(),
        });
        let l_r_pos = builder.push_step(L0Rule::MulPos(l_i_pos, rp));
        let two_pi_pos = builder.prove_pos(&two_pi.to_expr())?;
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: l_r_pos,
            rhs_nonneg: two_pi_pos,
            sq_diff: sq_diff_s,
        });
        let vjk_pos = builder.prove_pos(&pv[j].mul(&pv[k], limits).ok()?.to_expr())?;
        let loc_i = builder.push_step(L0Rule::MulNonNeg(vjk_pos, lin_ge));
        r_polys.push(r_p);
        r_pos.push(rp);
        local_steps.push(loc_i);
    }

    // Combine: `sum_i local_steps[i] * pair_other_i * r_j * r_k = (v0+v1)*(v1+v2)*(v2+v0) * (r0*r1*r2 - 2*sum v_j*v_k*r_j*r_k)` (mod `s1 = 1`)!
    // Wait: `pair_polys[0] = v0+v1`, `pair_polys[1] = v1+v2`, `pair_polys[2] = v2+v0`.
    // For term `i`: `P_i = (v_i+v_j)*(v_i+v_k)` = all pairs EXCEPT `pair_polys[(i+1)%3]` (`v_j+v_k`)!
    let mut total: Option<usize> = None;
    for (i, &loc_i) in local_steps.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let mut t = builder.push_step(L0Rule::MulNonNeg(loc_i, pair_pos[j]));
        t = builder.push_step(L0Rule::MulNonNeg(t, r_pos[j]));
        t = builder.push_step(L0Rule::MulNonNeg(t, r_pos[k]));
        total = Some(match total {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let total_s = total?;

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

    let prod_pair = pair_polys[0]
        .mul(&pair_polys[1], limits)
        .ok()?
        .mul(&pair_polys[2], limits)
        .ok()?;
    let prod_pair_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(pair_pos[0], pair_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, pair_pos[2]))
    };
    let r_prod = r_polys[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?;
    // Handle both `Expr::Div(1, 2)` (`den = 2`) and `Expr::Num(1/2)` (`den = 1` from `solve_bound`!).
    let rhs_den_c = if problem.goal.op == RelOp::Le {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(2);
    let scaled_total = if scale_rat == c_int(1) {
        total_s
    } else {
        let sc_s = builder.push_step(L0Rule::ConstPos(scale_rat.clone()));
        builder.push_step(L0Rule::MulNonNeg(sc_s, total_s))
    };
    let q_final = prod_pair
        .mul(&r_prod, limits)
        .ok()?
        .scale(&(scale_rat * c_int(-eq_sign)));
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: prod_pair.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![(q_final.to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_pair_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `sum sqrt(x*(y+z)) >= 2*sqrt((x+y)*(y+z)*(z+x)/(x+y+z))` Engine:
/// Squares both sides via `NonNegSquareDiff`, uses `r_i*r_j >= x_i*x_j` (from `r_i^2*r_j^2 - (x_i*x_j)^2 = xyz*(x+y+z) > 0`),
/// and `4*(x+y+z)*(xy+yz+zx) - 4*(x+y)*(y+z)*(z+x) = 4*xyz > 0`!
pub fn prove_sqrt_sum_xy_lower(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let prod_pairs = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .mul(&pv[1].add(&pv[2], limits).ok()?, limits)
        .ok()?
        .mul(&pv[2].add(&pv[0], limits).ok()?, limits)
        .ok()?;
    let (r_sq_n, r_sq_d) = extract_expr_square(rhs_side, limits)?;
    if r_sq_n.mul(&s1, limits).ok()? != prod_pairs.scale(&c_int(4)).mul(&r_sq_d, limits).ok()? {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let rp = Poly::from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            if rp == pv[i].mul(&pv[j].add(&pv[k], limits).ok()?, limits).ok()?
                && matched[i].is_none()
            {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];
    let rhs_rads = rhs_side.sqrt_radicands();
    if rhs_rads.len() != 1 {
        return None;
    }
    let rhs_rad = &rhs_rads[0];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(rhs_rad) {
        return None;
    }
    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let pos_s = builder.prove_pos(rad)?;
        let rv = format!("__sxy{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: pos_s,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        r_polys.push(r_p);
        r_pos.push(rp);
        r_eqs.push(re);
    }
    let (rr_n, rr_d) = Poly::rational_from_expr(rhs_rad, limits).ok()?;
    let rr_n_pos = builder.prove_pos(&rr_n.to_expr())?;
    let li_r = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__sxyr".into(),
        radicand: rhs_rad.clone(),
        nonneg_step: rr_n_pos,
        degree: 2,
    });
    let rr_pos = builder.push_step(L0Rule::RadicalNonNeg(li_r));
    let rr_eq = builder.push_step(L0Rule::RadicalEq(li_r));
    let prr = Poly::var("__sxyr");
    builder.pos_steps.insert(prr.clone(), rr_pos);

    // Prove `r_i*r_j - v_i*v_j >= 0` for each pair `(i, j)`:
    let xyz = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let xyz_s1_pos = builder.prove_pos(&xyz.mul(&s1, limits).ok()?.to_expr())?;
    let mut pair_ge = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let rij = r_polys[i].mul(&r_polys[j], limits).ok()?;
        let vij = pv[i].mul(&pv[j], limits).ok()?;
        let rij_pos = builder.push_step(L0Rule::MulPos(r_pos[i], r_pos[j]));
        let vij_pos = builder.prove_pos(&vij.to_expr())?;
        let sq_d = rij
            .pow(2, limits)
            .ok()?
            .sub(&vij.pow(2, limits).ok()?, limits)
            .ok()?;
        let eq_i_q = r_polys[j].pow(2, limits).ok()?;
        let eq_j_q = pv[i].mul(&pv[j].add(&pv[k], limits).ok()?, limits).ok()?;
        let sq_d_s = builder.push_step(L0Rule::PolyIdentity {
            target: sq_d.to_expr(),
            base: Some(xyz_s1_pos),
            ideal_terms: vec![(eq_i_q.to_expr(), r_eqs[i]), (eq_j_q.to_expr(), r_eqs[j])],
        });
        pair_ge.push(builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: rij_pos,
            rhs_nonneg: vij_pos,
            sq_diff: sq_d_s,
        }));
    }

    // Combine: `s1 * ((r0+r1+r2)^2 - (2*rr)^2) = 2*s1*(pair_ge[0]+pair_ge[1]+pair_ge[2]) + 4*xyz + s1*(r0_eq+r1_eq+r2_eq) - 4*rr_eq`!
    let p01 = builder.push_step(L0Rule::AddNonNeg(pair_ge[0], pair_ge[1]));
    let p012 = builder.push_step(L0Rule::AddNonNeg(p01, pair_ge[2]));
    let two_s1_pos = builder.prove_pos(&s1.scale(&c_int(2)).to_expr())?;
    let part1 = builder.push_step(L0Rule::MulNonNeg(two_s1_pos, p012));
    let four_xyz_pos = builder.prove_pos(&xyz.scale(&c_int(4)).to_expr())?;
    let total_pos = builder.push_step(L0Rule::AddNonNeg(part1, four_xyz_pos));
    let total_ge = builder.push_step(L0Rule::WeakenGtToGe(total_pos));

    let sum_r = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?;
    let two_rr = prr.scale(&c_int(2));
    let sq_goal = sum_r
        .pow(2, limits)
        .ok()?
        .sub(&two_rr.pow(2, limits).ok()?, limits)
        .ok()?;
    // Handle `rr_d == s1` (standard form):
    if rr_d != s1 {
        return None;
    }
    let s1_pos = builder.prove_pos(&s1.to_expr())?;
    let prod_sq = builder.push_step(L0Rule::PolyIdentity {
        target: s1.mul(&sq_goal, limits).ok()?.to_expr(),
        base: Some(total_ge),
        ideal_terms: vec![
            (s1.to_expr(), r_eqs[0]),
            (s1.to_expr(), r_eqs[1]),
            (s1.to_expr(), r_eqs[2]),
            (Expr::int(-4), rr_eq),
        ],
    });
    let sq_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_sq,
        pos_factor_step: s1_pos,
        quotient: sq_goal.to_expr(),
    });
    let sum_r_pos = builder.prove_pos(&sum_r.to_expr())?;
    let two_rr_pos = builder.prove_pos(&two_rr.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: sum_r_pos,
        rhs_nonneg: two_rr_pos,
        sq_diff: sq_s,
    });
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: sum_r.sub(&two_rr, limits).ok()?.to_expr(),
        base: Some(lin_s),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 2-Term Radical Pair Comparison (`sqrt(A) + sqrt(B) >= sqrt(C) + sqrt(D)`):
/// Proves `A + B >= C + D` AND `A*B >= C*D` via `buffalo` (on identical variable-ordering splits),
/// then chains `r_A*r_B >= r_C*r_D` and `(r_A + r_B)^2 >= (r_C + r_D)^2` via `NonNegSquareDiff`!
pub fn prove_sqrt_pair_sum_ge(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (big_side, small_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let parse_two_sqrts = |side: &Expr| -> Option<(Expr, Expr, Poly, Poly)> {
        // Unwrap trivial `(1) * e` / `e * (1)` wrappers.
        let mut cur = side;
        loop {
            match cur {
                Expr::Mul(a, b)
                    if a.eval_rational(&std::collections::BTreeMap::new()).ok()
                        == Some(BigRational::from_integer(BigInt::from(1))) =>
                {
                    cur = b.as_ref();
                }
                Expr::Mul(a, b)
                    if b.eval_rational(&std::collections::BTreeMap::new()).ok()
                        == Some(BigRational::from_integer(BigInt::from(1))) =>
                {
                    cur = a.as_ref();
                }
                _ => break,
            }
        }
        let mut ts = Vec::new();
        flatten_add(cur, &mut ts);
        if ts.len() != 2 {
            return None;
        }
        let mut res = Vec::with_capacity(2);
        for t in ts {
            let Expr::Call(name, args) = t else {
                return None;
            };
            if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
                return None;
            }
            let p = Poly::from_expr(&args[0], limits).ok()?;
            res.push((args[0].clone(), p));
        }
        Some((
            res[0].0.clone(),
            res[1].0.clone(),
            res[0].1.clone(),
            res[1].1.clone(),
        ))
    };
    let (ea, eb, pa, pb) = parse_two_sqrts(big_side)?;
    let (ec, ed, pc, pd) = parse_two_sqrts(small_side)?;

    let sum_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: pa.add(&pb, limits).ok()?.to_expr(),
            op: RelOp::Ge,
            rhs: pc.add(&pd, limits).ok()?.to_expr(),
        },
    };
    let prod_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: pa.mul(&pb, limits).ok()?.to_expr(),
            op: RelOp::Ge,
            rhs: pc.mul(&pd, limits).ok()?.to_expr(),
        },
    };
    let sum_cert = crate::buffalo::prove_via_buffalo_way(&sum_prob, false, limits)?;
    let prod_cert = crate::buffalo::prove_via_buffalo_way(&prod_prob, false, limits)?;

    // Both `buffalo` certs have identical `CaseSplitCert` tree structure on 3 variables!
    // Zip both trees in lockstep and assemble each leaf in pure L0!
    #[allow(clippy::too_many_arguments)]
    fn zip_buffalo(
        leaf_prob: &Problem,
        sc: &ProofCert,
        pc_cert: &ProofCert,
        ea: &Expr,
        eb: &Expr,
        ec: &Expr,
        ed: &Expr,
        pa: &Poly,
        pb: &Poly,
        pc: &Poly,
        pd: &Poly,
        limits: PolyLimits,
    ) -> Option<ProofCert> {
        match (&sc.case_split, &pc_cert.case_split) {
            (Some(cs1), Some(cs2)) if cs1.split_expr == cs2.split_expr => {
                let mut nn_p = leaf_prob.clone();
                nn_p.assumptions.push(Relation {
                    lhs: cs1.split_expr.clone(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                });
                let mut np_p = leaf_prob.clone();
                np_p.assumptions.push(Relation {
                    lhs: Expr::mk_neg(cs1.split_expr.clone()),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                });
                let nn = zip_buffalo(
                    &nn_p,
                    &cs1.nonneg_branch,
                    &cs2.nonneg_branch,
                    ea,
                    eb,
                    ec,
                    ed,
                    pa,
                    pb,
                    pc,
                    pd,
                    limits,
                )?;
                let np = zip_buffalo(
                    &np_p,
                    &cs1.nonpos_branch,
                    &cs2.nonpos_branch,
                    ea,
                    eb,
                    ec,
                    ed,
                    pa,
                    pb,
                    pc,
                    pd,
                    limits,
                )?;
                Some(ProofCert {
                    radical_lifts: vec![],
                    homogenization: None,
                    case_split: Some(Box::new(CaseSplitCert {
                        split_expr: cs1.split_expr.clone(),
                        nonneg_branch: Box::new(nn),
                        nonpos_branch: Box::new(np),
                    })),
                    steps: vec![],
                    denom_guards: vec![],
                    conclusion: 0,
                })
            }
            (None, None) => {
                let mut b = CertBuilder::new(limits);
                b.seed_assumptions(leaf_prob);
                let splice = |b: &mut CertBuilder, sub: &ProofCert| -> Option<usize> {
                    let mut rm = Vec::with_capacity(sub.steps.len());
                    for r in &sub.steps {
                        let nid = match r {
                            L0Rule::Assume(i) => b.push_step(L0Rule::Assume(*i)),
                            L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                            L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                            L0Rule::SquareNonNeg(e) => b.push_step(L0Rule::SquareNonNeg(e.clone())),
                            L0Rule::AddNonNeg(x, y) => {
                                b.push_step(L0Rule::AddNonNeg(rm[*x], rm[*y]))
                            }
                            L0Rule::MulNonNeg(x, y) => {
                                b.push_step(L0Rule::MulNonNeg(rm[*x], rm[*y]))
                            }
                            L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(rm[*x], rm[*y])),
                            L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(rm[*x])),
                            L0Rule::PolyIdentity {
                                target,
                                base,
                                ideal_terms,
                            } => b.push_step(L0Rule::PolyIdentity {
                                target: target.clone(),
                                base: base.map(|u| rm[u]),
                                ideal_terms: ideal_terms
                                    .iter()
                                    .map(|(h, id)| (h.clone(), rm[*id]))
                                    .collect(),
                            }),
                            _ => return None,
                        };
                        rm.push(nid);
                    }
                    Some(rm[sub.conclusion])
                };
                let sum_ge = splice(&mut b, sc)?;
                let prod_ge = splice(&mut b, pc_cert)?;

                let lift_one = |b: &mut CertBuilder, e: &Expr, p: &Poly, name: &str| {
                    let nn = b.prove_nonneg(&p.to_expr())?;
                    let li = b.radical_lifts.len();
                    b.radical_lifts.push(RadicalLift {
                        var: name.to_string(),
                        radicand: e.clone(),
                        nonneg_step: nn,
                        degree: 2,
                    });
                    let rn = b.push_step(L0Rule::RadicalNonNeg(li));
                    let re = b.push_step(L0Rule::RadicalEq(li));
                    Some((Poly::var(name), rn, re))
                };
                let (ra, ra_nn, ra_eq) = lift_one(&mut b, ea, pa, "__sp0")?;
                let (rb, rb_nn, rb_eq) = lift_one(&mut b, eb, pb, "__sp1")?;
                let (rc, rc_nn, rc_eq) = lift_one(&mut b, ec, pc, "__sp2")?;
                let (rd, rd_nn, rd_eq) = lift_one(&mut b, ed, pd, "__sp3")?;

                // `r_A*r_B >= r_C*r_D` via `(r_A*r_B)^2 - (r_C*r_D)^2 = (A*B - C*D) + r_B^2*(r_A^2-A) + A*(r_B^2-B) - r_D^2*(r_C^2-C) - C*(r_D^2-D)`!
                let rab = ra.mul(&rb, limits).ok()?;
                let rcd = rc.mul(&rd, limits).ok()?;
                let sq_prod_t = rab
                    .pow(2, limits)
                    .ok()?
                    .sub(&rcd.pow(2, limits).ok()?, limits)
                    .ok()?;
                let sq_prod_s = b.push_step(L0Rule::PolyIdentity {
                    target: sq_prod_t.to_expr(),
                    base: Some(prod_ge),
                    ideal_terms: vec![
                        (rb.pow(2, limits).ok()?.to_expr(), ra_eq),
                        (pa.to_expr(), rb_eq),
                        (rd.pow(2, limits).ok()?.neg().to_expr(), rc_eq),
                        (pc.neg().to_expr(), rd_eq),
                    ],
                });
                let rab_nn = b.push_step(L0Rule::MulNonNeg(ra_nn, rb_nn));
                let rcd_nn = b.push_step(L0Rule::MulNonNeg(rc_nn, rd_nn));
                let prod_lin = b.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: rab_nn,
                    rhs_nonneg: rcd_nn,
                    sq_diff: sq_prod_s,
                });

                // `(r_A + r_B)^2 - (r_C + r_D)^2 = (A+B-C-D) + 2*(r_A*r_B - r_C*r_D) + (r_A^2-A) + (r_B^2-B) - (r_C^2-C) - (r_D^2-D)`!
                let c2 = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
                let two_pl = b.push_step(L0Rule::MulNonNeg(c2, prod_lin));
                let comb = b.push_step(L0Rule::AddNonNeg(sum_ge, two_pl));
                let s_ab = ra.add(&rb, limits).ok()?;
                let s_cd = rc.add(&rd, limits).ok()?;
                let sq_sum_t = s_ab
                    .pow(2, limits)
                    .ok()?
                    .sub(&s_cd.pow(2, limits).ok()?, limits)
                    .ok()?;
                let sq_sum_s = b.push_step(L0Rule::PolyIdentity {
                    target: sq_sum_t.to_expr(),
                    base: Some(comb),
                    ideal_terms: vec![
                        (Expr::int(1), ra_eq),
                        (Expr::int(1), rb_eq),
                        (Expr::int(-1), rc_eq),
                        (Expr::int(-1), rd_eq),
                    ],
                });
                let sab_nn = b.push_step(L0Rule::AddNonNeg(ra_nn, rb_nn));
                let scd_nn = b.push_step(L0Rule::AddNonNeg(rc_nn, rd_nn));
                let concl = b.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: sab_nn,
                    rhs_nonneg: scd_nn,
                    sq_diff: sq_sum_s,
                });
                Some(b.finish(concl))
            }
            _ => None,
        }
    }

    let cert = zip_buffalo(
        problem, &sum_cert, &prod_cert, &ea, &eb, &ec, &ed, &pa, &pb, &pc, &pd, limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
