use super::*;

/// Pure-L0 Strict 2-Var Radical AM-GM (`a^2 + b^2 + 1 > a*sqrt(b^2+1) + b*sqrt(a^2+1)`).
pub fn prove_strict_2var_sqrt_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 2
        || !matches!(
            problem.goal.op,
            RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le
        )
    {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (big_side, small_side) = match problem.goal.op {
        RelOp::Gt | RelOp::Ge
            if !problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() =>
        {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Lt | RelOp::Le
            if !problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() =>
        {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let a2_1 = pa.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
    let b2_1 = pb.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
    let (bn, bd) = Poly::rational_from_expr(big_side, limits).ok()?;
    if bd != Poly::one() || bn != pa.pow(2, limits).ok()?.add(&b2_1, limits).ok()? {
        return None;
    }
    let rads = small_side.sqrt_radicands();
    if rads.len() != 2 {
        return None;
    }
    let mut ra_rad = None;
    let mut rb_rad = None;
    for r in &rads {
        let rp = Poly::from_expr(r, limits).ok()?;
        if rp == a2_1 {
            ra_rad = Some(r.clone());
        } else if rp == b2_1 {
            rb_rad = Some(r.clone());
        }
    }
    let (ra_rad, rb_rad) = (ra_rad?, rb_rad?);

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let a2_1_pos = builder.prove_pos(&a2_1.to_expr())?;
    let b2_1_pos = builder.prove_pos(&b2_1.to_expr())?;
    builder.radical_lifts.push(RadicalLift {
        var: "__sa".into(),
        radicand: ra_rad.clone(),
        nonneg_step: a2_1_pos,
        degree: 2,
    });
    builder.radical_lifts.push(RadicalLift {
        var: "__sb".into(),
        radicand: rb_rad.clone(),
        nonneg_step: b2_1_pos,
        degree: 2,
    });
    let ra_pos = builder.push_step(L0Rule::RadicalNonNeg(0));
    let ra_eq = builder.push_step(L0Rule::RadicalEq(0));
    let rb_pos = builder.push_step(L0Rule::RadicalNonNeg(1));
    let rb_eq = builder.push_step(L0Rule::RadicalEq(1));
    let pra = Poly::var("__sa");
    let prb = Poly::var("__sb");
    builder.pos_steps.insert(pra.clone(), ra_pos);
    builder.pos_steps.insert(prb.clone(), rb_pos);

    let small_lifted = small_side
        .replace_frac_power(&ra_rad, 2, "__sa")
        .replace_frac_power(&rb_rad, 2, "__sb");
    if small_lifted.has_radicals() {
        return None;
    }
    let (sn, sd) = Poly::rational_from_expr(&small_lifted, limits).ok()?;
    let exp_small = pa
        .mul(&prb, limits)
        .ok()?
        .add(&pb.mul(&pra, limits).ok()?, limits)
        .ok()?;
    if sd != Poly::one() || sn != exp_small {
        return None;
    }

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let goal_target = bn.sub(&sn, limits).ok()?;
    let a_p_rb = pa.add(&prb, limits).ok()?;
    let b_p_ra = pb.add(&pra, limits).ok()?;
    let a_m_rb = pa.sub(&prb, limits).ok()?;
    let b_m_ra = pb.sub(&pra, limits).ok()?;
    let mult_p = a_p_rb
        .pow(2, limits)
        .ok()?
        .add(&b_p_ra.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let mult_pos = builder.prove_pos(&mult_p.to_expr())?;
    let cross = a_m_rb
        .mul(&b_p_ra, limits)
        .ok()?
        .sub(&b_m_ra.mul(&a_p_rb, limits).ok()?, limits)
        .ok()?;
    let four_pos = builder.push_step(L0Rule::ConstPos(c_int(4)));
    let sq_cross = builder.push_step(L0Rule::SquareNonNeg(cross.to_expr()));
    let strict_base = builder.push_step(L0Rule::AddNonNeg(four_pos, sq_cross));
    let gap = mult_p
        .mul(&goal_target, limits)
        .ok()?
        .sub(
            &Poly::constant(c_int(4))
                .add(&cross.pow(2, limits).ok()?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let ra_eq_p = pra.pow(2, limits).ok()?.sub(&a2_1, limits).ok()?;
    let rb_eq_p = prb.pow(2, limits).ok()?.sub(&b2_1, limits).ok()?;
    let (qa, rem1) = div_rem_by_monic_r_pow(&gap, &ra_eq_p, "__sa", 2, limits)?;
    let (qb, rem2) = div_rem_by_monic_r_pow(&rem1, &rb_eq_p, "__sb", 2, limits)?;
    if !rem2.is_zero() {
        return None;
    }
    let mut ideal_terms = Vec::new();
    if !qa.is_zero() {
        ideal_terms.push((qa.to_expr(), ra_eq));
    }
    if !qb.is_zero() {
        ideal_terms.push((qb.to_expr(), rb_eq));
    }
    let prod_s = builder.push_step(L0Rule::PolyIdentity {
        target: mult_p.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(strict_base),
        ideal_terms,
    });
    let div_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_s,
        pos_factor_step: mult_pos,
        quotient: goal_target.to_expr(),
    });
    let concl = if matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        builder.push_step(L0Rule::WeakenGtToGe(div_s))
    } else {
        div_s
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Hölder + `e_2 >= 3` Engine (`ab+bc+ca >= 3 |- sum a/sqrt(a+b) >= 3/sqrt(2)`).
pub fn prove_holder_e2_ge_3_sqrt(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le if problem.goal.rhs.has_radicals() => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let e2_p = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let e2_m_3 = e2_p.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let e2_idx = problem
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
            (d == e2_m_3).then_some(idx)
        })?;

    let (r_sq_n, r_sq_d) = extract_expr_square(rhs_side, limits)?;
    if r_sq_n.scale(&c_int(2)) != r_sq_d.scale(&c_int(9)) {
        return None;
    }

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
        let dp = Poly::from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            if np == pv[i] && dp == pv[i].add(&pv[j], limits).ok()? && matched[i].is_none() {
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
    let e2_ge_3 = builder.push_step(L0Rule::Assume(e2_idx));

    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let rad_pos = builder.prove_pos(rad)?;
        let rv = format!("__he{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: rad_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        builder.nonneg_steps.insert(r_p.clone(), rp);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![rad.clone()]), rp));
        builder.denom_guards.push((Expr::Var(rv), rp));
        r_polys.push(r_p);
        r_pos.push(rp);
        r_eqs.push(re);
    }

    let two_pos = builder.prove_pos(&Expr::int(2))?;
    let l2_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__hec2".into(),
        radicand: Expr::int(2),
        nonneg_step: two_pos,
        degree: 2,
    });
    let r2_pos = builder.push_step(L0Rule::RadicalNonNeg(l2_idx));
    let r2_eq = builder.push_step(L0Rule::RadicalEq(l2_idx));
    let pr2 = Poly::var("__hec2");
    builder.pos_steps.insert(pr2.clone(), r2_pos);
    builder
        .denom_guards
        .push((Expr::Call("sqrt".into(), vec![Expr::int(2)]), r2_pos));
    builder
        .denom_guards
        .push((Expr::Var("__hec2".into()), r2_pos));

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let big_l = pv[0]
        .mul(&pv[0].add(&pv[1], limits).ok()?, limits)
        .ok()?
        .add(
            &pv[1].mul(&pv[1].add(&pv[2], limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2].mul(&pv[2].add(&pv[0], limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?;
    let s1_l = s1.mul(&big_l, limits).ok()?;
    let s1_l_pos = builder.prove_pos(&s1_l.to_expr())?;
    let lu_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__heu".into(),
        radicand: s1_l.to_expr(),
        nonneg_step: s1_l_pos,
        degree: 2,
    });
    let u_pos = builder.push_step(L0Rule::RadicalNonNeg(lu_idx));
    let u_eq = builder.push_step(L0Rule::RadicalEq(lu_idx));
    let pu = Poly::var("__heu");
    builder.pos_steps.insert(pu.clone(), u_pos);

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if gl.has_radicals() || gr.has_radicals() {
        return None;
    }
    if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
        return None;
    }

    let r_prod = r_polys[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?;
    let s_num = pv[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?
        .add(
            &pv[1]
                .mul(&r_polys[2], limits)
                .ok()?
                .mul(&r_polys[0], limits)
                .ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2]
                .mul(&r_polys[0], limits)
                .ok()?
                .mul(&r_polys[1], limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let mut sum_h: Option<usize> = None;
    let mut sum_h_p = Poly::zero();
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let w_i = pv[i]
            .mul(&r_polys[j], limits)
            .ok()?
            .mul(&r_polys[k], limits)
            .ok()?;
        let w_pos = builder.prove_pos(&w_i.to_expr())?;
        let ru_m_l = r_polys[i].mul(&pu, limits).ok()?.sub(&big_l, limits).ok()?;
        let ru_p_2l = r_polys[i]
            .mul(&pu, limits)
            .ok()?
            .add(&big_l.scale(&c_int(2)), limits)
            .ok()?;
        let sq_i = builder.push_step(L0Rule::SquareNonNeg(ru_m_l.to_expr()));
        let fac_pos = builder.prove_pos(&ru_p_2l.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(w_pos, sq_i));
        let t2 = builder.push_step(L0Rule::MulNonNeg(t1, fac_pos));
        let tp = w_i
            .mul(&ru_m_l.pow(2, limits).ok()?, limits)
            .ok()?
            .mul(&ru_p_2l, limits)
            .ok()?;
        sum_h_p = sum_h_p.add(&tp, limits).ok()?;
        sum_h = Some(match sum_h {
            None => t2,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t2)),
        });
    }
    let sum_h_s = sum_h?;

    let two_l2 = big_l.pow(2, limits).ok()?.scale(&c_int(2));
    let two_l2_pos = builder.prove_pos(&two_l2.to_expr())?;
    let lin_h = big_l
        .mul(&s_num, limits)
        .ok()?
        .sub(
            &r_prod.mul(&s1, limits).ok()?.mul(&pu, limits).ok()?,
            limits,
        )
        .ok()?;
    let prod_h = two_l2.mul(&lin_h, limits).ok()?;
    let gap_h = prod_h.sub(&sum_h_p, limits).ok()?;
    let u_eq_p = pu.pow(2, limits).ok()?.sub(&s1_l, limits).ok()?;
    let (qu, mut rem_h) = div_rem_by_monic_r_pow(&gap_h, &u_eq_p, "__heu", 2, limits)?;
    let mut ideal_h = Vec::new();
    if !qu.is_zero() {
        ideal_h.push((qu.to_expr(), u_eq));
    }
    for i in 0..3 {
        let j = (i + 1) % 3;
        let ri_eq_p = r_polys[i]
            .pow(2, limits)
            .ok()?
            .sub(&pv[i].add(&pv[j], limits).ok()?, limits)
            .ok()?;
        let (qi, nr) = div_rem_by_monic_r_pow(&rem_h, &ri_eq_p, &format!("__he{i}"), 2, limits)?;
        if !qi.is_zero() {
            ideal_h.push((qi.to_expr(), r_eqs[i]));
        }
        rem_h = nr;
    }
    if !rem_h.is_zero() {
        return None;
    }
    let h_scaled = builder.push_step(L0Rule::PolyIdentity {
        target: prod_h.to_expr(),
        base: Some(sum_h_s),
        ideal_terms: ideal_h,
    });
    let lin_h_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: h_scaled,
        pos_factor_step: two_l2_pos,
        quotient: lin_h.to_expr(),
    });

    let conj_h = big_l
        .mul(&s_num, limits)
        .ok()?
        .add(
            &r_prod.mul(&s1, limits).ok()?.mul(&pu, limits).ok()?,
            limits,
        )
        .ok()?;
    let conj_h_pos = builder.prove_pos(&conj_h.to_expr())?;
    let sq_h = builder.push_step(L0Rule::MulNonNeg(lin_h_s, conj_h_pos));
    let two_s_sq = s_num.pow(2, limits).ok()?.scale(&c_int(2));
    let nine_r2 = r_prod.pow(2, limits).ok()?.scale(&c_int(9));

    let sq_s3 = builder.push_step(L0Rule::SquareNonNeg(
        s1.sub(&Poly::constant(c_int(3)), limits).ok()?.to_expr(),
    ));
    let two_s_p_3 = s1
        .scale(&c_int(2))
        .add(&Poly::constant(c_int(3)), limits)
        .ok()?;
    let two_s_p_3_pos = builder.prove_pos(&two_s_p_3.to_expr())?;
    let p_a = builder.push_step(L0Rule::MulNonNeg(sq_s3, two_s_p_3_pos));
    let c9 = builder.push_step(L0Rule::ConstPos(c_int(9)));
    let p_b = builder.push_step(L0Rule::MulNonNeg(c9, e2_ge_3));
    let p_ab = builder.push_step(L0Rule::AddNonNeg(p_a, p_b));

    let c2 = builder.push_step(L0Rule::ConstPos(c_int(2)));
    let two_sq_h = builder.push_step(L0Rule::MulNonNeg(c2, sq_h));
    let l_r2 = big_l.mul(&r_prod.pow(2, limits).ok()?, limits).ok()?;
    let l_r2_pos = builder.prove_pos(&l_r2.to_expr())?;
    let scaled_ab = builder.push_step(L0Rule::MulNonNeg(l_r2_pos, p_ab));
    let comb_s = builder.push_step(L0Rule::AddNonNeg(two_sq_h, scaled_ab));

    let l2_p = big_l.pow(2, limits).ok()?;
    let l2_pos = builder.prove_pos(&l2_p.to_expr())?;
    let sq_goal = two_s_sq.sub(&nine_r2, limits).ok()?;
    let u_ideal_q = r_prod
        .pow(2, limits)
        .ok()?
        .mul(&s1.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let comb_id = builder.push_step(L0Rule::PolyIdentity {
        target: l2_p.mul(&sq_goal, limits).ok()?.to_expr(),
        base: Some(comb_s),
        ideal_terms: vec![(u_ideal_q.to_expr(), u_eq)],
    });
    let sq_goal_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: comb_id,
        pos_factor_step: l2_pos,
        quotient: sq_goal.to_expr(),
    });

    let r2_s = pr2.mul(&s_num, limits).ok()?;
    let three_r = r_prod.scale(&c_int(3));
    let r2_s_pos = builder.prove_pos(&r2_s.to_expr())?;
    let three_r_pos = builder.prove_pos(&three_r.to_expr())?;
    let sq_diff_r2 = builder.push_step(L0Rule::PolyIdentity {
        target: r2_s
            .pow(2, limits)
            .ok()?
            .sub(&three_r.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(sq_goal_s),
        ideal_terms: vec![(s_num.pow(2, limits).ok()?.to_expr(), r2_eq)],
    });
    let lin_final = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: r2_s_pos,
        rhs_nonneg: three_r_pos,
        sq_diff: sq_diff_r2,
    });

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
    let lin_poly = r2_s.sub(&three_r, limits).ok()?;
    let concl = if goal_target == lin_poly {
        lin_final
    } else {
        let r2_lin = builder.push_step(L0Rule::MulNonNeg(r2_pos, lin_final));
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(r2_lin),
            ideal_terms: vec![(s_num.neg().to_expr(), r2_eq)],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
