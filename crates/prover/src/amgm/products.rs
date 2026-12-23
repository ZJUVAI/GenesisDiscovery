use super::*;

/// Pure-L0 2-Var Quadratic Shift Product (`(a^2 + b + 3/4)*(b^2 + a + 3/4) >= (2a + 1/2)*(2b + 1/2)`):
/// `a^2 + b + 3/4 = (a - 1/2)^2 + (a + b + 1/2)` and `(a + b + 1/2)^2 - (2a + 1/2)*(2b + 1/2) = (a - b)^2 >= 0`!
pub fn prove_2var_quad_shift_prod(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 2 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let half_r = BigRational::new(BigInt::from(1), BigInt::from(2));
    let three_qtr = BigRational::new(BigInt::from(3), BigInt::from(4));
    let fa = pa
        .pow(2, limits)
        .ok()?
        .add(&pb, limits)
        .ok()?
        .add(&Poly::constant(three_qtr.clone()), limits)
        .ok()?;
    let fb = pb
        .pow(2, limits)
        .ok()?
        .add(&pa, limits)
        .ok()?
        .add(&Poly::constant(three_qtr), limits)
        .ok()?;
    let ga = pa
        .scale(&BigRational::from_integer(BigInt::from(2)))
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let gb = pb
        .scale(&BigRational::from_integer(BigInt::from(2)))
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let exp_diff = fa
        .mul(&fb, limits)
        .ok()?
        .sub(&ga.mul(&gb, limits).ok()?, limits)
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
    let den_c = gdl.mul(&gdr, limits).ok()?.as_constant()?.clone();
    if goal_target != exp_diff.scale(&den_c) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mid = pa
        .add(&pb, limits)
        .ok()?
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let mid_pos = builder.prove_pos(&mid.to_expr())?;
    let sq_a = builder.push_step(L0Rule::SquareNonNeg(
        pa.sub(&Poly::constant(half_r.clone()), limits)
            .ok()?
            .to_expr(),
    ));
    let sq_b = builder.push_step(L0Rule::SquareNonNeg(
        pb.sub(&Poly::constant(half_r), limits).ok()?.to_expr(),
    ));
    let sq_ab = builder.push_step(L0Rule::SquareNonNeg(pa.sub(&pb, limits).ok()?.to_expr()));
    let t1 = builder.push_step(L0Rule::MulNonNeg(sq_a, sq_b));
    let sq_ab_sum = builder.push_step(L0Rule::AddNonNeg(sq_a, sq_b));
    let t2 = builder.push_step(L0Rule::MulNonNeg(mid_pos, sq_ab_sum));
    let s12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
    let sum_all = builder.push_step(L0Rule::AddNonNeg(s12, sq_ab));
    let sc = builder.push_step(L0Rule::ConstPos(den_c));
    let scaled = builder.push_step(L0Rule::MulNonNeg(sc, sum_all));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `abc >= 1 |- (a + 1/(a+1))*(b + 1/(b+1))*(c + 1/(c+1)) >= 27/8` Engine:
/// Uses `4*(a^2 + a + 1)^2 - 9*a*(a + 1)^2 = (a - 1)^2*(4*a^2 + 7*a + 4) >= 0` for each factor,
/// multiplies all 3 to obtain `64*prod(a^2+a+1)^2 >= 729*abc*prod(a+1)^2 >= 729*prod(a+1)^2`,
/// then applies `NonNegSquareDiff`!
pub fn prove_abc_ge_1_recip_prod_27_8(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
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

    let mut prod_num = Poly::one();
    let mut prod_den = Poly::one();
    for p in &pv {
        prod_num = prod_num
            .mul(
                &p.pow(2, limits)
                    .ok()?
                    .add(p, limits)
                    .ok()?
                    .add(&Poly::one(), limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        prod_den = prod_den
            .mul(&p.add(&Poly::one(), limits).ok()?, limits)
            .ok()?;
    }
    let exp_goal = prod_num
        .scale(&c_int(8))
        .sub(&prod_den.scale(&c_int(27)), limits)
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
    let goal_scale = if goal_target == exp_goal {
        c_int(1)
    } else if goal_target.scale(&c_int(8)) == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(8))
    } else {
        return None;
    };

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));

    // Prove `4*(v^2+v+1)^2 >= 9*v*(v+1)^2` for each `v`, then chain product!
    let mut fac_lhs = Vec::with_capacity(3);
    let mut fac_rhs = Vec::with_capacity(3);
    let mut fac_steps = Vec::with_capacity(3);
    for p in &pv {
        let fl = p
            .pow(2, limits)
            .ok()?
            .add(p, limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?
            .pow(2, limits)
            .ok()?
            .scale(&c_int(4));
        let fr = p
            .mul(
                &p.add(&Poly::one(), limits).ok()?.pow(2, limits).ok()?,
                limits,
            )
            .ok()?
            .scale(&c_int(9));
        let sq = builder.push_step(L0Rule::SquareNonNeg(
            p.sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let q = p
            .pow(2, limits)
            .ok()?
            .scale(&c_int(4))
            .add(&p.scale(&c_int(7)), limits)
            .ok()?
            .add(&Poly::constant(c_int(4)), limits)
            .ok()?;
        let q_pos = builder.prove_pos(&q.to_expr())?;
        let pr = builder.push_step(L0Rule::MulNonNeg(sq, q_pos));
        let fs = builder.push_step(L0Rule::PolyIdentity {
            target: fl.sub(&fr, limits).ok()?.to_expr(),
            base: Some(pr),
            ideal_terms: vec![],
        });
        fac_lhs.push(fl);
        fac_rhs.push(fr);
        fac_steps.push(fs);
    }

    let mut cur_l = fac_lhs[0].clone();
    let mut cur_r = fac_rhs[0].clone();
    let mut cur_s = fac_steps[0];
    for i in 1..3 {
        let fl_pos = builder.prove_pos(&fac_lhs[i].to_expr())?;
        let cr_pos = builder.prove_pos(&cur_r.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(cur_s, fl_pos));
        let t2 = builder.push_step(L0Rule::MulNonNeg(cr_pos, fac_steps[i]));
        let sm = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        cur_l = cur_l.mul(&fac_lhs[i], limits).ok()?;
        cur_r = cur_r.mul(&fac_rhs[i], limits).ok()?;
        cur_s = builder.push_step(L0Rule::PolyIdentity {
            target: cur_l.sub(&cur_r, limits).ok()?.to_expr(),
            base: Some(sm),
            ideal_terms: vec![],
        });
    }

    // Add `729 * prod(v+1)^2 * (abc - 1) >= 0`!
    let c729_pd2 = prod_den.pow(2, limits).ok()?.scale(&c_int(729));
    let c729_pd2_pos = builder.prove_pos(&c729_pd2.to_expr())?;
    let tail_s = builder.push_step(L0Rule::MulNonNeg(c729_pd2_pos, abc_ge_1));
    let sum_sq = builder.push_step(L0Rule::AddNonNeg(cur_s, tail_s));
    let eight_pn = prod_num.scale(&c_int(8));
    let c27_pd = prod_den.scale(&c_int(27));
    let sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: eight_pn
            .pow(2, limits)
            .ok()?
            .sub(&c27_pd.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(sum_sq),
        ideal_terms: vec![],
    });
    let eight_pn_pos = builder.prove_pos(&eight_pn.to_expr())?;
    let c27_pd_pos = builder.prove_pos(&c27_pd.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: eight_pn_pos,
        rhs_nonneg: c27_pd_pos,
        sq_diff,
    });
    let concl = if goal_scale == c_int(1) {
        lin_s
    } else {
        let sc = builder.push_step(L0Rule::ConstPos(goal_scale));
        let ms = builder.push_step(L0Rule::MulNonNeg(sc, lin_s));
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(ms),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
