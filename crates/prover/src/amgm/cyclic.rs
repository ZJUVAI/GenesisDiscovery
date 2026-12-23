use super::*;

/// Pure-L0 Unit-Sum Degree-5 Factor SOS (`a+b+c = 1 |- (a+b)^2*(1+2c)*(2a+3c)*(2b+3c) >= 54*a*b*c`):
/// Exact 2-term SOS identity:
///   `2 * [ (a+b)^2*(a+b+3c)*(2a+3c)*(2b+3c) - 54*a*b*c*(a+b+c)^2 ]`
///   `= (3*c + 2*(a+b)) * [ 4*a*b*(3*c - a - b)^2 + 6*c*(a - b)^2*(3*c + a + b) ] >= 0`!
pub fn prove_unit_sum_deg5_factor_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };

    // Match distinguished variable `c = pv[ci]`, pair `(a, b) = (pv[ai], pv[bi])`.
    for ci in 0..3 {
        let ai = (ci + 1) % 3;
        let bi = (ci + 2) % 3;
        let pa = &pv[ai];
        let pb = &pv[bi];
        let pc = &pv[ci];
        let sab = pa.add(pb, limits).ok()?;
        let three_c = pc.scale(&c_int(3));
        let orig_lhs = sab
            .pow(2, limits)
            .ok()?
            .mul(&Poly::one().add(&pc.scale(&c_int(2)), limits).ok()?, limits)
            .ok()?
            .mul(&pa.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .mul(&pb.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?;
        let orig_rhs = pa
            .mul(pb, limits)
            .ok()?
            .mul(pc, limits)
            .ok()?
            .scale(&c_int(54));
        if goal_target != orig_lhs.sub(&orig_rhs, limits).ok()? {
            continue;
        }

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

        let f_out = three_c.add(&sab.scale(&c_int(2)), limits).ok()?;
        let f_out_pos = builder.prove_pos(&f_out.to_expr())?;
        let four_ab_pos =
            builder.prove_pos(&pa.mul(pb, limits).ok()?.scale(&c_int(4)).to_expr())?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            three_c.sub(&sab, limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(four_ab_pos, sq1));

        let six_c_f = pc
            .scale(&c_int(6))
            .mul(&three_c.add(&sab, limits).ok()?, limits)
            .ok()?;
        let six_c_f_pos = builder.prove_pos(&six_c_f.to_expr())?;
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(pa.sub(pb, limits).ok()?.to_expr()));
        let t2 = builder.push_step(L0Rule::MulNonNeg(six_c_f_pos, sq2));
        let sum12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        let prod_sos = builder.push_step(L0Rule::MulNonNeg(f_out_pos, sum12));
        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let base_s = builder.push_step(L0Rule::MulNonNeg(half, prod_sos));

        // Ideal multiplier: `goal_target - homog_poly = -(a+b)^2*(2a+3c)*(2b+3c)*(s1-1) + 54*abc*(s1+1)*(s1-1)`!
        let q1 = sab
            .pow(2, limits)
            .ok()?
            .mul(&pa.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .mul(&pb.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .neg();
        let q2 = orig_rhs
            .mul(&s1.add(&Poly::one(), limits).ok()?, limits)
            .ok()?;
        let q_s1 = q1.add(&q2, limits).ok()?.scale(&c_int(eq_sign));
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(base_s),
            ideal_terms: vec![(q_s1.to_expr(), eq_step)],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 `a*b*c >= 1 |- a+b+c >= (1+a)/(1+b) + (1+b)/(1+c) + (1+c)/(1+a)` Engine:
/// Uses `(2*a*b + c^2)^3 - 27 = (a*b - c^2)^2*(8*a*b + c^2) + 27*(a*b*c - 1)*(a*b*c + 1) >= 0`
/// and cubic `NonNegSquareDiff` -> `2*a*b + c^2 >= 3` -> `a^2*b + b^2*c + c^2*a >= a + b + c`,
/// then `P = (a+b+c+3)*(a*b*c - 1) + (a^2*b + b^2*c + c^2*a - a - b - c) >= 0`!
pub fn prove_abc_ge_1_cyclic_linear_shift(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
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

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let cyc_a2b = pv[0]
        .pow(2, limits)
        .ok()?
        .mul(&pv[1], limits)
        .ok()?
        .add(
            &pv[1].pow(2, limits).ok()?.mul(&pv[2], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2].pow(2, limits).ok()?.mul(&pv[0], limits).ok()?,
            limits,
        )
        .ok()?;
    let exp_goal = s1
        .add(&Poly::constant(c_int(3)), limits)
        .ok()?
        .mul(&abc_m_1, limits)
        .ok()?
        .add(&cyc_a2b.sub(&s1, limits).ok()?, limits)
        .ok()?;
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));
    let c27 = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let abc_p_1_pos = builder.prove_pos(&abc.add(&Poly::one(), limits).ok()?.to_expr())?;
    let c27_abc = builder.push_step(L0Rule::MulPos(c27, abc_p_1_pos));
    let t_abc = builder.push_step(L0Rule::MulNonNeg(c27_abc, abc_ge_1));
    let c3_pos = builder.push_step(L0Rule::ConstPos(c_int(3)));

    let mut cyc_acc: Option<usize> = None;
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let ab = pv[i].mul(&pv[j], limits).ok()?;
        let c2 = pv[k].pow(2, limits).ok()?;
        let lhs_lin = ab.scale(&c_int(2)).add(&c2, limits).ok()?;
        let lhs_lin_pos = builder.prove_pos(&lhs_lin.to_expr())?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&c2, limits).ok()?.to_expr()));
        let w_pos = builder.prove_pos(&ab.scale(&c_int(8)).add(&c2, limits).ok()?.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(sq, w_pos));
        let sum_c = builder.push_step(L0Rule::AddNonNeg(t1, t_abc));
        let cube_diff = lhs_lin
            .pow(3, limits)
            .ok()?
            .sub(&Poly::constant(c_int(27)), limits)
            .ok()?;
        let cube_s = builder.push_step(L0Rule::PolyIdentity {
            target: cube_diff.to_expr(),
            base: Some(sum_c),
            ideal_terms: vec![],
        });
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_lin_pos,
            rhs_nonneg: c3_pos,
            sq_diff: cube_s,
        });
        let vi_pos = builder.prove_pos(&pv[i].to_expr())?;
        let vi_lin = builder.push_step(L0Rule::MulNonNeg(vi_pos, lin_ge));
        cyc_acc = Some(match cyc_acc {
            None => vi_lin,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, vi_lin)),
        });
    }
    let third = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(3),
    )));
    let cyc_ge = builder.push_step(L0Rule::MulNonNeg(third, cyc_acc?));
    let s1_p_3_pos =
        builder.prove_pos(&s1.add(&Poly::constant(c_int(3)), limits).ok()?.to_expr())?;
    let head_ge = builder.push_step(L0Rule::MulNonNeg(s1_p_3_pos, abc_ge_1));
    let total = builder.push_step(L0Rule::AddNonNeg(head_ge, cyc_ge));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-Var Cyclic Cube Product (`(a+b)^3*(b+c)^3*(c+d)^3*(d+a)^3 >= 16*a^2*b^2*c^2*d^2*(a+b+c+d)^4`):
/// Let `u = a+c, v = b+d, p = a*c, q = b*d`.
/// 1. `(a+b)*(b+c)*(c+d)*(d+a) = (p*v + q*u)*(u + v) + (p - q)^2 >= (p*v + q*u)*(u + v)`.
/// 2. `(p*v + q*u)^3 - 16*p^2*q^2*(u + v) = (p*v + q*u)*(p*v - q*u)^2 + 4*p^2*q*u*(b - d)^2 + 4*p*q^2*v*(a - c)^2 >= 0`!
pub fn prove_4var_cyclic_cube_prod(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 4 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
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
    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let s4 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?;
    let prod4 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .mul(&pv[1].add(&pv[2], limits).ok()?, limits)
        .ok()?
        .mul(&pv[2].add(&pv[3], limits).ok()?, limits)
        .ok()?
        .mul(&pv[3].add(&pv[0], limits).ok()?, limits)
        .ok()?;
    let abcd = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?;
    let exp_lhs = prod4.pow(3, limits).ok()?;
    let exp_rhs = abcd
        .pow(2, limits)
        .ok()?
        .mul(&s4.pow(4, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(16));
    let exp_goal = exp_lhs.sub(&exp_rhs, limits).ok()?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let u = pv[0].add(&pv[2], limits).ok()?;
    let v = pv[1].add(&pv[3], limits).ok()?;
    let p = pv[0].mul(&pv[2], limits).ok()?;
    let q = pv[1].mul(&pv[3], limits).ok()?;
    let pv_qu = p
        .mul(&v, limits)
        .ok()?
        .add(&q.mul(&u, limits).ok()?, limits)
        .ok()?;
    let pv_qu_pos = builder.prove_pos(&pv_qu.to_expr())?;
    let base_prod = pv_qu.mul(&s4, limits).ok()?;

    // 1. `prod4^3 - base_prod^3 = (p - q)^2 * (prod4^2 + prod4*base_prod + base_prod^2) >= 0`!
    let sq_pq = builder.push_step(L0Rule::SquareNonNeg(p.sub(&q, limits).ok()?.to_expr()));
    let geom3 = geom_sum_poly(&prod4, &base_prod, 3, limits)?;
    let geom3_pos = prove_geom_sum_pos(&mut builder, &prod4, &base_prod, 3, &geom3)?;
    let part1 = builder.push_step(L0Rule::MulNonNeg(sq_pq, geom3_pos));

    // 2. `(p*v + q*u)^3 - 16*p^2*q^2*(u+v) = (p*v+q*u)*(p*v-q*u)^2 + 4*p^2*q*u*(b-d)^2 + 4*p*q^2*v*(a-c)^2 >= 0`!
    let sq_pvqu = builder.push_step(L0Rule::SquareNonNeg(
        p.mul(&v, limits)
            .ok()?
            .sub(&q.mul(&u, limits).ok()?, limits)
            .ok()?
            .to_expr(),
    ));
    let t_a = builder.push_step(L0Rule::MulNonNeg(pv_qu_pos, sq_pvqu));
    let w_bd = p
        .pow(2, limits)
        .ok()?
        .mul(&q, limits)
        .ok()?
        .mul(&u, limits)
        .ok()?
        .scale(&c_int(4));
    let w_bd_pos = builder.prove_pos(&w_bd.to_expr())?;
    let sq_bd = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[3], limits).ok()?.to_expr(),
    ));
    let t_b = builder.push_step(L0Rule::MulNonNeg(w_bd_pos, sq_bd));
    let w_ac = p
        .mul(&q.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&v, limits)
        .ok()?
        .scale(&c_int(4));
    let w_ac_pos = builder.prove_pos(&w_ac.to_expr())?;
    let sq_ac = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let t_c = builder.push_step(L0Rule::MulNonNeg(w_ac_pos, sq_ac));
    let t_ab = builder.push_step(L0Rule::AddNonNeg(t_a, t_b));
    let t_abc = builder.push_step(L0Rule::AddNonNeg(t_ab, t_c));

    let s4_3_pos = builder.prove_pos(&s4.pow(3, limits).ok()?.to_expr())?;
    let part2 = builder.push_step(L0Rule::MulNonNeg(s4_3_pos, t_abc));
    let total = builder.push_step(L0Rule::AddNonNeg(part1, part2));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
