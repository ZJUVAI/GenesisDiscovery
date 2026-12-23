use super::*;

/// Pure-L0 `sum sqrt(a^3 / (a^3 + (b+c)^3)) >= 1` Engine:
/// Proves `sqrt(a^3 / (a^3 + (b+c)^3)) >= a^2 / (a^2 + b^2 + c^2)` via:
///   `(2*a^2 + (b+c)^2)^2 - 4*a*(a^3 + (b+c)^3) = (b+c)^2*(2*a - b - c)^2 >= 0`
///   and `2*(a^2+b^2+c^2) - (2*a^2 + (b+c)^2) = (b - c)^2 >= 0`!
pub fn prove_sqrt_ratio_cube_lower(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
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
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let a3 = pv[i].pow(3, limits).ok()?;
            let bc3 = pv[j].add(&pv[k], limits).ok()?.pow(3, limits).ok()?;
            if rn == a3 && rd == a3.add(&bc3, limits).ok()? && matched[i].is_none() {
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
    let s2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let s2_pos = builder.prove_pos(&s2.to_expr())?;

    let mut r_polys = Vec::with_capacity(3);
    let mut local_ge = Vec::with_capacity(3); // `S2 * r_i - v_i^2 >= 0`
    for (i, rad) in rads.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        if !builder.guard_all_denominators(rad) {
            return None;
        }
        let a3 = pv[i].pow(3, limits).ok()?;
        let bc = pv[j].add(&pv[k], limits).ok()?;
        let den_p = a3.add(&bc.pow(3, limits).ok()?, limits).ok()?;
        let a3_pos = builder.prove_pos(&a3.to_expr())?;
        let den_pos = builder.prove_pos(&den_p.to_expr())?;
        let rv = format!("__src{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: a3_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);

        // `4*den_p * ((S2*r_i)^2 - v_i^4) = 4*S2^2*(den_p*r_i^2 - v_i^3) + v_i^3 * [ (2*S2 + (2*a^2+(b+c)^2))*(b-c)^2 + (b+c)^2*(2*a-b-c)^2 ] >= 0`!
        let mid_p = pv[i]
            .pow(2, limits)
            .ok()?
            .scale(&c_int(2))
            .add(&bc.pow(2, limits).ok()?, limits)
            .ok()?;
        let sum_fac = s2.scale(&c_int(2)).add(&mid_p, limits).ok()?;
        let sum_fac_pos = builder.prove_pos(&sum_fac.to_expr())?;
        let sq_bc = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&pv[k], limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(sum_fac_pos, sq_bc));
        let sq_2a = builder.push_step(L0Rule::SquareNonNeg(
            bc.mul(&pv[i].scale(&c_int(2)).sub(&bc, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        ));
        let t12 = builder.push_step(L0Rule::AddNonNeg(t1, sq_2a));
        let base_s = builder.push_step(L0Rule::MulNonNeg(a3_pos, t12));

        let s2_r = s2.mul(&r_p, limits).ok()?;
        let v2 = pv[i].pow(2, limits).ok()?;
        let sq_diff_p = s2_r
            .pow(2, limits)
            .ok()?
            .sub(&v2.pow(2, limits).ok()?, limits)
            .ok()?;
        let four_den = den_p.scale(&c_int(4));
        let c4 = builder.push_step(L0Rule::ConstPos(c_int(4)));
        let four_den_pos = builder.push_step(L0Rule::MulPos(c4, den_pos));
        let prod_sq = builder.push_step(L0Rule::PolyIdentity {
            target: four_den.mul(&sq_diff_p, limits).ok()?.to_expr(),
            base: Some(base_s),
            ideal_terms: vec![(s2.pow(2, limits).ok()?.scale(&c_int(4)).to_expr(), re)],
        });
        let sq_diff_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_sq,
            pos_factor_step: four_den_pos,
            quotient: sq_diff_p.to_expr(),
        });
        let s2_r_pos = builder.push_step(L0Rule::MulPos(s2_pos, rp));
        let v2_pos = builder.prove_pos(&v2.to_expr())?;
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: s2_r_pos,
            rhs_nonneg: v2_pos,
            sq_diff: sq_diff_s,
        });
        r_polys.push(r_p);
        local_ge.push(lin_ge);
    }

    let s01 = builder.push_step(L0Rule::AddNonNeg(local_ge[0], local_ge[1]));
    let s012 = builder.push_step(L0Rule::AddNonNeg(s01, local_ge[2]));
    let goal_diff = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: s2.mul(&goal_diff, limits).ok()?.to_expr(),
        base: Some(s012),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: s2_pos,
        quotient: goal_diff.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `a+b+c = 1 |- a^2 + b^2 + c^2 + 2*sqrt(3*a*b*c) <= 1` Engine:
/// Uses `1 - (a^2+b^2+c^2) = 2*(ab+bc+ca) - (a+b+c+1)*(a+b+c-1)` and
/// `(ab+bc+ca)^2 - 3*abc = (1/2)*sum(ab-bc)^2 - 3*abc*(a+b+c-1) >= 0` -> `NonNegSquareDiff`!
pub fn prove_unit_sum_sqrt3_abc(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (rad_side, rhs_side) = match problem.goal.op {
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
        != Some(c_int(1))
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

    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let three_abc = abc.scale(&c_int(3));
    let rads = rad_side.sqrt_radicands();
    if rads.len() != 1 || Poly::from_expr(&rads[0], limits).ok()? != three_abc {
        return None;
    }
    let lifted = rad_side.replace_frac_power(&rads[0], 2, "__u3abc");
    if lifted.has_radicals() {
        return None;
    }
    let pr = Poly::var("__u3abc");
    let s2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let exp_lhs = s2.add(&pr.scale(&c_int(2)), limits).ok()?;
    if Poly::from_expr(&lifted, limits).ok()? != exp_lhs {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));
    let three_abc_pos = builder.prove_pos(&three_abc.to_expr())?;
    builder.radical_lifts.push(RadicalLift {
        var: "__u3abc".into(),
        radicand: rads[0].clone(),
        nonneg_step: three_abc_pos,
        degree: 2,
    });
    let r_pos = builder.push_step(L0Rule::RadicalNonNeg(0));
    let r_eq = builder.push_step(L0Rule::RadicalEq(0));

    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let sq1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq12, sq3));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_all));
    let sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: e2
            .pow(2, limits)
            .ok()?
            .sub(&pr.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(half_sq),
        ideal_terms: vec![
            (three_abc.scale(&c_int(eq_sign)).to_expr(), eq_step),
            (Expr::int(-1), r_eq),
        ],
    });
    let e2_ge_r = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: e2_pos,
        rhs_nonneg: r_pos,
        sq_diff,
    });
    let c2 = builder.push_step(L0Rule::ConstPos(c_int(2)));
    let two_diff = builder.push_step(L0Rule::MulNonNeg(c2, e2_ge_r));
    let goal_target = Poly::one().sub(&exp_lhs, limits).ok()?;
    let q_s1 = s1.add(&Poly::one(), limits).ok()?.scale(&c_int(-eq_sign));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(two_diff),
        ideal_terms: vec![(q_s1.to_expr(), eq_step)],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
