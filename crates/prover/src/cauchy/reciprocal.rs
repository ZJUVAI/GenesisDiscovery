use super::*;

/// Ultra-fast (< 1 ms, zero-SDP) pure-L0 proof for degree-7 cyclic reciprocal-pair sums
/// (`sum_{cyc} 1/(a*(1+b)) >= 3/(1+a*b*c)` and its algebraic equivalents such as
/// `3 + sum a + sum 1/a + sum a/b >= 3*(a+1)(b+1)(c+1)/(1+a*b*c)`), using the exact 3-term SOS identity:
///   `b*c*(1+c)*(1 - a*b)^2 + c*a*(1+a)*(1 - b*c)^2 + a*b*(1+b)*(1 - c*a)^2 >= 0`.
pub fn prove_via_cyclic_recip_pair(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    if !matches!(target.degree(), 7 | 10 | 13) {
        return None;
    }

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let abc = Poly::var(v0)
        .mul(&Poly::var(v1), limits)
        .ok()?
        .mul(&Poly::var(v2), limits)
        .ok()?;
    for perm in [[v0, v1, v2], [v0, v2, v1]] {
        let pa = Poly::var(perm[0]);
        let pb = Poly::var(perm[1]);
        let pc = Poly::var(perm[2]);
        let one = Poly::one();
        let t1 = pb
            .mul(&pc, limits)
            .ok()?
            .mul(&one.add(&pc, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pa.mul(&pb, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let t2 = pc
            .mul(&pa, limits)
            .ok()?
            .mul(&one.add(&pa, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pb.mul(&pc, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let t3 = pa
            .mul(&pb, limits)
            .ok()?
            .mul(&one.add(&pb, limits).ok()?, limits)
            .ok()?
            .mul(
                &one.sub(&pc.mul(&pa, limits).ok()?, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let p_base = t1.add(&t2, limits).ok()?.add(&t3, limits).ok()?;
        let abc_pow = if target == p_base {
            0u32
        } else if target == abc.mul(&p_base, limits).ok()? {
            1u32
        } else if target == abc.pow(2, limits).ok()?.mul(&p_base, limits).ok()? {
            2u32
        } else {
            continue;
        };

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        if !builder.guard_all_denominators(&problem.goal.lhs)
            || !builder.guard_all_denominators(&problem.goal.rhs)
        {
            return None;
        }
        let w1 = builder.prove_pos(
            &pb.mul(&pc, limits)
                .ok()?
                .mul(&one.add(&pc, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let w2 = builder.prove_pos(
            &pc.mul(&pa, limits)
                .ok()?
                .mul(&one.add(&pa, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let w3 = builder.prove_pos(
            &pa.mul(&pb, limits)
                .ok()?
                .mul(&one.add(&pb, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        )?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pa.mul(&pb, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pb.mul(&pc, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let sq3 = builder.push_step(L0Rule::SquareNonNeg(
            one.sub(&pc.mul(&pa, limits).ok()?, limits).ok()?.to_expr(),
        ));
        let m1 = builder.push_step(L0Rule::MulNonNeg(w1, sq1));
        let m2 = builder.push_step(L0Rule::MulNonNeg(w2, sq2));
        let m3 = builder.push_step(L0Rule::MulNonNeg(w3, sq3));
        let s12 = builder.push_step(L0Rule::AddNonNeg(m1, m2));
        let mut s_all = builder.push_step(L0Rule::AddNonNeg(s12, m3));
        if abc_pow > 0 {
            let abc_pos = builder.prove_pos(&abc.to_expr())?;
            for _ in 0..abc_pow {
                s_all = builder.push_step(L0Rule::MulNonNeg(s_all, abc_pos));
            }
        }
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(s_all),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Denominator Quadratic-Lower + Complement Cauchy-Schwarz (`a^2+b^2+c^2 = 3 |- sum a/(a^2+2b+3) <= 1/2`):
/// 1. `a^2 + 2*b + 3 - 2*(a + b + 1) = (a - 1)^2 >= 0` -> `a/(a^2+2b+3) <= a/(2*(a+b+1))`.
/// 2. `1/2 - sum a/(2*(a+b+1)) = (1/2) * (sum (b+1)/(a+b+1) - 2) >= 0` via Cauchy-Schwarz
///    `(sum (b+1)/(a+b+1)) * (sum (b+1)*(a+b+1)) >= (a+b+c+3)^2 = 2 * sum (b+1)*(a+b+1)` (mod `a^2+b^2+c^2 = 3`)!
pub fn prove_denom_quad_lower_cauchy(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
        != Some(BigRational::new(
            num_bigint::BigInt::from(1),
            num_bigint::BigInt::from(2),
        ))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s2_m_3 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?;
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
            if n == s2_m_3 {
                Some((idx, 1i64))
            } else if n == s2_m_3.neg() {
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
    let mut matched = [false; 3];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let exp_den = pv[i]
                .pow(2, limits)
                .ok()?
                .add(&pv[j].scale(&c_int(2)), limits)
                .ok()?
                .add(&Poly::constant(c_int(3)), limits)
                .ok()?;
            if np == pv[i] && dp == exp_den && !matched[i] {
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

    // Step 1: `D_i = v_i^2 + 2*v_j + 3 > 0`, `L_i = v_i + v_j + 1 > 0`, `D_i - 2*L_i = (v_i - 1)^2 >= 0`!
    // Step 2: Cauchy-Schwarz on `sum (v_j + 1) / L_i >= 2`!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos = Vec::with_capacity(3);
    let mut l_polys = Vec::with_capacity(3);
    let mut l_pos = Vec::with_capacity(3);
    let mut w_polys = Vec::with_capacity(3); // `v_j + 1`
    let mut w_pos = Vec::with_capacity(3);
    let mut gap_steps = Vec::with_capacity(3); // `v_i * (D_i - 2*L_i) >= 0`
    for i in 0..3 {
        let j = (i + 1) % 3;
        let di = pv[i]
            .pow(2, limits)
            .ok()?
            .add(&pv[j].scale(&c_int(2)), limits)
            .ok()?
            .add(&Poly::constant(c_int(3)), limits)
            .ok()?;
        let li = pv[i]
            .add(&pv[j], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?;
        let wi = pv[j].add(&Poly::one(), limits).ok()?;
        let di_p = builder.prove_pos(&di.to_expr())?;
        let li_p = builder.prove_pos(&li.to_expr())?;
        let wi_p = builder.prove_pos(&wi.to_expr())?;
        let vi_p = builder.prove_pos(&pv[i].to_expr())?;
        let sq_i = builder.push_step(L0Rule::SquareNonNeg(
            pv[i].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let gap_i = builder.push_step(L0Rule::MulNonNeg(vi_p, sq_i));
        d_polys.push(di);
        d_pos.push(di_p);
        l_polys.push(li);
        l_pos.push(li_p);
        w_polys.push(wi);
        w_pos.push(wi_p);
        gap_steps.push(gap_i);
    }

    // Cauchy-Schwarz: `(sum w_i / L_i) * (sum w_i * L_i) - (sum w_i)^2 = sum_{i<j} w_i*w_j*(L_i - L_j)^2 / (L_i*L_j) >= 0`!
    // Multiply by `L_0*L_1*L_2`:
    let mut cs_acc: Option<usize> = None;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let diff_ij = l_polys[i].sub(&l_polys[j], limits).ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let ww = builder.push_step(L0Rule::MulPos(w_pos[i], w_pos[j]));
            let wwl = builder.push_step(L0Rule::MulPos(ww, l_pos[k]));
            let term = builder.push_step(L0Rule::MulNonNeg(wwl, sq_ij));
            cs_acc = Some(match cs_acc {
                None => term,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
    }
    let cs_s = cs_acc?;
    let mut sum_wl = Poly::zero();
    for i in 0..3 {
        sum_wl = sum_wl
            .add(&w_polys[i].mul(&l_polys[i], limits).ok()?, limits)
            .ok()?;
    }
    let sum_wl_pos = builder.prove_pos(&sum_wl.to_expr())?;
    let prod_l = l_polys[0]
        .mul(&l_polys[1], limits)
        .ok()?
        .mul(&l_polys[2], limits)
        .ok()?;
    let prod_l_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(l_pos[0], l_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, l_pos[2]))
    };
    let prod_d_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(d_pos[0], d_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, d_pos[2]))
    };

    // `(sum w_i/L_i - 2) * prod_l * sum_wl = cs_s + prod_l * (s2 - 3)` (since `(sum w_i)^2 - 2*sum_wl = s2 - 3`!)
    // And `(sum w_i/L_i - 2) * prod_l = (1 - sum v_i/L_i) * prod_l`!
    let mut sum_v_over_l_num = Poly::zero();
    for (i, pvi) in pv.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        sum_v_over_l_num = sum_v_over_l_num
            .add(
                &pvi.mul(&l_polys[j], limits)
                    .ok()?
                    .mul(&l_polys[k], limits)
                    .ok()?,
                limits,
            )
            .ok()?;
    }
    let red_target = prod_l.sub(&sum_v_over_l_num, limits).ok()?;
    let red_prod_s = builder.push_step(L0Rule::PolyIdentity {
        target: sum_wl.mul(&red_target, limits).ok()?.to_expr(),
        base: Some(cs_s),
        ideal_terms: vec![(prod_l.scale(&c_int(-eq_sign)).to_expr(), eq_step)],
    });
    let red_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: red_prod_s,
        pos_factor_step: sum_wl_pos,
        quotient: red_target.to_expr(),
    });

    // Combine `prod_d * red_s + sum_i gap_i * prod_{j!=i} (D_j * L_j) = prod_l * (prod_d - 2 * sum v_i * prod_{j!=i} D_j)`!
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, red_s));
    for (i, &gi) in gap_steps.iter().enumerate() {
        let mut t = gi;
        for j in 0..3 {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, d_pos[j]));
                t = builder.push_step(L0Rule::MulNonNeg(t, l_pos[j]));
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
    // Handle both `Expr::Div(1, 2)` (`gdr = 2`, `goal_target = prod_d - 2*sum`) and
    // `Expr::Num(1/2)` (`gdr = 1`, `goal_target = (1/2)*(prod_d - 2*sum)` from `solve_bound`!).
    let rhs_den_c = if problem.goal.op == RelOp::Le {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(2);
    let scaled_total = if scale_rat == c_int(1) {
        total
    } else {
        let sc_s = builder.push_step(L0Rule::ConstPos(scale_rat));
        builder.push_step(L0Rule::MulNonNeg(sc_s, total))
    };
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: prod_l.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_l_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
