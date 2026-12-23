use super::*;

/// Pure-L0 4-Var Cyclic Cubic-Denom Engine (`a+b+c+d = 4 |- sum a/(1 + b^2*c) >= 2`):
/// Zero-sqrt reverse AM-GM: `(1 + b^2*c)*(c + 1) - 4*b*c = (b*c - 1)^2 + c*(b - 1)^2 >= 0`
/// gives `a/(1 + b^2*c) >= a - a*b*(c + 1)/4`, and under `a+b+c+d = 4`:
/// `sum a*b*(c + 1) = (a+c)*(b+d) + a*c*(b+d) + b*d*(a+c) <= 4 + 4 = 8`!
pub fn prove_4var_cyclic_cubic_denom(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(2))
    {
        return None;
    }

    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let s1 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?;
    let s1_m_4 = s1.sub(&Poly::constant(c_int(4)), limits).ok()?;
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
            if n == s1_m_4 {
                Some((idx, 1i64))
            } else if n == s1_m_4.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let mut matched = [false; 4];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..4 {
            let j = (i + 1) % 4;
            let k = (i + 2) % 4;
            let exp_den = Poly::one()
                .add(
                    &pv[j].pow(2, limits).ok()?.mul(&pv[k], limits).ok()?,
                    limits,
                )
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

    // Step 1: `D_i = 1 + v_j^2*v_k > 0`, and `4*(v_i - (v_i - v_i*v_j*(v_k+1)/4)*D_i) = v_i*v_j*((v_j*v_k - 1)^2 + v_k*(v_j - 1)^2) >= 0`!
    let mut d_polys = Vec::with_capacity(4);
    let mut d_pos = Vec::with_capacity(4);
    let mut local_steps = Vec::with_capacity(4);
    for i in 0..4 {
        let j = (i + 1) % 4;
        let k = (i + 2) % 4;
        let di = Poly::one()
            .add(
                &pv[j].pow(2, limits).ok()?.mul(&pv[k], limits).ok()?,
                limits,
            )
            .ok()?;
        let di_p = builder.prove_pos(&di.to_expr())?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            pv[j]
                .mul(&pv[k], limits)
                .ok()?
                .sub(&Poly::one(), limits)
                .ok()?
                .to_expr(),
        ));
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let vk_p = builder.prove_pos(&pv[k].to_expr())?;
        let vk_sq2 = builder.push_step(L0Rule::MulNonNeg(vk_p, sq2));
        let inner = builder.push_step(L0Rule::AddNonNeg(sq1, vk_sq2));
        let vivj_p = builder.prove_pos(&pv[i].mul(&pv[j], limits).ok()?.to_expr())?;
        let loc_i = builder.push_step(L0Rule::MulNonNeg(vivj_p, inner));
        d_polys.push(di);
        d_pos.push(di_p);
        local_steps.push(loc_i);
    }

    // Step 2: `4*(a+b+c+d - 2) - sum a*b*(c+1) = 4*(4 - 2) - ((a+c)(b+d) + ac(b+d) + bd(a+c)) >= 0`!
    // Exact identity mod `a+b+c+d = 4`:
    //   `4*(2 - sum a*b*(c+1)/4) = 8 - (a+c)(b+d) - ac(b+d) - bd(a+c)`
    //   `= 2*(4 - (a+c)(b+d)) + (1/4)*(b+d)*(a-c)^2 + (1/4)*(a+c)*(b-d)^2 - (1/4)*(a+c)*(b+d)*(a+b+c+d - 4)`
    //   and `4 - (a+c)(b+d) = (1/4)*((a+c) - (b+d))^2 - (1/4)*(a+b+c+d + 4)*(a+b+c+d - 4)`!
    let ac_sum = pv[0].add(&pv[2], limits).ok()?;
    let bd_sum = pv[1].add(&pv[3], limits).ok()?;
    let ac_pos = builder.prove_pos(&ac_sum.to_expr())?;
    let bd_pos = builder.prove_pos(&bd_sum.to_expr())?;
    let sq_diff_pair = builder.push_step(L0Rule::SquareNonNeg(
        ac_sum.sub(&bd_sum, limits).ok()?.to_expr(),
    ));
    let sq_ac = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq_bd = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[3], limits).ok()?.to_expr(),
    ));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    let qtr = builder.push_step(L0Rule::ConstPos(BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(4),
    )));
    let p1 = builder.push_step(L0Rule::MulNonNeg(half, sq_diff_pair));
    let p2a = builder.push_step(L0Rule::MulNonNeg(bd_pos, sq_ac));
    let p2 = builder.push_step(L0Rule::MulNonNeg(qtr, p2a));
    let p3a = builder.push_step(L0Rule::MulNonNeg(ac_pos, sq_bd));
    let p3 = builder.push_step(L0Rule::MulNonNeg(qtr, p3a));
    let p12 = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let p123 = builder.push_step(L0Rule::AddNonNeg(p12, p3));

    // Exact polynomial `poly_top = 4*(a+b+c+d - 2) - sum a*b*(c+1)`:
    let mut sum_abc1 = Poly::zero();
    for i in 0..4 {
        let j = (i + 1) % 4;
        let k = (i + 2) % 4;
        sum_abc1 = sum_abc1
            .add(
                &pv[i]
                    .mul(&pv[j], limits)
                    .ok()?
                    .mul(&pv[k].add(&Poly::one(), limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
    }
    let poly_top = s1
        .sub(&Poly::constant(c_int(2)), limits)
        .ok()?
        .scale(&c_int(4))
        .sub(&sum_abc1, limits)
        .ok()?;
    // `poly_top - ( (1/2)*((a+c)-(b+d))^2 + (1/4)*(b+d)*(a-c)^2 + (1/4)*(a+c)*(b-d)^2 )`
    // is divisible by `a+b+c+d - 4`! Compute exact quotient `q_s1`:
    // `q_s1 = 4 - (1/2)*(s1 + 4) - (1/4)*(a+c)*(b+d) = 2 - (1/2)*s1 - (1/4)*(a+c)*(b+d)`!
    let q_s1 = Poly::constant(c_int(2))
        .sub(
            &s1.scale(&BigRational::new(
                num_bigint::BigInt::from(1),
                num_bigint::BigInt::from(2),
            )),
            limits,
        )
        .ok()?
        .sub(
            &ac_sum.mul(&bd_sum, limits).ok()?.scale(&BigRational::new(
                num_bigint::BigInt::from(1),
                num_bigint::BigInt::from(4),
            )),
            limits,
        )
        .ok()?
        .scale(&c_int(eq_sign));
    let top_s = builder.push_step(L0Rule::PolyIdentity {
        target: poly_top.to_expr(),
        base: Some(p123),
        ideal_terms: vec![(q_s1.to_expr(), eq_step)],
    });

    // Combine `prod_d * top_s + sum_i local_steps[i] * prod_{j!=i} D_j = 4 * goal_target`!
    let mut prod_d_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    for &dp in &d_pos {
        prod_d_pos = builder.push_step(L0Rule::MulPos(prod_d_pos, dp));
    }
    let mut total = builder.push_step(L0Rule::MulNonNeg(prod_d_pos, top_s));
    for (i, &ls) in local_steps.iter().enumerate() {
        let mut t = ls;
        for (j, &dj) in d_pos.iter().enumerate() {
            if j != i {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }
    let scaled_total = builder.push_step(L0Rule::MulNonNeg(qtr, total));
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
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 5-Var Cyclic Unit-Product Cauchy (`abcde = 1 |- sum (a + abc)/(1 + ab + abcd) >= 10/3`):
/// Define `u = [1, a, ab, abc, abcd]`, `S = sum u_i`, `B_i = u_i + u_{i+2} + u_{i+4}`.
/// Under `abcde = 1`, each term `i` equals `(S - B_i) / B_i`, and `sum B_i = 3*S`, so
/// `3*(sum term_i - 10/3) = (sum 1/B_i)*(sum B_i) - 25 = sum_{i<j} (B_i - B_j)^2 / (B_i*B_j) >= 0`!
pub fn prove_5var_cyclic_unit_prod_cauchy(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 5 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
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
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let ten_third = BigRational::new(num_bigint::BigInt::from(10), num_bigint::BigInt::from(3));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(ten_third)
    {
        return None;
    }

    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let mut prod5 = Poly::one();
    for p in &pv {
        prod5 = prod5.mul(p, limits).ok()?;
    }
    let eq_target = prod5.sub(&Poly::one(), limits).ok()?;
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
            if n == eq_target {
                Some((idx, 1i64))
            } else if n == eq_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    // Check 5 cyclic terms `(v_i + v_i*v_{i+1}*v_{i+2}) / (1 + v_i*v_{i+1} + v_i*v_{i+1}*v_{i+2}*v_{i+3})`.
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 5 {
        return None;
    }
    let mut d_polys = vec![Poly::zero(); 5];
    let mut matched = [false; 5];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..5 {
            let p1 = &pv[i];
            let p2 = p1.mul(&pv[(i + 1) % 5], limits).ok()?;
            let p3 = p2.mul(&pv[(i + 2) % 5], limits).ok()?;
            let p4 = p3.mul(&pv[(i + 3) % 5], limits).ok()?;
            let exp_n = p1.add(&p3, limits).ok()?;
            let exp_d = Poly::one().add(&p2, limits).ok()?.add(&p4, limits).ok()?;
            if np == exp_n && dp == exp_d && !matched[i] {
                matched[i] = true;
                d_polys[i] = dp;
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

    // Define prefix monomials `u = [1, a, ab, abc, abcd]` and `B_i = u_i + u_{i+2} + u_{i+4}`!
    let mut u = Vec::with_capacity(5);
    let mut cur = Poly::one();
    for p in pv.iter().take(5) {
        u.push(cur.clone());
        cur = cur.mul(p, limits).ok()?;
    }
    let mut b_polys = Vec::with_capacity(5);
    let mut b_pos = Vec::with_capacity(5);
    for i in 0..5 {
        let bi = u[i]
            .add(&u[(i + 2) % 5], limits)
            .ok()?
            .add(&u[(i + 4) % 5], limits)
            .ok()?;
        b_pos.push(builder.prove_pos(&bi.to_expr())?);
        b_polys.push(bi);
    }

    // 5-term Cauchy-Schwarz: `sum_{i<j} (B_i - B_j)^2 * prod_{k!=i,j} B_k >= 0`!
    // Notice `u_i * D_i - B_i` is divisible by `(abcde - 1)`!
    let mut cs_acc: Option<usize> = None;
    let mut cs_poly = Poly::zero();
    for i in 0..5 {
        for j in (i + 1)..5 {
            let diff_ij = b_polys[i].sub(&b_polys[j], limits).ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let mut w_s = builder.push_step(L0Rule::ConstPos(c_int(1)));
            let mut w_p = Poly::one();
            for k in 0..5 {
                if k != i && k != j {
                    w_s = builder.push_step(L0Rule::MulPos(w_s, b_pos[k]));
                    w_p = w_p.mul(&b_polys[k], limits).ok()?;
                }
            }
            let term_s = builder.push_step(L0Rule::MulNonNeg(w_s, sq_ij));
            cs_poly = cs_poly
                .add(
                    &w_p.mul(&diff_ij.pow(2, limits).ok()?, limits).ok()?,
                    limits,
                )
                .ok()?;
            cs_acc = Some(match cs_acc {
                None => term_s,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_s)),
            });
        }
    }
    let cs_s = cs_acc?;

    // Target: `prod(u_i) * (3 * goal_target_unscaled)` = `cs_poly` mod `(abcde - 1)`!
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
    let rhs_den_c = if problem.goal.op == RelOp::Ge {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(3);
    let scaled_cs = if scale_rat == c_int(1) {
        cs_s
    } else {
        let sc = builder.push_step(L0Rule::ConstPos(scale_rat.clone()));
        builder.push_step(L0Rule::MulNonNeg(sc, cs_s))
    };

    // Multiply `goal_target` by `prod_u = u_0*u_1*u_2*u_3*u_4 = a^4*b^3*c^2*d`:
    let mut prod_u = Poly::one();
    for ui in &u {
        prod_u = prod_u.mul(ui, limits).ok()?;
    }
    let prod_u_pos = builder.prove_pos(&prod_u.to_expr())?;
    let lhs_lifted = prod_u.mul(&goal_target, limits).ok()?;
    let mut rem = lhs_lifted.sub(&cs_poly.scale(&scale_rat), limits).ok()?;

    // Exact monomial division of `rem` by `abcde - 1`!
    let mut q_acc = Poly::zero();
    for _ in 0..32 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let min_e = problem
                .variables
                .iter()
                .map(|v| m.powers().get(v).copied().unwrap_or(0))
                .min()
                .unwrap_or(0);
            if min_e >= 1 {
                let mut np = m.powers().clone();
                for v in &problem.variables {
                    let e = np[v];
                    if e == 1 {
                        np.remove(v);
                    } else {
                        np.insert(v.clone(), e - 1);
                    }
                }
                let mut term = Poly::constant(c.clone());
                for (v, &pe) in &np {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        q_acc = q_acc.add(&step_q, limits).ok()?;
        rem = rem
            .sub(&step_q.mul(&eq_target, limits).ok()?, limits)
            .ok()?;
    }
    if !rem.is_zero() {
        return None;
    }
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lhs_lifted.to_expr(),
        base: Some(scaled_cs),
        ideal_terms: vec![(q_acc.scale(&c_int(eq_sign)).to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_u_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
