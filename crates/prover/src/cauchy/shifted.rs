use super::*;

/// Pure-L0 `sum 1/(a+b+1) >= 1 |- a+b+c >= ab+bc+ca` Engine:
/// 1. `2 - sum (a+b)/(a+b+1) = sum 1/(a+b+1) - 1 >= 0`.
/// 2. Cauchy-Schwarz: `(sum (a+b)/(a+b+1)) * (sum (a+b)*(a+b+1)) >= (2*(a+b+c))^2`.
/// 3. Combine: `2 * sum (a+b)*(a+b+1) - 4*(a+b+c)^2 = 4*(a+b+c - (ab+bc+ca)) >= 0`!
pub fn prove_recip_sum_ge_1_cauchy(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let e2 = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let exp_goal = s1.sub(&e2, limits).ok()?;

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

    // Match `1/(a+b+1) + 1/(b+c+1) + 1/(c+a+1) >= 1`!
    let l_polys = [
        pv[0]
            .add(&pv[1], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
        pv[1]
            .add(&pv[2], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
        pv[2]
            .add(&pv[0], limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?,
    ];
    let w_polys = [
        pv[0].add(&pv[1], limits).ok()?,
        pv[1].add(&pv[2], limits).ok()?,
        pv[2].add(&pv[0], limits).ok()?,
    ];
    let prod_l = l_polys[0]
        .mul(&l_polys[1], limits)
        .ok()?
        .mul(&l_polys[2], limits)
        .ok()?;
    let assump_target = l_polys[1]
        .mul(&l_polys[2], limits)
        .ok()?
        .add(&l_polys[2].mul(&l_polys[0], limits).ok()?, limits)
        .ok()?
        .add(&l_polys[0].mul(&l_polys[1], limits).ok()?, limits)
        .ok()?
        .sub(&prod_l, limits)
        .ok()?;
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
            let raw = nl
                .mul(&dr, limits)
                .ok()?
                .sub(&nr.mul(&dl, limits).ok()?, limits)
                .ok()?;
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => return None,
            };
            (d == assump_target).then_some(idx)
        })?;

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let a_step = builder.push_step(L0Rule::Assume(assump_idx));

    let mut l_pos = Vec::with_capacity(3);
    let mut w_pos = Vec::with_capacity(3);
    let mut sum_wl = Poly::zero();
    for i in 0..3 {
        l_pos.push(builder.prove_pos(&l_polys[i].to_expr())?);
        w_pos.push(builder.prove_pos(&w_polys[i].to_expr())?);
        sum_wl = sum_wl
            .add(&w_polys[i].mul(&l_polys[i], limits).ok()?, limits)
            .ok()?;
    }
    let sum_wl_pos = builder.prove_pos(&sum_wl.to_expr())?;
    let prod_l_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(l_pos[0], l_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, l_pos[2]))
    };

    // Cauchy-Schwarz: `prod_l * ((sum w_i/L_i) * sum_wl - (sum w_i)^2) = sum_{i<j} w_i*w_j*(L_i - L_j)^2 * L_k >= 0`!
    let mut cs_acc: Option<usize> = None;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(
                l_polys[i].sub(&l_polys[j], limits).ok()?.to_expr(),
            ));
            let ww = builder.push_step(L0Rule::MulPos(w_pos[i], w_pos[j]));
            let wwl = builder.push_step(L0Rule::MulPos(ww, l_pos[k]));
            let t = builder.push_step(L0Rule::MulNonNeg(wwl, sq_ij));
            cs_acc = Some(match cs_acc {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_s = cs_acc?;
    // Combine `sum_wl * a_step + cs_s = prod_l * (2*sum_wl - 4*s1^2) = 4 * prod_l * (s1 - e2)`!
    let sw_a = builder.push_step(L0Rule::MulNonNeg(sum_wl_pos, a_step));
    let total = builder.push_step(L0Rule::AddNonNeg(sw_a, cs_s));
    let four_prod_l = prod_l.scale(&c_int(4));
    let c4 = builder.push_step(L0Rule::ConstPos(c_int(4)));
    let four_prod_l_pos = builder.push_step(L0Rule::MulPos(c4, prod_l_pos));
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: four_prod_l.mul(&exp_goal, limits).ok()?.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: four_prod_l_pos,
        quotient: exp_goal.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Shifted Weighted Nesbitt (`sum w_i*a_i/(b_i+c_i) >= (1/2)*(sum sqrt(w_i))^2 - sum w_i`):
/// Adds `sum w_i` to both sides and proves `(sum w_i/X_i) * (sum X_i) >= (sum sqrt(w_i))^2` via
/// 3-term exact Cauchy-Schwarz `sum_{i<j} (sqrt(w_i)*X_j - sqrt(w_j)*X_i)^2 * X_k >= 0`!
pub fn prove_shifted_weighted_nesbitt(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if !problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if !problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(num_bigint::BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let x_polys = [
        pv[1].add(&pv[2], limits).ok()?,
        pv[2].add(&pv[0], limits).ok()?,
        pv[0].add(&pv[1], limits).ok()?,
    ];

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut weights: [Option<BigRational>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(den, limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            if dp == x_polys[i] && np.num_terms() == 1 && weights[i].is_none() {
                let (m, c) = np.terms().iter().next()?;
                if m.powers().len() == 1
                    && m.powers().get(&problem.variables[i]) == Some(&1)
                    && c.is_positive()
                {
                    weights[i] = Some(c.clone());
                    ok = true;
                    break;
                }
            }
        }
        if !ok {
            return None;
        }
    }
    let ws = [
        weights[0].clone()?,
        weights[1].clone()?,
        weights[2].clone()?,
    ];

    // Lift all unique `sqrt(...)` radicands in `rhs_side` (plus any `sqrt(w_i)` if not already present).
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut rad_map: Vec<(Expr, Poly, String, usize)> = Vec::new(); // (rad_expr, rad_poly, var, eq_step)
    let mut ensure_sqrt = |b: &mut CertBuilder, rad_e: &Expr| -> Option<(Poly, usize)> {
        let rp = Poly::from_expr(rad_e, limits).ok()?;
        for (_, ep, v, eq_s) in &rad_map {
            if ep == &rp {
                return Some((Poly::var(v), *eq_s));
            }
        }
        let rad_pos = b.prove_pos(&rp.to_expr())?;
        let rv = format!("__swn{}", rad_map.len());
        let li = b.radical_lifts.len();
        b.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_e.clone(),
            nonneg_step: rad_pos,
            degree: 2,
        });
        let r_pos = b.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = b.push_step(L0Rule::RadicalEq(li));
        let v_poly = Poly::var(&rv);
        b.pos_steps.insert(v_poly.clone(), r_pos);
        rad_map.push((rad_e.clone(), rp, rv, r_eq));
        Some((v_poly, r_eq))
    };

    for rad in rhs_side.sqrt_radicands() {
        ensure_sqrt(&mut builder, &rad)?;
    }
    let mut rw_polys = Vec::with_capacity(3);
    for w in &ws {
        let (rw, _) = ensure_sqrt(&mut builder, &Expr::Num(w.clone()))?;
        rw_polys.push(rw);
    }

    let mut rhs_lifted = rhs_side.clone();
    for lift in &builder.radical_lifts {
        rhs_lifted = rhs_lifted.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if rhs_lifted.has_radicals() {
        return None;
    }

    // Build Cauchy-Schwarz: `sum_{i<j} (rw_i * X_j - rw_j * X_i)^2 * X_k >= 0`!
    let x_pos = [
        builder.prove_pos(&x_polys[0].to_expr())?,
        builder.prove_pos(&x_polys[1].to_expr())?,
        builder.prove_pos(&x_polys[2].to_expr())?,
    ];
    let mut cs_acc: Option<usize> = None;
    let mut cs_poly = Poly::zero();
    for i in 0..3 {
        for j in (i + 1)..3 {
            let k = 3 - i - j;
            let diff = rw_polys[i]
                .mul(&x_polys[j], limits)
                .ok()?
                .sub(&rw_polys[j].mul(&x_polys[i], limits).ok()?, limits)
                .ok()?;
            let sq = builder.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
            let t = builder.push_step(L0Rule::MulNonNeg(x_pos[k], sq));
            cs_poly = cs_poly
                .add(
                    &x_polys[k].mul(&diff.pow(2, limits).ok()?, limits).ok()?,
                    limits,
                )
                .ok()?;
            cs_acc = Some(match cs_acc {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_s = cs_acc?;

    // Target: `goal_target * (2*(a+b+c))` should match `cs_poly` modulo `r_k^2 - c_k = 0` (up to positive constant)!
    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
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
    // `goal_target` cleared by `2 * X_0 * X_1 * X_2` is ALREADY `(X_0+X_1+X_2)*sum w_i*X_j*X_k - (sum rw_i)^2 * X_0*X_1*X_2 == cs_poly`
    // (up to `gdr/2` constant factor, modulo `r_m^2 - c_m = 0`)!
    let k_scale = if problem.goal.op == RelOp::Ge {
        gdr.as_constant()?.clone() / c_int(2)
    } else {
        gdl.as_constant()?.clone() / c_int(2)
    };
    if !k_scale.is_positive() {
        return None;
    }
    let k_pos = builder.push_step(L0Rule::ConstPos(k_scale.clone()));
    let scaled_cs = builder.push_step(L0Rule::MulNonNeg(k_pos, cs_s));
    let mut rem = goal_target.sub(&cs_poly.scale(&k_scale), limits).ok()?;
    let mut ideal_terms = Vec::new();
    for (_, rp, rv, eq_s) in &rad_map {
        let eq_p = Poly::var(rv).pow(2, limits).ok()?.sub(rp, limits).ok()?;
        let mut q_acc = Poly::zero();
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(rv).copied().unwrap_or(0);
                if e >= 2 {
                    let mut np = m.powers().clone();
                    if e == 2 {
                        np.remove(rv);
                    } else {
                        np.insert(rv.clone(), e - 2);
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
            rem = rem.sub(&step_q.mul(&eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_acc.is_zero() {
            ideal_terms.push((q_acc.to_expr(), *eq_s));
        }
    }
    if !rem.is_zero() {
        return None;
    }
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled_cs),
        ideal_terms,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
