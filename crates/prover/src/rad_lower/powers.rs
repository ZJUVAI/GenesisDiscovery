use super::*;

/// Exact division by `r_var^deg - rhs_p` (monic in `r_var^deg`).
pub(super) fn div_rem_by_monic_r_pow(
    poly: &Poly,
    eq_p: &Poly,
    r_var: &str,
    deg: u32,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let mut rem = poly.clone();
    let mut quot = Poly::zero();
    for _ in 0..16 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if e >= deg {
                let mut np = m.powers().clone();
                if e == deg {
                    np.remove(r_var);
                } else {
                    np.insert(r_var.to_string(), e - deg);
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
        quot = quot.add(&step_q, limits).ok()?;
        rem = rem.sub(&step_q.mul(eq_p, limits).ok()?, limits).ok()?;
    }
    Some((quot, rem))
}

/// Pure-L0 Carleman Mixed-Root Inequality Engine:
/// Proves `(a + sqrt(a*b) + (a*b*c)^(1/3)) / 3 <= (a * ((a+b)/2) * ((a+b+c)/3))^(1/3)` (`a, b, c > 0`)
/// using the exact degree-8 3-term SOS identity with parameter `t = (r_1 + 3*a) / (2*r_1)` and cubic
/// `NonNegSquareDiff` ($k = 3$).
pub fn prove_carleman_mixed_root(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    if !problem.goal.lhs.has_radicals() || !problem.goal.rhs.has_radicals() {
        return None;
    }

    let (small_side, big_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Match `big_side = (rad_big)^(1/3)` where `6 * rad_big == a*(a+b)*(a+b+c)` for some permutation of variables!
    let Expr::Pow(big_base, big_exp) = big_side else {
        return None;
    };
    if big_exp
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::new(BigInt::from(1), BigInt::from(3)))
    {
        return None;
    }
    if big_base.has_radicals() {
        return None;
    }
    let (bn, bd) = Poly::rational_from_expr(big_base, limits).ok()?;
    // Check all 6 permutations of `(v0, v1, v2)` as `(a, b, c)`:
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut matched_vars: Option<(String, String, String)> = None;
    for perm in perms {
        let va = &problem.variables[perm[0]];
        let vb = &problem.variables[perm[1]];
        let vc = &problem.variables[perm[2]];
        let pa = Poly::var(va);
        let pb = Poly::var(vb);
        let pc = Poly::var(vc);
        let prod_abc = pa
            .mul(&pa.add(&pb, limits).ok()?, limits)
            .ok()?
            .mul(&pa.add(&pb, limits).ok()?.add(&pc, limits).ok()?, limits)
            .ok()?;
        let six_bn = bn.scale(&BigRational::from_integer(BigInt::from(6)));
        if six_bn == prod_abc.mul(&bd, limits).ok()? {
            matched_vars = Some((va.clone(), vb.clone(), vc.clone()));
            break;
        }
    }
    let (va, vb, vc) = matched_vars?;
    let pa = Poly::var(&va);
    let pb = Poly::var(&vb);
    let pc = Poly::var(&vc);
    let ab_p = pa.mul(&pb, limits).ok()?;
    let abc_p = ab_p.mul(&pc, limits).ok()?;

    // Collect `sqrt(...)` and `(...)^(1/3)` radicands on `small_side`.
    let sq_rads = small_side.sqrt_radicands();
    if sq_rads.len() != 1 {
        return None;
    }
    let sq_rad = &sq_rads[0];
    if Poly::from_expr(sq_rad, limits).ok()? != ab_p {
        return None;
    }
    // Find the unique `(...)^(1/3)` radicand on `small_side`:
    fn find_cbrt_rads(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Pow(base, exp)
                if exp.eval_rational(&std::collections::BTreeMap::new()).ok()
                    == Some(BigRational::new(BigInt::from(1), BigInt::from(3))) =>
            {
                if !out.contains(base.as_ref()) {
                    out.push(base.as_ref().clone());
                }
            }
            Expr::Add(x, y) | Expr::Sub(x, y) | Expr::Mul(x, y) | Expr::Div(x, y) => {
                find_cbrt_rads(x, out);
                find_cbrt_rads(y, out);
            }
            Expr::Neg(x) => find_cbrt_rads(x, out),
            Expr::Call(_, args) => {
                for a in args {
                    find_cbrt_rads(a, out);
                }
            }
            _ => {}
        }
    }
    let mut cb_rads = Vec::new();
    find_cbrt_rads(small_side, &mut cb_rads);
    if cb_rads.len() != 1 {
        return None;
    }
    let cb_rad = &cb_rads[0];
    if Poly::from_expr(cb_rad, limits).ok()? != abc_p {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let ab_pos = builder.prove_pos(&ab_p.to_expr())?;
    let abc_pos = builder.prove_pos(&abc_p.to_expr())?;
    let bn_pos = builder.prove_pos(&bn.to_expr())?;
    if !builder.guard_all_denominators(big_base) {
        return None;
    }

    // Lift `r1 = sqrt(a*b)`, `r2 = (a*b*c)^(1/3)`, `r3 = (big_base)^(1/3)`.
    let l1 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr1".into(),
        radicand: sq_rad.clone(),
        nonneg_step: ab_pos,
        degree: 2,
    });
    let r1_pos = builder.push_step(L0Rule::RadicalNonNeg(l1));
    let r1_eq = builder.push_step(L0Rule::RadicalEq(l1));

    let l2 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr2".into(),
        radicand: cb_rad.clone(),
        nonneg_step: abc_pos,
        degree: 3,
    });
    let r2_pos = builder.push_step(L0Rule::RadicalNonNeg(l2));
    let r2_eq = builder.push_step(L0Rule::RadicalEq(l2));

    let l3 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr3".into(),
        radicand: big_base.as_ref().clone(),
        nonneg_step: bn_pos,
        degree: 3,
    });
    let r3_pos = builder.push_step(L0Rule::RadicalNonNeg(l3));
    let r3_eq = builder.push_step(L0Rule::RadicalEq(l3));

    let pr1 = Poly::var("__cr1");
    let pr2 = Poly::var("__cr2");
    let pr3 = Poly::var("__cr3");
    builder.pos_steps.insert(pr1.clone(), r1_pos);
    builder.nonneg_steps.insert(pr1.clone(), r1_pos);
    builder.pos_steps.insert(pr2.clone(), r2_pos);
    builder.nonneg_steps.insert(pr2.clone(), r2_pos);
    builder.pos_steps.insert(pr3.clone(), r3_pos);
    builder.nonneg_steps.insert(pr3.clone(), r3_pos);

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

    // Build exact 3-term degree-8 SOS: `T1 + T2 + T3 >= 0`!
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let three_a = pa.scale(&c_int(3));
    let r1_p_3a = pr1.add(&three_a, limits).ok()?;
    let r1_m_a = pr1.sub(&pa, limits).ok()?;
    let a_p_r1 = pa.add(&pr1, limits).ok()?;
    let h_lin = pr1
        .mul(&a_p_r1, limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&pr2.mul(&r1_p_3a, limits).ok()?, limits)
        .ok()?;
    let h_pos_p = pr2
        .mul(&pr1.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(5))
        .add(
            &pa.mul(&pr2, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(18)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr2, limits)
                .ok()?
                .scale(&c_int(9)),
            limits,
        )
        .ok()?
        .add(&pr1.pow(3, limits).ok()?.scale(&c_int(8)), limits)
        .ok()?
        .add(
            &pa.mul(&pr1.pow(2, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(20)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(12)),
            limits,
        )
        .ok()?;
    let a_pos = builder.prove_pos(&pa.to_expr())?;
    let sq_h = builder.push_step(L0Rule::SquareNonNeg(h_lin.to_expr()));
    let h_pos_s = builder.prove_pos(&h_pos_p.to_expr())?;
    let t1_a = builder.push_step(L0Rule::MulNonNeg(a_pos, sq_h));
    let t1_s = builder.push_step(L0Rule::MulNonNeg(t1_a, h_pos_s));
    let t1_p = pa
        .mul(&h_lin.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&h_pos_p, limits)
        .ok()?;

    let sq_r1a = builder.push_step(L0Rule::SquareNonNeg(r1_m_a.to_expr()));
    let sq_r13a = builder.push_step(L0Rule::SquareNonNeg(r1_p_3a.to_expr()));
    let t2_fac_p = pa
        .mul(&pr2.pow(3, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(9));
    let t2_fac_s = builder.prove_pos(&t2_fac_p.to_expr())?;
    let t2_sq = builder.push_step(L0Rule::MulNonNeg(sq_r1a, sq_r13a));
    let t2_s = builder.push_step(L0Rule::MulNonNeg(t2_fac_s, t2_sq));
    let t2_p = t2_fac_p
        .mul(&r1_m_a.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&r1_p_3a.pow(2, limits).ok()?, limits)
        .ok()?;

    let q4_p = pr1
        .pow(4, limits)
        .ok()?
        .add(
            &pa.mul(&pr1.pow(3, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(6)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr1.pow(2, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(12)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(3, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(10)),
            limits,
        )
        .ok()?
        .add(&pa.pow(4, limits).ok()?.scale(&c_int(7)), limits)
        .ok()?;
    let t3_fac_p = pr1
        .pow(2, limits)
        .ok()?
        .mul(&q4_p, limits)
        .ok()?
        .scale(&c_int(18));
    let t3_fac_s = builder.prove_pos(&t3_fac_p.to_expr())?;
    let t3_s = builder.push_step(L0Rule::MulNonNeg(t3_fac_s, sq_r1a));
    let t3_p = t3_fac_p.mul(&r1_m_a.pow(2, limits).ok()?, limits).ok()?;

    let sum12 = builder.push_step(L0Rule::AddNonNeg(t1_s, t2_s));
    let base_sum = builder.push_step(L0Rule::AddNonNeg(sum12, t3_s));
    let base_p = t1_p.add(&t2_p, limits).ok()?.add(&t3_p, limits).ok()?;

    let prod_abc = pa
        .mul(&pa.add(&pb, limits).ok()?, limits)
        .ok()?
        .mul(&pa.add(&pb, limits).ok()?.add(&pc, limits).ok()?, limits)
        .ok()?;
    let sum_lhs = pa.add(&pr1, limits).ok()?.add(&pr2, limits).ok()?;
    let core_diff = prod_abc
        .scale(&c_int(9))
        .sub(&sum_lhs.pow(3, limits).ok()?.scale(&c_int(2)), limits)
        .ok()?;
    let mul_p = pa
        .pow(2, limits)
        .ok()?
        .mul(&pb, limits)
        .ok()?
        .mul(&r1_p_3a.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let mul_pos = builder.prove_pos(&mul_p.to_expr())?;
    let lhs_full = mul_p.mul(&core_diff, limits).ok()?;

    let gap = lhs_full.sub(&base_p, limits).ok()?;
    let r2_eq_p = pr2.pow(3, limits).ok()?.sub(&abc_p, limits).ok()?;
    let r1_eq_p = pr1.pow(2, limits).ok()?.sub(&ab_p, limits).ok()?;
    let (q2, rem1) = div_rem_by_monic_r_pow(&gap, &r2_eq_p, "__cr2", 3, limits)?;
    let (q1, rem2) = div_rem_by_monic_r_pow(&rem1, &r1_eq_p, "__cr1", 2, limits)?;
    if !rem2.is_zero() {
        return None;
    }

    let mut ideal_terms = Vec::new();
    if !q2.is_zero() {
        ideal_terms.push((q2.to_expr(), r2_eq));
    }
    if !q1.is_zero() {
        ideal_terms.push((q1.to_expr(), r1_eq));
    }
    let scaled_core_s = builder.push_step(L0Rule::PolyIdentity {
        target: lhs_full.to_expr(),
        base: Some(base_sum),
        ideal_terms,
    });
    let core_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: scaled_core_s,
        pos_factor_step: mul_pos,
        quotient: core_diff.to_expr(),
    });

    // Replace `9*prod_abc` with `54*r3^3` via `bd*r3^3 - bn = 0` (`6*bn = prod_abc * bd`)!
    // `bd * (54*r3^3 - 2*sum_lhs^3) = bd * core_diff + 54 * (bd*r3^3 - bn)`!
    let bd_pos = builder.prove_pos(&bd.to_expr())?;
    let bd_core = builder.push_step(L0Rule::MulNonNeg(bd_pos, core_s));
    let three_r3 = pr3.scale(&c_int(3));
    let cube_diff = three_r3
        .pow(3, limits)
        .ok()?
        .sub(&sum_lhs.pow(3, limits).ok()?, limits)
        .ok()?;
    let two_bd = bd.scale(&c_int(2));
    let two_bd_pos = builder.prove_pos(&two_bd.to_expr())?;
    let bd_cube_s = builder.push_step(L0Rule::PolyIdentity {
        target: two_bd.mul(&cube_diff, limits).ok()?.to_expr(),
        base: Some(bd_core),
        ideal_terms: vec![(Expr::int(54), r3_eq)],
    });
    let cube_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: bd_cube_s,
        pos_factor_step: two_bd_pos,
        quotient: cube_diff.to_expr(),
    });

    let three_r3_pos = builder.prove_pos(&three_r3.to_expr())?;
    let sum_lhs_pos = builder.prove_pos(&sum_lhs.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: three_r3_pos,
        rhs_nonneg: sum_lhs_pos,
        sq_diff: cube_s,
    });

    let concl = if three_r3.sub(&sum_lhs, limits).ok()? == goal_target {
        lin_s
    } else {
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(lin_s),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-Var Cubic-Mean Upper Bound (`sum 1/a_i = 4 |- sum ((a_i^3+a_{i+1}^3)/2)^(1/3) <= 2*(a+b+c+d) - 4`):
/// 1. Proves `((x^3+y^3)/2)^(1/3) <= (x^2+y^2)/(x+y)` via exact `(x-y)^4*(x^2+xy+y^2) >= 0` + cubic `NonNegSquareDiff`.
/// 2. Proves `sum 2*xy/(x+y) >= 4` under `sum 1/x = 4` via exact 4-term Cauchy-Schwarz `(sum P_i/S_i)*(sum S_i/P_i) >= 16`.
pub fn prove_cbrt_avg_upper_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 4 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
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
    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let e3 = pv[1]
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?
        .add(
            &pv[2].mul(&pv[3], limits).ok()?.mul(&pv[0], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[3].mul(&pv[0], limits).ok()?.mul(&pv[1], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?,
            limits,
        )
        .ok()?;
    let abcd = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?;
    let recip4_target = e3.sub(&abcd.scale(&c_int(4)), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, _) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if n == recip4_target {
                Some((idx, 1i64))
            } else if n == recip4_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (rn, rd) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rd != Poly::one() {
        return None;
    }
    let exp_rhs = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&Poly::constant(c_int(4)), limits)
        .ok()?;
    if rn != exp_rhs {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(rad_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let mut matched: Vec<(Expr, usize, usize)> = Vec::with_capacity(4);
    for t in &terms {
        let Expr::Pow(base, exp) = t else {
            return None;
        };
        if exp.eval_rational(&std::collections::BTreeMap::new()).ok()
            != Some(BigRational::new(BigInt::from(1), BigInt::from(3)))
        {
            return None;
        }
        let (bn, bd) = Poly::rational_from_expr(base, limits).ok()?;
        let mut found = None;
        for i in 0..4 {
            let j = (i + 1) % 4;
            let x3y3 = pv[i]
                .pow(3, limits)
                .ok()?
                .add(&pv[j].pow(3, limits).ok()?, limits)
                .ok()?;
            if bn.scale(&c_int(2)) == x3y3.mul(&bd, limits).ok()? {
                found = Some((base.as_ref().clone(), i, j));
                break;
            }
        }
        matched.push(found?);
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    let mut r_polys = Vec::with_capacity(4);
    let mut s_polys = Vec::with_capacity(4);
    let mut s_pos_steps = Vec::with_capacity(4);
    let mut p_polys = Vec::with_capacity(4);
    let mut local_steps = Vec::with_capacity(4);
    for (k, (rad_base, xi, yi)) in matched.iter().enumerate() {
        let (bn, bd) = Poly::rational_from_expr(rad_base, limits).ok()?;
        let bn_pos = builder.prove_pos(&bn.to_expr())?;
        if !builder.guard_all_denominators(rad_base) {
            return None;
        }
        let rv = format!("__cbrt{k}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_base.clone(),
            nonneg_step: bn_pos,
            degree: 3,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));
        let pr = Poly::var(&rv);
        builder.pos_steps.insert(pr.clone(), r_pos);
        builder.nonneg_steps.insert(pr.clone(), r_pos);

        let px = &pv[*xi];
        let py = &pv[*yi];
        let xpy = px.add(py, limits).ok()?;
        let xmy = px.sub(py, limits).ok()?;
        let xy = px.mul(py, limits).ok()?;
        let x2_y2 = px
            .pow(2, limits)
            .ok()?
            .add(&py.pow(2, limits).ok()?, limits)
            .ok()?;
        let x2_xy_y2 = x2_y2.add(&xy, limits).ok()?;
        let xpy_pos = builder.prove_pos(&xpy.to_expr())?;
        let x2_y2_pos = builder.prove_pos(&x2_y2.to_expr())?;
        let x2_xy_y2_pos = builder.prove_pos(&x2_xy_y2.to_expr())?;

        let bd_pos = builder.prove_pos(&bd.to_expr())?;
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(xmy.pow(2, limits).ok()?.to_expr()));
        let t_a = builder.push_step(L0Rule::MulNonNeg(bd_pos, sq2));
        let t_b = builder.push_step(L0Rule::MulNonNeg(t_a, x2_xy_y2_pos));
        let xpy_r = xpy.mul(&pr, limits).ok()?;
        let cube_diff = x2_y2
            .pow(3, limits)
            .ok()?
            .sub(&xpy_r.pow(3, limits).ok()?, limits)
            .ok()?;
        let two_bd = bd.scale(&c_int(2));
        let two_bd_pos = builder.prove_pos(&two_bd.to_expr())?;
        let ideal_q = xpy.pow(3, limits).ok()?.scale(&c_int(-2));
        let prod_c = builder.push_step(L0Rule::PolyIdentity {
            target: two_bd.mul(&cube_diff, limits).ok()?.to_expr(),
            base: Some(t_b),
            ideal_terms: vec![(ideal_q.to_expr(), r_eq)],
        });
        let cube_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_c,
            pos_factor_step: two_bd_pos,
            quotient: cube_diff.to_expr(),
        });
        let xpy_r_pos = builder.push_step(L0Rule::MulPos(xpy_pos, r_pos));
        let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: x2_y2_pos,
            rhs_nonneg: xpy_r_pos,
            sq_diff: cube_s,
        });
        r_polys.push(pr);
        s_polys.push(xpy);
        s_pos_steps.push(xpy_pos);
        p_polys.push(xy);
        local_steps.push(lin_s);
    }

    let abcd2 = abcd.pow(2, limits).ok()?;
    let mut cs_acc: Option<usize> = None;
    for i in 0..4 {
        for j in (i + 1)..4 {
            let diff_ij = p_polys[i]
                .mul(&s_polys[j], limits)
                .ok()?
                .sub(&p_polys[j].mul(&s_polys[i], limits).ok()?, limits)
                .ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let pipj = p_polys[i].mul(&p_polys[j], limits).ok()?;
            let (m_num, _) = abcd2.terms().iter().next()?;
            let (m_den, _) = pipj.terms().iter().next()?;
            let mut q_mon = Poly::one();
            for (v, &en) in m_num.powers() {
                let ed = m_den.powers().get(v).copied().unwrap_or(0);
                if en < ed {
                    return None;
                }
                if en > ed {
                    q_mon = q_mon
                        .mul(&Poly::var(v).pow(en - ed, limits).ok()?, limits)
                        .ok()?;
                }
            }
            let mut w_step = builder.prove_pos(&q_mon.to_expr())?;
            for (k, &sk_pos) in s_pos_steps.iter().enumerate() {
                if k != i && k != j {
                    w_step = builder.push_step(L0Rule::MulPos(w_step, sk_pos));
                }
            }
            let term = builder.push_step(L0Rule::MulNonNeg(w_step, sq_ij));
            cs_acc = Some(match cs_acc {
                None => term,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
    }
    let cs_sum = cs_acc?;

    let mut prod_s_poly = Poly::one();
    let mut prod_s_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    for i in 0..4 {
        prod_s_poly = prod_s_poly.mul(&s_polys[i], limits).ok()?;
        prod_s_pos = builder.push_step(L0Rule::MulPos(prod_s_pos, s_pos_steps[i]));
    }
    let mut sum_ps = Poly::zero();
    for (i, pi) in p_polys.iter().enumerate() {
        let mut t = pi.clone();
        for (k, sk) in s_polys.iter().enumerate() {
            if k != i {
                t = t.mul(sk, limits).ok()?;
            }
        }
        sum_ps = sum_ps.add(&t, limits).ok()?;
    }
    let titu_target = sum_ps
        .scale(&c_int(2))
        .sub(&prod_s_poly.scale(&c_int(4)), limits)
        .ok()?;
    let four_abcd2 = abcd2.scale(&c_int(4));
    let four_abcd2_pos = builder.prove_pos(&four_abcd2.to_expr())?;
    let ideal_titu = abcd.mul(&sum_ps, limits).ok()?.scale(&c_int(-2 * eq_sign));
    let titu_prod = builder.push_step(L0Rule::PolyIdentity {
        target: four_abcd2.mul(&titu_target, limits).ok()?.to_expr(),
        base: Some(cs_sum),
        ideal_terms: vec![(ideal_titu.to_expr(), eq_step)],
    });
    let titu_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: titu_prod,
        pos_factor_step: four_abcd2_pos,
        quotient: titu_target.to_expr(),
    });

    let mut total = titu_step;
    for (k, &ls) in local_steps.iter().enumerate() {
        let mut t = ls;
        for (j, &sj_pos) in s_pos_steps.iter().enumerate() {
            if j != k {
                t = builder.push_step(L0Rule::MulNonNeg(t, sj_pos));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }

    let sum_r = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?
        .add(&r_polys[3], limits)
        .ok()?;
    let goal_target = exp_rhs.sub(&sum_r, limits).ok()?;
    let lifted_goal = prod_s_poly.mul(&goal_target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted_goal.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_s_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
