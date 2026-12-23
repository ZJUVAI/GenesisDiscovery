use super::*;

pub(super) fn geom_sum_poly(x: &Poly, y: &Poly, l: u32, limits: PolyLimits) -> Option<Poly> {
    let mut g = Poly::zero();
    for k in 0..l {
        let t = x
            .pow(k, limits)
            .ok()?
            .mul(&y.pow(l - 1 - k, limits).ok()?, limits)
            .ok()?;
        g = g.add(&t, limits).ok()?;
    }
    Some(g)
}

pub(super) fn prove_geom_sum_pos(
    builder: &mut CertBuilder,
    x: &Poly,
    y: &Poly,
    l: u32,
    geom_p: &Poly,
) -> Option<usize> {
    let x_pos = builder.prove_pos(&x.to_expr())?;
    let y_pos = builder.prove_pos(&y.to_expr())?;
    let mut acc: Option<usize> = None;
    for k in 0..l {
        let mut term: Option<usize> = None;
        for _ in 0..k {
            term = Some(match term {
                None => x_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, x_pos)),
            });
        }
        for _ in 0..(l - 1 - k) {
            term = Some(match term {
                None => y_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, y_pos)),
            });
        }
        let ts = term?;
        acc = Some(match acc {
            None => ts,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
        });
    }
    Some(builder.push_step(L0Rule::PolyIdentity {
        target: geom_p.to_expr(),
        base: Some(acc?),
        ideal_terms: vec![],
    }))
}

/// Exact univariate division of `f(x) - (c_k * x^k + d_k)` by `(x - 1)^2`, returning
/// coefficients of `Q(x)` if all are non-negative (proving `f(x) >= c_k * x^k + d_k` on `x >= 0`).
fn univar_lower_quotient(
    f_coeffs: &[BigRational],
    k: usize,
) -> Option<(BigRational, BigRational, Vec<BigRational>)> {
    if f_coeffs.len() <= k + 1 {
        return None;
    }
    let f1: BigRational = f_coeffs.iter().cloned().sum();
    let df1: BigRational = f_coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * BigRational::from_integer(BigInt::from(i)))
        .sum();
    let c_k = &df1 / BigRational::from_integer(BigInt::from(k));
    let d_k = &f1 - &c_k;
    if !c_k.is_positive() || !d_k.is_positive() {
        return None;
    }

    let mut poly = f_coeffs.to_vec();
    poly[k] -= &c_k;
    poly[0] -= &d_k;
    // Trim trailing zeros.
    while poly.len() > 1 && poly.last().is_some_and(Zero::is_zero) {
        poly.pop();
    }
    if poly.len() < 3 {
        return None;
    }

    // Divide twice by `(x - 1)` using synthetic division from highest degree down.
    let mut cur = poly;
    for _ in 0..2 {
        let d = cur.len() - 1;
        let mut quot = vec![BigRational::zero(); d];
        let mut rem = cur;
        for i in (1..=d).rev() {
            let lead = rem[i].clone();
            quot[i - 1] = lead.clone();
            rem[i] = BigRational::zero();
            rem[i - 1] += &lead;
        }
        if !rem[0].is_zero() {
            return None;
        }
        cur = quot;
    }
    if cur.iter().any(Signed::is_negative) || cur.iter().all(Zero::is_zero) {
        return None;
    }
    Some((c_k, d_k, cur))
}

fn poly_to_univar_coeffs(p: &Poly, var: &str) -> Option<Vec<BigRational>> {
    let mut deg = 0usize;
    for m in p.terms().keys() {
        if m.powers().len() > 1 || (m.powers().len() == 1 && !m.powers().contains_key(var)) {
            return None;
        }
        deg = deg.max(m.powers().get(var).copied().unwrap_or(0) as usize);
    }
    let mut coeffs = vec![BigRational::zero(); deg + 1];
    for (m, c) in p.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0) as usize;
        coeffs[e] += c;
    }
    Some(coeffs)
}

fn eval_univar_poly(coeffs: &[BigRational], var: &str, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::zero();
    for (i, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let term = if i == 0 {
            Poly::constant(c.clone())
        } else {
            Poly::var(var).pow(i as u32, limits).ok()?.scale(c)
        };
        p = p.add(&term, limits).ok()?;
    }
    Some(p)
}

/// Pure-L0 Univariate Factor Lower Bound + 3-Term Hölder Engine:
/// For 3-variable positive-orthant products `f_1(a) * f_2(b) * f_3(c) >= RHS` where each `f_i`
/// is a univariate polynomial of degree `>= 3`, lowers each `f_i(v) >= c_k*v^k + d_k` (`k in {2, 3}`)
/// via `(v - 1)^2 * Q_pos(v) >= 0`, then proves the reduced product inequality via pure-L0
/// 3-term Hölder (`(a^3+2)(b^3+2)(c^3+2) >= (a+b+c)^3`) or `strategy.solve`!
pub fn prove_via_univar_factor_bound(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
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
    let (prod_side, rhs_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut num_f = Vec::new();
    let mut den_f = Vec::new();
    if !extract_factors(prod_side, limits, &mut num_f, &mut den_f) || !den_f.is_empty() {
        return None;
    }
    if num_f.len() != 3 {
        return None;
    }

    // Match each factor `f_i` to a distinct variable `v_i` with `deg(f_i) >= 3`.
    let mut matched: Vec<(String, Poly, Vec<BigRational>)> = Vec::with_capacity(3);
    let mut used_vars = std::collections::BTreeSet::new();
    for f in &num_f {
        if f.degree() < 3 {
            return None;
        }
        let mut found_v = None;
        for v in &problem.variables {
            if !used_vars.contains(v)
                && let Some(coeffs) = poly_to_univar_coeffs(f, v)
            {
                found_v = Some((v.clone(), coeffs));
                break;
            }
        }
        let (v, coeffs) = found_v?;
        used_vars.insert(v.clone());
        matched.push((v, f.clone(), coeffs));
    }

    let (rhs_num, rhs_den) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rhs_den != Poly::one() {
        return None;
    }

    for k in [2usize, 3usize] {
        let mut lowered = Vec::with_capacity(3); // (var, orig_f, g_poly, c_k, d_k, q_poly)
        let mut all_ok = true;
        for (v, f, coeffs) in &matched {
            let Some((c_k, d_k, q_coeffs)) = univar_lower_quotient(coeffs, k) else {
                all_ok = false;
                break;
            };
            let g_poly = Poly::var(v)
                .pow(k as u32, limits)
                .ok()?
                .scale(&c_k)
                .add(&Poly::constant(d_k.clone()), limits)
                .ok()?;
            let q_poly = eval_univar_poly(&q_coeffs, v, limits)?;
            lowered.push((v.clone(), f.clone(), g_poly, c_k, d_k, q_poly));
        }
        if !all_ok {
            continue;
        }

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);

        // Prove `f_i - g_i = (v_i - 1)^2 * Q_i(v_i) >= 0` and chain `prod f_i >= prod g_i`!
        let mut fg_steps = Vec::with_capacity(3);
        for (v, f, g, _, _, q) in &lowered {
            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::Var(v.clone()),
                Expr::int(1),
            )));
            let q_nn = builder.prove_nonneg(&q.to_expr())?;
            let prod = builder.push_step(L0Rule::MulNonNeg(sq, q_nn));
            let diff = f.sub(g, limits).ok()?;
            let s = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: Some(prod),
                ideal_terms: vec![],
            });
            fg_steps.push((f.clone(), g.clone(), s));
        }

        // Chain `f0*f1*f2 - g0*g1*g2 >= 0` (using `f_i > 0` via `f_i = g_i + (f_i - g_i) > 0`).
        let mut g_pos_steps = Vec::with_capacity(3);
        let mut f_pos_steps = Vec::with_capacity(3);
        for (f, g, fg_s) in &fg_steps {
            let gp = builder.prove_pos(&g.to_expr())?;
            let fp_raw = builder.push_step(L0Rule::AddNonNeg(gp, *fg_s));
            let fp = builder.push_step(L0Rule::PolyIdentity {
                target: f.to_expr(),
                base: Some(fp_raw),
                ideal_terms: vec![],
            });
            g_pos_steps.push(gp);
            f_pos_steps.push(fp);
        }
        let mut cur_f = fg_steps[0].0.clone();
        let mut cur_g = fg_steps[0].1.clone();
        let mut cur_g_pos = g_pos_steps[0];
        let mut cur_step = fg_steps[0].2;
        for i in 1..3 {
            let t1 = builder.push_step(L0Rule::MulNonNeg(cur_step, f_pos_steps[i]));
            let t2 = builder.push_step(L0Rule::MulNonNeg(cur_g_pos, fg_steps[i].2));
            let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            cur_f = cur_f.mul(&fg_steps[i].0, limits).ok()?;
            cur_g = cur_g.mul(&fg_steps[i].1, limits).ok()?;
            cur_g_pos = builder.push_step(L0Rule::MulPos(cur_g_pos, g_pos_steps[i]));
            let diff = cur_f.sub(&cur_g, limits).ok()?;
            cur_step = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: Some(sum),
                ideal_terms: vec![],
            });
        }

        // Now prove `cur_g >= rhs_num`!
        let g_ge_rhs: Option<usize> = if k == 3
            && lowered.iter().all(|(_, _, _, c, d, _)| *d == c + c)
            && lowered[0].3 == lowered[1].3
            && lowered[1].3 == lowered[2].3
        {
            // Pure-L0 3-term Hölder: `(c*a^3 + 2c)(c*b^3 + 2c)(c*c_v^3 + 2c) >= c^3 * (a + b + c_v)^3`!
            let c_scale = lowered[0].3.clone();
            let v0 = Poly::var(&lowered[0].0);
            let v1 = Poly::var(&lowered[1].0);
            let v2 = Poly::var(&lowered[2].0);
            let sum_v = v0.add(&v1, limits).ok()?.add(&v2, limits).ok()?;
            let c3 = pow_bigrat(&c_scale, 3);
            let holder_rhs = sum_v.pow(3, limits).ok()?.scale(&c3);

            // Lift `r_i = g_i^(1/3)` (`deg = 3`).
            let mut r_vars = Vec::with_capacity(3);
            let mut r_pos = Vec::with_capacity(3);
            let mut r_eqs = Vec::with_capacity(3);
            for (i, (_, _, g, _, _, _)) in lowered.iter().enumerate() {
                let rv = format!("__h3r{i}");
                let lidx = builder.radical_lifts.len();
                builder.radical_lifts.push(RadicalLift {
                    var: rv.clone(),
                    radicand: g.to_expr(),
                    nonneg_step: g_pos_steps[i],
                    degree: 3,
                });
                let rp = builder.push_step(L0Rule::RadicalNonNeg(lidx));
                let re = builder.push_step(L0Rule::RadicalEq(lidx));
                let r_poly = Poly::var(&rv);
                builder.pos_steps.insert(r_poly.clone(), rp);
                builder.nonneg_steps.insert(r_poly.clone(), rp);
                r_vars.push(r_poly);
                r_pos.push(rp);
                r_eqs.push(re);
            }

            // Prove 3-term AM-GM `X^3 + Y^3 + Z^3 - 3*X*Y*Z >= 0` for each of the 3 cyclic rows:
            // Row 0: `(a * r1 * r2, r0 * r2, r0 * r1)` scaled by `c^(1/3)`?
            // Wait: `g_0 = c*(a^3 + 2)`, so `(c*a^3)*g_1*g_2 + c*g_0*g_2 + c*g_0*g_1 >= 3 * c * a * r_0^2 * r_1^2 * r_2^2`!
            // With `X = a*r1*r2, Y = r0*r2, Z = r0*r1`:
            // `X^3 + Y^3 + Z^3 - 3XYZ >= 0` -> multiply by `c > 0`:
            // `c*a^3*r1^3*r2^3 + c*r0^3*r2^3 + c*r0^3*r1^3 - 3*c*a*r0^2*r1^2*r2^2 >= 0`!
            let c_pos_s = builder.push_step(L0Rule::ConstPos(c_scale.clone()));
            let half_s = builder.push_step(L0Rule::ConstPos(BigRational::new(
                BigInt::from(1),
                BigInt::from(2),
            )));
            let mut row_steps = Vec::with_capacity(3);
            let vs = [&v0, &v1, &v2];
            for i in 0..3 {
                let j = (i + 1) % 3;
                let m = (i + 2) % 3;
                let x_p = vs[i]
                    .mul(&r_vars[j], limits)
                    .ok()?
                    .mul(&r_vars[m], limits)
                    .ok()?;
                let y_p = r_vars[i].mul(&r_vars[m], limits).ok()?;
                let z_p = r_vars[i].mul(&r_vars[j], limits).ok()?;
                let x_pos = builder.prove_pos(&x_p.to_expr())?;
                let y_pos = builder.prove_pos(&y_p.to_expr())?;
                let z_pos = builder.prove_pos(&z_p.to_expr())?;
                let xy_sum = builder.push_step(L0Rule::AddNonNeg(x_pos, y_pos));
                let xyz_sum = builder.push_step(L0Rule::AddNonNeg(xy_sum, z_pos));
                let sq1 =
                    builder.push_step(L0Rule::SquareNonNeg(x_p.sub(&y_p, limits).ok()?.to_expr()));
                let sq2 =
                    builder.push_step(L0Rule::SquareNonNeg(y_p.sub(&z_p, limits).ok()?.to_expr()));
                let sq3 =
                    builder.push_step(L0Rule::SquareNonNeg(z_p.sub(&x_p, limits).ok()?.to_expr()));
                let sq12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
                let sq_sum = builder.push_step(L0Rule::AddNonNeg(sq12, sq3));
                let half_xyz = builder.push_step(L0Rule::MulNonNeg(half_s, xyz_sum));
                let amgm = builder.push_step(L0Rule::MulNonNeg(half_xyz, sq_sum));
                row_steps.push(builder.push_step(L0Rule::MulNonNeg(c_pos_s, amgm)));
            }
            let sum_01 = builder.push_step(L0Rule::AddNonNeg(row_steps[0], row_steps[1]));
            let sum_rows = builder.push_step(L0Rule::AddNonNeg(sum_01, row_steps[2]));

            // Sum of the 3 rows equals:
            // `r0^3*r1^3*r2^3 * 3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2` modulo `r_i^3 - g_i = 0`!
            // Specifically:
            // `row0 + row1 + row2 = c*(a^3+2)*r1^3*r2^3 + c*(b^3+2)*r0^3*r2^3 + c*(c_v^3+2)*r0^3*r1^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2`
            // `= g0*r1^3*r2^3 + g1*r0^3*r2^3 + g2*r0^3*r1^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2`
            // `= 3*r0^3*r1^3*r2^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2 - (r0^3-g0)*r1^3*r2^3 - (r1^3-g1)*r0^3*r2^3 - (r2^3-g2)*r0^3*r1^3`!
            let r0_3 = r_vars[0].pow(3, limits).ok()?;
            let r1_3 = r_vars[1].pow(3, limits).ok()?;
            let r2_3 = r_vars[2].pow(3, limits).ok()?;
            let r_prod = r_vars[0]
                .mul(&r_vars[1], limits)
                .ok()?
                .mul(&r_vars[2], limits)
                .ok()?;
            let r_prod_sq3 = r_prod
                .pow(2, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(3)));
            let c_sum_v = sum_v.scale(&c_scale);
            let lin_diff = r_prod.sub(&c_sum_v, limits).ok()?;
            let prod_lin = r_prod_sq3.mul(&lin_diff, limits).ok()?;
            let lin_scaled = builder.push_step(L0Rule::PolyIdentity {
                target: prod_lin.to_expr(),
                base: Some(sum_rows),
                ideal_terms: vec![
                    (r1_3.mul(&r2_3, limits).ok()?.to_expr(), r_eqs[0]),
                    (r0_3.mul(&r2_3, limits).ok()?.to_expr(), r_eqs[1]),
                    (r0_3.mul(&r1_3, limits).ok()?.to_expr(), r_eqs[2]),
                ],
            });
            let r_prod_sq3_pos = builder.prove_pos(&r_prod_sq3.to_expr())?;
            let lin_ge = builder.push_step(L0Rule::DivPosFactor {
                product_step: lin_scaled,
                pos_factor_step: r_prod_sq3_pos,
                quotient: lin_diff.to_expr(),
            });

            // Cube `r_prod >= c * (a+b+c_v)` -> `r_prod^3 - c^3*(a+b+c_v)^3 >= 0` -> `g0*g1*g2 - c^3*(a+b+c_v)^3 >= 0`!
            let geom_p = geom_sum_poly(&r_prod, &c_sum_v, 3, limits)?;
            let geom_pos = prove_geom_sum_pos(&mut builder, &r_prod, &c_sum_v, 3, &geom_p)?;
            let cubed = builder.push_step(L0Rule::MulNonNeg(lin_ge, geom_pos));
            let g0 = &lowered[0].2;
            let g1 = &lowered[1].2;
            let g_m_hr = cur_g.sub(&holder_rhs, limits).ok()?;
            let holder_step = builder.push_step(L0Rule::PolyIdentity {
                target: g_m_hr.to_expr(),
                base: Some(cubed),
                ideal_terms: vec![
                    (r1_3.mul(&r2_3, limits).ok()?.neg().to_expr(), r_eqs[0]),
                    (g0.mul(&r2_3, limits).ok()?.neg().to_expr(), r_eqs[1]),
                    (g0.mul(g1, limits).ok()?.neg().to_expr(), r_eqs[2]),
                ],
            });

            if holder_rhs == rhs_num {
                Some(holder_step)
            } else {
                // Chain `holder_rhs >= rhs_num`! First try direct square-root reduction if `rhs_num = K^3`
                // (e.g., `(a+b+c)^3 >= 27` under `ab+bc+ca = 3` reduces to `(a+b+c)^2 >= 9`!),
                // otherwise fall back to `strategy.solve`.
                let mut chained: Option<usize> = None;
                if let Some(rc) = rhs_num.as_constant()
                    && rc.is_positive()
                {
                    // Exact cube root of constant `rc / c^3`:
                    let q_val = rc / &c3;
                    let rn = q_val.numer().cbrt();
                    let rd = q_val.denom().cbrt();
                    if &rn * &rn * &rn == *q_val.numer() && &rd * &rd * &rd == *q_val.denom() {
                        let k_rat = BigRational::new(rn, rd);
                        let k_sq = &k_rat * &k_rat;
                        let sq_prob = Problem {
                            variables: problem.variables.clone(),
                            assumptions: problem.assumptions.clone(),
                            goal: Relation {
                                lhs: Expr::mk_pow(sum_v.to_expr(), Expr::int(2)),
                                op: RelOp::Ge,
                                rhs: Expr::Num(k_sq.clone()),
                            },
                        };
                        let mut sub_cfg = config.clone();
                        sub_cfg.max_multistep_depth = 0;
                        let mut sq_s_opt: Option<usize> = None;
                        // Direct pure-L0 check for `ab + bc + ca = k_sq / 3` (avoids homogenization/case-split):
                        // `(a+b+c)^2 - k_sq = (1/2)*((a-b)^2+(b-c)^2+(c-a)^2) + 3*(ab+bc+ca - k_sq/3) >= 0`.
                        let e2_target = v0
                            .mul(&v1, limits)
                            .ok()?
                            .add(&v1.mul(&v2, limits).ok()?, limits)
                            .ok()?
                            .add(&v2.mul(&v0, limits).ok()?, limits)
                            .ok()?
                            .sub(
                                &Poly::constant(&k_sq / BigRational::from_integer(BigInt::from(3))),
                                limits,
                            )
                            .ok()?;
                        for (a_idx, a) in problem.assumptions.iter().enumerate() {
                            if a.op == RelOp::Eq
                                && !a.lhs.has_radicals()
                                && !a.rhs.has_radicals()
                                && let Ok((an, ad)) = Poly::rational_from_expr(
                                    &Expr::mk_sub(a.lhs.clone(), a.rhs.clone()),
                                    limits,
                                )
                                && ad == Poly::one()
                                && (an == e2_target || an == e2_target.neg())
                            {
                                let sgn = if an == e2_target { 3i64 } else { -3i64 };
                                let a_step = builder.push_step(L0Rule::Assume(a_idx));
                                let sq01 = builder.push_step(L0Rule::SquareNonNeg(
                                    v0.sub(&v1, limits).ok()?.to_expr(),
                                ));
                                let sq12 = builder.push_step(L0Rule::SquareNonNeg(
                                    v1.sub(&v2, limits).ok()?.to_expr(),
                                ));
                                let sq20 = builder.push_step(L0Rule::SquareNonNeg(
                                    v2.sub(&v0, limits).ok()?.to_expr(),
                                ));
                                let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
                                let sq_all = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
                                let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                                    BigInt::from(1),
                                    BigInt::from(2),
                                )));
                                let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_all));
                                let target_sq = sum_v
                                    .pow(2, limits)
                                    .ok()?
                                    .sub(&Poly::constant(k_sq.clone()), limits)
                                    .ok()?;
                                sq_s_opt = Some(builder.push_step(L0Rule::PolyIdentity {
                                    target: target_sq.to_expr(),
                                    base: Some(half_sq),
                                    ideal_terms: vec![(Expr::int(sgn), a_step)],
                                }));
                                break;
                            }
                        }
                        if sq_s_opt.is_none()
                            && let SolveOutcome::Proved(sc) = strategy.solve(&sq_prob, &sub_cfg)
                            && sc.case_split.is_none()
                            && sc.homogenization.is_none()
                            && sc.radical_lifts.is_empty()
                        {
                            let off = builder.steps.len();
                            for rule in &sc.steps {
                                builder.push_step(proof::relocate::shift_rule(rule, off));
                            }
                            sq_s_opt = Some(sc.conclusion + off);
                        }
                        if let Some(sq_s) = sq_s_opt {
                            let k_poly = Poly::constant(k_rat);
                            let sum_plus_k = sum_v.add(&k_poly, limits).ok()?;
                            let sum_plus_k_pos = builder.prove_pos(&sum_plus_k.to_expr())?;
                            let sum_m_k = sum_v.sub(&k_poly, limits).ok()?;
                            let lin_prod_s = builder.push_step(L0Rule::PolyIdentity {
                                target: sum_plus_k.mul(&sum_m_k, limits).ok()?.to_expr(),
                                base: Some(sq_s),
                                ideal_terms: vec![],
                            });
                            let lin_s = builder.push_step(L0Rule::DivPosFactor {
                                product_step: lin_prod_s,
                                pos_factor_step: sum_plus_k_pos,
                                quotient: sum_m_k.to_expr(),
                            });
                            let g3 = geom_sum_poly(&sum_v, &k_poly, 3, limits)?;
                            let g3_pos = prove_geom_sum_pos(&mut builder, &sum_v, &k_poly, 3, &g3)?;
                            let c3_pos = builder.push_step(L0Rule::ConstPos(c3.clone()));
                            let cubed_s = builder.push_step(L0Rule::MulNonNeg(lin_s, g3_pos));
                            let scaled_c3 = builder.push_step(L0Rule::MulNonNeg(c3_pos, cubed_s));
                            let sum_all =
                                builder.push_step(L0Rule::AddNonNeg(holder_step, scaled_c3));
                            chained = Some(builder.push_step(L0Rule::PolyIdentity {
                                target: cur_g.sub(&rhs_num, limits).ok()?.to_expr(),
                                base: Some(sum_all),
                                ideal_terms: vec![],
                            }));
                        }
                    }
                }
                if chained.is_some() {
                    chained
                } else {
                    let chain_prob = Problem {
                        variables: problem.variables.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: Relation {
                            lhs: holder_rhs.to_expr(),
                            op: RelOp::Ge,
                            rhs: rhs_num.to_expr(),
                        },
                    };
                    let mut sub_cfg = config.clone();
                    sub_cfg.max_multistep_depth = 0;
                    if let SolveOutcome::Proved(cc) = strategy.solve(&chain_prob, &sub_cfg)
                        && cc.case_split.is_none()
                        && cc.homogenization.is_none()
                        && cc.radical_lifts.is_empty()
                    {
                        let off = builder.steps.len();
                        for rule in &cc.steps {
                            builder.push_step(proof::relocate::shift_rule(rule, off));
                        }
                        let cs = cc.conclusion + off;
                        let sum_s = builder.push_step(L0Rule::AddNonNeg(holder_step, cs));
                        Some(builder.push_step(L0Rule::PolyIdentity {
                            target: cur_g.sub(&rhs_num, limits).ok()?.to_expr(),
                            base: Some(sum_s),
                            ideal_terms: vec![],
                        }))
                    } else {
                        None
                    }
                }
            }
        } else {
            let red_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: cur_g.to_expr(),
                    op: RelOp::Ge,
                    rhs: rhs_num.to_expr(),
                },
            };
            let mut sub_cfg = config.clone();
            sub_cfg.max_multistep_depth = 0;
            if let SolveOutcome::Proved(rc) = strategy.solve(&red_prob, &sub_cfg)
                && rc.case_split.is_none()
                && rc.homogenization.is_none()
                && rc.radical_lifts.is_empty()
            {
                let off = builder.steps.len();
                for rule in &rc.steps {
                    builder.push_step(proof::relocate::shift_rule(rule, off));
                }
                Some(rc.conclusion + off)
            } else {
                None
            }
        };

        let Some(g_ge_rhs_s) = g_ge_rhs else {
            continue;
        };
        let total = builder.push_step(L0Rule::AddNonNeg(cur_step, g_ge_rhs_s));
        let target = cur_f.sub(&rhs_num, limits).ok()?;
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    None
}
