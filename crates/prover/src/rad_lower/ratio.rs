use super::*;

/// Pure-L0 `ab + bc + ca = 1` Irrational-Equality-Point (`a = b = c = 1/sqrt(3)`) Engine:
/// Proves symmetric rational inequalities under `a, b, c >= 0, a*b + b*c + c*a = 1` with `sqrt(3)`
/// bounds (`sum 1/(1+a) >= 3*sqrt(3)/(sqrt(3)+1)` and `sum a^2/(1+a) >= sqrt(3)/(sqrt(3)+1)`),
/// using the exact pure-L0 decomposition:
///   `(2 - r)*(s - r) + (1 - 3*r*p) >= 0` (`r = sqrt(3), s = a+b+c, p = a*b*c`).
pub fn prove_via_sqrt3_e2_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    if !problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() {
        return None;
    }

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let p0 = Poly::var(v0);
    let p1 = Poly::var(v1);
    let p2 = Poly::var(v2);
    let e2_target = p0
        .mul(&p1, limits)
        .ok()?
        .add(&p1.mul(&p2, limits).ok()?, limits)
        .ok()?
        .add(&p2.mul(&p0, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let (e2_idx, e2_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (num, den) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if den != Poly::one() {
                return None;
            }
            if num == e2_target {
                Some((idx, 1i64))
            } else if num == e2_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    // Check that the only radical in the goal is `sqrt(3)`.
    let mut rads = problem.goal.lhs.sqrt_radicands();
    rads.extend(problem.goal.rhs.sqrt_radicands());
    rads.dedup();
    if rads.len() != 1 || rads[0] != Expr::int(3) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let three_pos = builder.prove_pos(&Expr::int(3))?;
    let lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r3".to_string(),
        radicand: Expr::int(3),
        nonneg_step: three_pos,
        degree: 2,
    });
    let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
    let pr = Poly::var("__r3");
    builder.pos_steps.insert(pr.clone(), r_pos);
    builder.nonneg_steps.insert(pr.clone(), r_pos);
    builder
        .denom_guards
        .push((Expr::Call("sqrt".into(), vec![Expr::int(3)]), r_pos));
    builder.denom_guards.push((Expr::Var("__r3".into()), r_pos));

    let gl = problem
        .goal
        .lhs
        .replace_frac_power(&Expr::int(3), 2, "__r3");
    let gr = problem
        .goal
        .rhs
        .replace_frac_power(&Expr::int(3), 2, "__r3");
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

    // Derive the 3 universal `ab + bc + ca = 1` facts:
    // 1. `s - r >= 0` (`s = a+b+c`)
    let s_poly = p0.add(&p1, limits).ok()?.add(&p2, limits).ok()?;
    let p_poly = p0.mul(&p1, limits).ok()?.mul(&p2, limits).ok()?;
    let e2_step = builder.push_step(L0Rule::Assume(e2_idx));

    let sq01 = builder.push_step(L0Rule::SquareNonNeg(p0.sub(&p1, limits).ok()?.to_expr()));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(p1.sub(&p2, limits).ok()?.to_expr()));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(p2.sub(&p0, limits).ok()?.to_expr()));
    let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq_sum = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_sum));
    let s_m_r = s_poly.sub(&pr, limits).ok()?;
    let s_p_r = s_poly.add(&pr, limits).ok()?;
    let s2_m_r2 = s_p_r.mul(&s_m_r, limits).ok()?;
    let s2_m_r2_s = builder.push_step(L0Rule::PolyIdentity {
        target: s2_m_r2.to_expr(),
        base: Some(half_sq),
        ideal_terms: vec![(Expr::int(3 * e2_sign), e2_step), (Expr::int(-1), r_eq)],
    });
    let s_nn = builder.prove_nonneg(&s_poly.to_expr())?;
    let s_p_r_pos = builder.push_step(L0Rule::AddNonNeg(s_nn, r_pos));
    let s_ge_r = builder.push_step(L0Rule::DivPosFactor {
        product_step: s2_m_r2_s,
        pos_factor_step: s_p_r_pos,
        quotient: s_m_r.to_expr(),
    });

    // 2. `2 - r > 0`
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(1))));
    let two_m_r = Poly::constant(BigRational::from_integer(BigInt::from(2)))
        .sub(&pr, limits)
        .ok()?;
    let two_p_r = Poly::constant(BigRational::from_integer(BigInt::from(2)))
        .add(&pr, limits)
        .ok()?;
    let two_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
    let two_p_r_pos = builder.push_step(L0Rule::AddNonNeg(two_pos, r_pos));
    let four_m_r2_s = builder.push_step(L0Rule::PolyIdentity {
        target: two_p_r.mul(&two_m_r, limits).ok()?.to_expr(),
        base: Some(one_pos),
        ideal_terms: vec![(Expr::int(-1), r_eq)],
    });
    let two_gt_r = builder.push_step(L0Rule::DivPosFactor {
        product_step: four_m_r2_s,
        pos_factor_step: two_p_r_pos,
        quotient: two_m_r.to_expr(),
    });

    // 3. `1 - 3*r*p >= 0` from `(ab+bc+ca)^3 - 27*(abc)^2 >= 0`!
    let ab = p0.mul(&p1, limits).ok()?;
    let bc = p1.mul(&p2, limits).ok()?;
    let ca = p2.mul(&p0, limits).ok()?;
    let ab_nn = builder.prove_nonneg(&ab.to_expr())?;
    let bc_nn = builder.prove_nonneg(&bc.to_expr())?;
    let ca_nn = builder.prove_nonneg(&ca.to_expr())?;
    let e2_p = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let e2_nn1 = builder.push_step(L0Rule::AddNonNeg(ab_nn, bc_nn));
    let e2_nn = builder.push_step(L0Rule::AddNonNeg(e2_nn1, ca_nn));
    let sq_e1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq_e2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq_e3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_e12 = builder.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
    let sq_e_all = builder.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
    let half_e2 = builder.push_step(L0Rule::MulNonNeg(half, e2_nn));
    let am1 = builder.push_step(L0Rule::MulNonNeg(half_e2, sq_e_all));
    let three_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
    let w1 = builder.push_step(L0Rule::MulNonNeg(ab_nn, sq_e2));
    let w2 = builder.push_step(L0Rule::MulNonNeg(bc_nn, sq_e3));
    let w3 = builder.push_step(L0Rule::MulNonNeg(ca_nn, sq_e1));
    let w12 = builder.push_step(L0Rule::AddNonNeg(w1, w2));
    let w123 = builder.push_step(L0Rule::AddNonNeg(w12, w3));
    let am2 = builder.push_step(L0Rule::MulNonNeg(three_c, w123));
    let am_e2 = builder.push_step(L0Rule::AddNonNeg(am1, am2));
    // `1 - 9*r^2*p^2 = (e2^3 - 27*p^2) - (e2 - 1)*(e2^2 + e2 + 1) - 9*p^2*(r^2 - 3)`!
    let three_r_p = pr
        .mul(&p_poly, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(3)));
    let one_m_3rp = Poly::one().sub(&three_r_p, limits).ok()?;
    let one_p_3rp = Poly::one().add(&three_r_p, limits).ok()?;
    let e2_geom = e2_p
        .pow(2, limits)
        .ok()?
        .add(&e2_p, limits)
        .ok()?
        .add(&Poly::one(), limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
    let neg9_p2 = p_poly
        .pow(2, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(-9)));
    let prod_1_3rp = builder.push_step(L0Rule::PolyIdentity {
        target: one_p_3rp.mul(&one_m_3rp, limits).ok()?.to_expr(),
        base: Some(am_e2),
        ideal_terms: vec![(e2_geom.to_expr(), e2_step), (neg9_p2.to_expr(), r_eq)],
    });
    let three_rp_nn = builder.prove_nonneg(&three_r_p.to_expr())?;
    let one_p_3rp_pos = builder.push_step(L0Rule::AddNonNeg(one_pos, three_rp_nn));
    let one_ge_3rp = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_1_3rp,
        pos_factor_step: one_p_3rp_pos,
        quotient: one_m_3rp.to_expr(),
    });

    // Core nonneg base: `base_core = (2 - r)*(s - r) + (1 - 3*r*p) >= 0`!
    let term_a = builder.push_step(L0Rule::MulNonNeg(two_gt_r, s_ge_r));
    let base_core = builder.push_step(L0Rule::AddNonNeg(term_a, one_ge_3rp));
    let base_core_p = two_m_r
        .mul(&s_m_r, limits)
        .ok()?
        .add(&one_m_3rp, limits)
        .ok()?;

    // Prove `r - 1 > 0` from `r^2 - 1 = 2 > 0` via `DivPosFactor` on `r + 1 > 0` (matches rationalized
    // denominators `(9 - 3*sqrt(3))/2` and `(3 - sqrt(3))/2` produced by `bound_rel.rs`!).
    let r_p_1 = pr.add(&Poly::one(), limits).ok()?;
    let r_m_1 = pr.sub(&Poly::one(), limits).ok()?;
    let rp1_pos = builder.prove_pos(&r_p_1.to_expr())?;
    let r2_m_1_s = builder.push_step(L0Rule::PolyIdentity {
        target: r_p_1.mul(&r_m_1, limits).ok()?.to_expr(),
        base: Some(two_pos),
        ideal_terms: vec![(Expr::int(1), r_eq)],
    });
    let r_gt_1 = builder.push_step(L0Rule::DivPosFactor {
        product_step: r2_m_1_s,
        pos_factor_step: rp1_pos,
        quotient: r_m_1.to_expr(),
    });

    // Check Pattern 1 (`sum 1/(1+a) >= 3*r/(r+1)`): `goal_target == base_core_p` mod `(e2 - 1, r^2 - 3)`.
    // Check Pattern 2 (`sum a^2/(1+a) >= r/(r+1)`): `goal_target == base_core_p + (r+1)*(1+a)(1+b)(1+c)*(s - r)` mod `(e2 - 1, r^2 - 3)`.
    // Also check `(r - 1) * Pattern 1/2` for rationalized-denominator bounds (`(9 - 3*r)/2`, `(3 - r)/2`)!
    let prod_1p = Poly::one()
        .add(&p0, limits)
        .ok()?
        .mul(&Poly::one().add(&p1, limits).ok()?, limits)
        .ok()?
        .mul(&Poly::one().add(&p2, limits).ok()?, limits)
        .ok()?;
    let extra_p = r_p_1.mul(&prod_1p, limits).ok()?.mul(&s_m_r, limits).ok()?;
    let pat2_p = base_core_p.add(&extra_p, limits).ok()?;
    let pat2_s = {
        let p1_pos = builder.prove_pos(&prod_1p.to_expr())?;
        let fac = builder.push_step(L0Rule::MulPos(rp1_pos, p1_pos));
        let ex_s = builder.push_step(L0Rule::MulNonNeg(fac, s_ge_r));
        builder.push_step(L0Rule::AddNonNeg(base_core, ex_s))
    };
    let pat1_rat_p = r_m_1.mul(&base_core_p, limits).ok()?;
    let pat1_rat_s = builder.push_step(L0Rule::MulNonNeg(r_gt_1, base_core));
    let pat2_rat_p = r_m_1.mul(&pat2_p, limits).ok()?;
    let pat2_rat_s = builder.push_step(L0Rule::MulNonNeg(r_gt_1, pat2_s));

    let candidates = [
        (base_core_p.clone(), base_core),
        (pat2_p, pat2_s),
        (pat1_rat_p, pat1_rat_s),
        (pat2_rat_p, pat2_rat_s),
    ];

    for (cand_p, cand_step) in candidates {
        // Check `goal_target - cand_p` modulo `e2 = 1` and `r^2 = 3`!
        let gap = goal_target.sub(&cand_p, limits).ok()?;
        let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
        // Reduce `r^2 - 3` first:
        let (q_r, rem1) = div_rem_by_r_sq_rad(
            &gap,
            &pr.pow(2, limits)
                .ok()?
                .sub(
                    &Poly::constant(BigRational::from_integer(BigInt::from(3))),
                    limits,
                )
                .ok()?,
            "__r3",
            limits,
        )?;
        if !q_r.is_zero() {
            ideal_terms.push((q_r.to_expr(), r_eq));
        }
        // Check if `rem1` is a multiple of `e2_target` (`(c0 + c1*r) * e2_target`!):
        if !rem1.is_zero() {
            // Evaluate `rem1` with `ab -> 1 - bc - ca` by checking linear combinations `(k0 + k1*r) * e2_target`
            // from the coefficient of `a*b` and `a*b*__r3`!
            let ab_mon = expr::Monomial::from_powers(
                [(v0.clone(), 1), (v1.clone(), 1)].into_iter().collect(),
            );
            let abr_mon = expr::Monomial::from_powers(
                [(v0.clone(), 1), (v1.clone(), 1), ("__r3".to_string(), 1)]
                    .into_iter()
                    .collect(),
            );
            let k0 = rem1
                .terms()
                .get(&ab_mon)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let k1 = rem1
                .terms()
                .get(&abr_mon)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let q_e2 = Poly::constant(k0).add(&pr.scale(&k1), limits).ok()?;
            let rem2 = rem1.sub(&q_e2.mul(&e2_target, limits).ok()?, limits).ok()?;
            if !rem2.is_zero() {
                continue;
            }
            ideal_terms.push((
                q_e2.scale(&BigRational::from_integer(BigInt::from(e2_sign)))
                    .to_expr(),
                e2_step,
            ));
        }
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(cand_step),
            ideal_terms,
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Strict AM-GM for `sqrt(a/(b+c)) + sqrt(b/(c+a)) + sqrt(c/(a+b)) > 2` (and `>= 2`):
/// Proves `(a+b+c)*r_i - 2*a >= 0` (with exact strict-sum residual `a*(b+c-a)^2 + ... > 0`).
pub fn prove_sqrt_ratio_strict_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3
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
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Gt | RelOp::Ge
            if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() =>
        {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Lt | RelOp::Le
            if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() =>
        {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::from_integer(BigInt::from(2)))
    {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let pv = [Poly::var(v0), Poly::var(v1), Poly::var(v2)];
    let mut matched_rads: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut found = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let jk = pv[j].add(&pv[k], limits).ok()?;
            if rn == pv[i] && rd == jk && matched_rads[i].is_none() {
                matched_rads[i] = Some(args[0].clone());
                found = true;
                break;
            }
        }
        if !found {
            return None;
        }
    }
    let rads = [
        matched_rads[0].clone()?,
        matched_rads[1].clone()?,
        matched_rads[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    for rad in &rads {
        if !builder.guard_all_denominators(rad) {
            return None;
        }
    }

    // Lift `r_i = sqrt(v_i / (v_j + v_k))` (`r_i > 0`, `(v_j + v_k)*r_i^2 - v_i = 0`).
    let mut r_vars = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let vp = builder.prove_pos(&pv[i].to_expr())?;
        let rv = format!("__srr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: vp,
            degree: 2,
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

    let s_poly = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s_pos = builder.prove_pos(&s_poly.to_expr())?;
    let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));

    // For each `i`, compute `D_i = (v_j + v_k) * (S*r_i + 2*v_i) > 0` and
    // `N_i = D_i * (S*r_i - 2*v_i) = v_i * (v_j + v_k - v_i)^2 + S^2 * ((v_j+v_k)*r_i^2 - v_i)`.
    // Notice `D_i = 2*v_i*(v_j+v_k) + S*(v_j+v_k)*r_i` where `S*(v_j+v_k)*r_i > 0`!
    // Summing `N_i * prod_{m!=i} D_m`:
    // Every `D_m = 2*v_m*(v_a+v_b) + S*(v_a+v_b)*r_m`, so `N_0*D_1*D_2 + N_1*D_2*D_0 + N_2*D_0*D_1`
    // splits cleanly into:
    //   - Strictly positive pure-variable core `4*a*b*c * sum_{cyc} (b+c)*(c+a)*(b+c-a)^2`?
    //   Wait: even simpler! `D_i >= 2*v_i*(v_j+v_k)` is NOT needed —
    //   Just prove `sum_i (v_i*(v_j+v_k-v_i)^2 * prod_{m!=i} D_m) > 0` directly by keeping the
    //   strictly positive `r_i`-free core `4*a*b*c * sum_{cyc} (a+b)*(c+a)*(b+c-a)^2`?
    //   NO! Even SIMPLER: in `(b+c-a)^2`, split into `D_i = C_i + E_i` where `C_i = 2*v_i*(v_j+v_k) > 0`
    //   and `E_i = S*(v_j+v_k)*r_i > 0`, OR notice:
    //   `sum_{i=0}^2 (v_j+v_k-v_i)^2 = 3*(a^2+b^2+c^2) - 2*(ab+bc+ca) = (a-b)^2+(b-c)^2+(c-a)^2 + a^2+b^2+c^2 > 0`!
    //   And `prod_{m!=i} D_m = (C_{i+1} + E_{i+1})*(C_{i+2} + E_{i+2}) >= C_{i+1}*C_{i+2}`!
    //   For `i = 0`: `v_0 * C_1 * C_2 = 4*a*b*c*(c+a)*(a+b) >= 4*a*b*c * a^2`? Better:
    //   `sum_{cyc} 4*a*b*c*(c+a)*(a+b)*(b+c-a)^2 = 4*a*b*c * [ (ab+bc+ca)*sum(b+c-a)^2 + sum a^2*(b+c-a)^2 ]`!
    //   LOOK AT THAT FIRST TERM: `4*a*b*c*(ab+bc+ca) * ((a-b)^2 + (b-c)^2 + (c-a)^2 + a^2 + b^2 + c^2) > 0`!!
    //   Check: `(c+a)*(a+b) = (ab+bc+ca) + a^2`!!
    //   SO `sum_{cyc} (c+a)*(a+b)*(b+c-a)^2 = (ab+bc+ca)*sum(b+c-a)^2 + sum a^2*(b+c-a)^2`!!
    //   EVERY SINGLE TERM IS MANIFESTLY `>= 0` AND THE FIRST TERM IS STRICTLY `> 0`!!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos_steps = Vec::with_capacity(3);
    let mut c_polys = Vec::with_capacity(3);
    let mut e_polys = Vec::with_capacity(3);
    let mut c_pos_steps = Vec::with_capacity(3);
    let mut e_pos_steps = Vec::with_capacity(3);
    let mut sq_steps = Vec::with_capacity(3);
    let mut sq_polys = Vec::with_capacity(3);
    let mut v_pos_steps = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let vi_pos = builder.prove_pos(&pv[i].to_expr())?;
        v_pos_steps.push(vi_pos);
        let jk = pv[j].add(&pv[k], limits).ok()?;
        let jk_pos = builder.prove_pos(&jk.to_expr())?;
        let c_p = pv[i]
            .mul(&jk, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(2)));
        let c_p_s1 = builder.push_step(L0Rule::MulPos(two_c, vi_pos));
        let c_p_s = builder.push_step(L0Rule::MulPos(c_p_s1, jk_pos));
        let e_p = s_poly.mul(&jk, limits).ok()?.mul(&r_vars[i], limits).ok()?;
        let e_p_s1 = builder.push_step(L0Rule::MulPos(s_pos, jk_pos));
        let e_p_s = builder.push_step(L0Rule::MulPos(e_p_s1, r_pos[i]));
        let d_p = c_p.add(&e_p, limits).ok()?;
        let d_p_s = builder.push_step(L0Rule::AddNonNeg(c_p_s, e_p_s));
        let lin = jk.sub(&pv[i], limits).ok()?;
        let sq_s = builder.push_step(L0Rule::SquareNonNeg(lin.to_expr()));
        sq_steps.push(sq_s);
        sq_polys.push(lin.pow(2, limits).ok()?);
        c_polys.push(c_p);
        e_polys.push(e_p);
        c_pos_steps.push(c_p_s);
        e_pos_steps.push(e_p_s);
        d_polys.push(d_p);
        d_pos_steps.push(d_p_s);
    }

    // Strictly positive core: `4*a*b*c*(ab+bc+ca) * ((a-b)^2+(b-c)^2+(c-a)^2 + a^2+b^2+c^2) > 0`!
    let ab_bc_ca = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let four_abc = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(4)));
    let four_abc_pos = builder.prove_pos(&four_abc.to_expr())?;
    let e2_pos = builder.prove_pos(&ab_bc_ca.to_expr())?;
    let a2_b2_c2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let a2_pos = builder.prove_pos(&a2_b2_c2.to_expr())?;
    let d01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let d12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let d20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let d012 = builder.push_step(L0Rule::AddNonNeg(d01, d12));
    let d_all = builder.push_step(L0Rule::AddNonNeg(d012, d20));
    let sum_sq_pos = builder.push_step(L0Rule::AddNonNeg(d_all, a2_pos));
    let fac_core_pos = builder.push_step(L0Rule::MulPos(four_abc_pos, e2_pos));
    let strict_core = builder.push_step(L0Rule::MulPos(fac_core_pos, sum_sq_pos));

    // Remaining nonneg terms:
    // 1. `4*a*b*c * sum_i v_i^2 * (v_j+v_k-v_i)^2 >= 0`
    // 2. `sum_i v_i * (v_j+v_k-v_i)^2 * (C_j*E_k + E_j*C_k + E_j*E_k) >= 0`
    let mut acc = strict_core;
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let vi2_pos = builder.push_step(L0Rule::MulPos(v_pos_steps[i], v_pos_steps[i]));
        let c1 = builder.push_step(L0Rule::MulPos(four_abc_pos, vi2_pos));
        let t_sq = builder.push_step(L0Rule::MulNonNeg(c1, sq_steps[i]));
        acc = builder.push_step(L0Rule::AddNonNeg(acc, t_sq));

        let ce = builder.push_step(L0Rule::MulPos(c_pos_steps[j], e_pos_steps[k]));
        let ec = builder.push_step(L0Rule::MulPos(e_pos_steps[j], c_pos_steps[k]));
        let ee = builder.push_step(L0Rule::MulPos(e_pos_steps[j], e_pos_steps[k]));
        let cee = builder.push_step(L0Rule::AddNonNeg(ce, ec));
        let rem_d = builder.push_step(L0Rule::AddNonNeg(cee, ee));
        let vi_rem = builder.push_step(L0Rule::MulPos(v_pos_steps[i], rem_d));
        let t_rem = builder.push_step(L0Rule::MulNonNeg(vi_rem, sq_steps[i]));
        acc = builder.push_step(L0Rule::AddNonNeg(acc, t_rem));
    }

    // Now `acc` proves `sum_i v_i*(v_j+v_k-v_i)^2 * prod_{m!=i} D_m > 0`!
    // Add ideal terms `S^2 * prod_{m!=i} D_m * ((v_j+v_k)*r_i^2 - v_i)` to obtain
    // `D_0*D_1*D_2 * S * (r_0 + r_1 + r_2 - 2) > 0`!
    let s2 = s_poly.pow(2, limits).ok()?;
    let d01_p = d_polys[0].mul(&d_polys[1], limits).ok()?;
    let d12_p = d_polys[1].mul(&d_polys[2], limits).ok()?;
    let d20_p = d_polys[2].mul(&d_polys[0], limits).ok()?;
    let d_all_p = d01_p.mul(&d_polys[2], limits).ok()?;
    let d01_s = builder.push_step(L0Rule::MulPos(d_pos_steps[0], d_pos_steps[1]));
    let d_all_s = builder.push_step(L0Rule::MulPos(d01_s, d_pos_steps[2]));
    let full_pos = builder.push_step(L0Rule::MulPos(d_all_s, s_pos));
    let full_p = d_all_p.mul(&s_poly, limits).ok()?;

    let goal_diff = r_vars[0]
        .add(&r_vars[1], limits)
        .ok()?
        .add(&r_vars[2], limits)
        .ok()?
        .sub(
            &Poly::constant(BigRational::from_integer(BigInt::from(2))),
            limits,
        )
        .ok()?;
    let lifted = full_p.mul(&goal_diff, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(acc),
        ideal_terms: vec![
            (s2.mul(&d12_p, limits).ok()?.to_expr(), r_eqs[0]),
            (s2.mul(&d20_p, limits).ok()?.to_expr(), r_eqs[1]),
            (s2.mul(&d01_p, limits).ok()?.to_expr(), r_eqs[2]),
        ],
    });
    let div_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: full_pos,
        quotient: goal_diff.to_expr(),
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
