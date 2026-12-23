use super::*;

/// Pure-L0 Hölder prover for `sum_i (P_i / D_i^(1/3)) >= R` (or `R <= sum ...`), `k in 2..=4`.
pub fn prove_recip_cuberoot_via_holder(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if other_side.has_radicals() {
        return None;
    }
    let (r_num, r_den) = Poly::rational_from_expr(other_side, limits).ok()?;

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }
    let mut terms: Vec<(Poly, Expr, Poly)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d_expr) = extract_recip_cbrt_term(t, limits)?;
        if p.is_zero() {
            return None;
        }
        let d_poly = Poly::from_expr(&d_expr, limits).ok()?;
        terms.push((p, d_expr, d_poly));
    }

    let mut s_poly = Poly::zero();
    let mut b_poly = Poly::zero();
    for (p, _, d_poly) in &terms {
        s_poly = s_poly.add(p, limits).ok()?;
        b_poly = b_poly.add(&p.mul(d_poly, limits).ok()?, limits).ok()?;
    }
    if s_poly.is_zero() || b_poly.is_zero() {
        return None;
    }

    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_mul(
                Expr::mk_pow(s_poly.to_expr(), Expr::int(4)),
                Expr::mk_pow(r_den.to_expr(), Expr::int(3)),
            ),
            op: RelOp::Ge,
            rhs: Expr::mk_mul(
                Expr::mk_pow(r_num.to_expr(), Expr::int(3)),
                b_poly.to_expr(),
            ),
        },
    };
    let reduced_cert = if let Some(c) = crate::sos::prove_inequality_sos_no_homog(
        &reduced_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    ) {
        c
    } else if let Some(c) = crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits) {
        c
    } else if let Some(c) = crate::sparse_sos::prove_via_chordal_sos(&reduced_prob, limits) {
        c
    } else if let SolveOutcome::Proved(c) = strategy.solve(&reduced_prob, config) {
        c
    } else {
        return None;
    };
    if !reduced_cert.radical_lifts.is_empty() || reduced_cert.homogenization.is_some() {
        return None;
    }
    lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_recip_cuberoot_leaf(
            leaf_prob, leaf_cert, &terms, &r_num, &r_den, &s_poly, &b_poly, limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn assemble_recip_cuberoot_leaf(
    problem: &Problem,
    reduced_cert: &ProofCert,
    terms: &[(Poly, Expr, Poly)],
    r_num: &Poly,
    r_den: &Poly,
    s_poly: &Poly,
    b_poly: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let other_side = match problem.goal.op {
        RelOp::Ge => &problem.goal.rhs,
        RelOp::Le => &problem.goal.lhs,
        _ => return None,
    };
    if !builder.guard_all_denominators(other_side) {
        return None;
    }
    let mut t_vars: Vec<String> = Vec::with_capacity(k);
    let mut t_pos: Vec<usize> = Vec::with_capacity(k);
    let mut t_eqs: Vec<usize> = Vec::with_capacity(k);
    let mut p_pos: Vec<usize> = Vec::with_capacity(k);
    for (i, (p, d_expr, _)) in terms.iter().enumerate() {
        let pp = builder
            .prove_pos(&p.to_expr())
            .or_else(|| builder.prove_nonneg(&p.to_expr()))?;
        let dp = builder.prove_pos(d_expr)?;
        let tv = format!("__hc{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: tv.clone(),
            radicand: d_expr.clone(),
            nonneg_step: dp,
            degree: 3,
        });
        let t_p = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let t_e = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&tv), t_p);
        builder.nonneg_steps.insert(Poly::var(&tv), t_p);
        builder.denom_guards.push((
            Expr::mk_pow(d_expr.clone(), Expr::mk_div(Expr::int(1), Expr::int(3))),
            t_p,
        ));
        builder.denom_guards.push((Expr::Var(tv.clone()), t_p));
        t_vars.push(tv);
        t_pos.push(t_p);
        t_eqs.push(t_e);
        p_pos.push(pp);
    }

    let mut q_poly = Poly::one();
    let mut q_pos_step = t_pos[0];
    for i in 0..k {
        q_poly = q_poly.mul(&Poly::var(&t_vars[i]), limits).ok()?;
        if i > 0 {
            q_pos_step = builder.push_step(L0Rule::MulPos(q_pos_step, t_pos[i]));
        }
    }
    let mut a_num_poly = Poly::zero();
    let mut c_poly = Poly::zero();
    let mut a_num_nn: Option<usize> = None;
    let mut c_nn: Option<usize> = None;
    for i in 0..k {
        let mut prod_other = Poly::one();
        let mut prod_other_step: Option<usize> = None;
        for j in 0..k {
            if j != i {
                prod_other = prod_other.mul(&Poly::var(&t_vars[j]), limits).ok()?;
                prod_other_step = Some(match prod_other_step {
                    None => t_pos[j],
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, t_pos[j])),
                });
            }
        }
        let term_a = terms[i].0.mul(&prod_other, limits).ok()?;
        a_num_poly = a_num_poly.add(&term_a, limits).ok()?;
        let ta_step = builder.push_step(L0Rule::MulNonNeg(p_pos[i], prod_other_step?));
        a_num_nn = Some(match a_num_nn {
            None => ta_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ta_step)),
        });

        let term_c = terms[i].0.mul(&Poly::var(&t_vars[i]), limits).ok()?;
        c_poly = c_poly.add(&term_c, limits).ok()?;
        let tc_step = builder.push_step(L0Rule::MulNonNeg(p_pos[i], t_pos[i]));
        c_nn = Some(match c_nn {
            None => tc_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, tc_step)),
        });
    }
    let a_num_nn = a_num_nn?;
    let c_nn = c_nn?;
    let b_pos = builder.prove_pos(&b_poly.to_expr())?;
    let s_nn = builder
        .prove_pos(&s_poly.to_expr())
        .or_else(|| builder.prove_nonneg(&s_poly.to_expr()))?;
    let r_den_pos = builder.prove_pos(&r_den.to_expr())?;
    let r_num_nn = builder
        .prove_pos(&r_num.to_expr())
        .or_else(|| builder.prove_nonneg(&r_num.to_expr()))?;

    let mut c1_step: Option<usize> = None;
    let mut c2_step: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let pij = builder.push_step(L0Rule::MulNonNeg(p_pos[i], p_pos[j]));
            let mut rest_step: Option<usize> = None;
            for (m_idx, &tm) in t_pos.iter().enumerate() {
                if m_idx != i && m_idx != j {
                    rest_step = Some(match rest_step {
                        None => tm,
                        Some(prev) => builder.push_step(L0Rule::MulPos(prev, tm)),
                    });
                }
            }
            let w_ij = match rest_step {
                None => pij,
                Some(rs) => builder.push_step(L0Rule::MulNonNeg(pij, rs)),
            };
            let sq1 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::Var(t_vars[i].clone()),
                Expr::Var(t_vars[j].clone()),
            )));
            let t1 = builder.push_step(L0Rule::MulNonNeg(w_ij, sq1));
            c1_step = Some(match c1_step {
                None => t1,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t1)),
            });

            let sq2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::mk_pow(Expr::Var(t_vars[i].clone()), Expr::int(2)),
                Expr::mk_pow(Expr::Var(t_vars[j].clone()), Expr::int(2)),
            )));
            let t2 = builder.push_step(L0Rule::MulNonNeg(w_ij, sq2));
            c2_step = Some(match c2_step {
                None => t2,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t2)),
            });
        }
    }
    let c1_ge = {
        let target = a_num_poly
            .mul(&c_poly, limits)
            .ok()?
            .sub(
                &q_poly.mul(&s_poly.pow(2, limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(c1_step?),
            ideal_terms: vec![],
        })
    };

    let c2_ge = {
        let target = a_num_poly
            .mul(b_poly, limits)
            .ok()?
            .sub(
                &q_poly.mul(&c_poly.pow(2, limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        let mut ideal = Vec::with_capacity(k);
        for i in 0..k {
            let h_i = a_num_poly.mul(&terms[i].0, limits).ok()?.neg();
            ideal.push((h_i.to_expr(), t_eqs[i]));
        }
        builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(c2_step?),
            ideal_terms: ideal,
        })
    };

    let ac_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, c_nn));
    let s2_nn = builder.push_step(L0Rule::MulNonNeg(s_nn, s_nn));
    let qs2_nn = builder.push_step(L0Rule::MulNonNeg(q_pos_step, s2_nn));
    let ac_plus_qs2 = builder.push_step(L0Rule::AddNonNeg(ac_nn, qs2_nn));
    let sq_c1 = builder.push_step(L0Rule::MulNonNeg(c1_ge, ac_plus_qs2));
    let q_sq_c1 = builder.push_step(L0Rule::MulNonNeg(q_pos_step, sq_c1));
    let a2_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, a_num_nn));
    let a2_c2 = builder.push_step(L0Rule::MulNonNeg(a2_nn, c2_ge));
    let holder_ge = builder.push_step(L0Rule::AddNonNeg(a2_c2, q_sq_c1));

    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    for (g_expr, g_step) in &reduced_cert.denom_guards {
        builder.denom_guards.push((g_expr.clone(), g_step + offset));
    }
    let red_concl = reduced_cert.conclusion + offset;

    let r_den2 = builder.push_step(L0Rule::MulPos(r_den_pos, r_den_pos));
    let r_den3 = builder.push_step(L0Rule::MulPos(r_den2, r_den_pos));
    let q2_pos = builder.push_step(L0Rule::MulPos(q_pos_step, q_pos_step));
    let q3_pos = builder.push_step(L0Rule::MulPos(q2_pos, q_pos_step));
    let lhs_part = builder.push_step(L0Rule::MulNonNeg(r_den3, holder_ge));
    let rhs_part = builder.push_step(L0Rule::MulNonNeg(q3_pos, red_concl));
    let total_prod = builder.push_step(L0Rule::AddNonNeg(lhs_part, rhs_part));

    let lhs_cubed_base = a_num_poly.mul(r_den, limits).ok()?;
    let rhs_cubed_base = q_poly.mul(r_num, limits).ok()?;
    let cube_diff = lhs_cubed_base
        .pow(3, limits)
        .ok()?
        .sub(&rhs_cubed_base.pow(3, limits).ok()?, limits)
        .ok()?;
    let cube_diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: total_prod,
        pos_factor_step: b_pos,
        quotient: cube_diff.to_expr(),
    });

    let lhs_base_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, r_den_pos));
    let rhs_base_nn = builder.push_step(L0Rule::MulNonNeg(q_pos_step, r_num_nn));
    let concl_raw = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: lhs_base_nn,
        rhs_nonneg: rhs_base_nn,
        sq_diff: cube_diff_step,
    });
    let goal_poly = lhs_cubed_base.sub(&rhs_cubed_base, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_poly.to_expr(),
        base: Some(concl_raw),
        ideal_terms: vec![],
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn extract_recip_cbrt_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr)> {
    match e {
        Expr::Div(num, den) => {
            if num.has_radicals() {
                return None;
            }
            if let Expr::Pow(base, exp) = den.as_ref()
                && !base.has_radicals()
                && exp
                    .eval_rational(&std::collections::BTreeMap::new())
                    .is_ok_and(|c| c == BigRational::new(BigInt::from(1), BigInt::from(3)))
            {
                let p = Poly::from_expr(num, limits).ok()?;
                return Some((p, base.as_ref().clone()));
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some((p, d)) = extract_recip_cbrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, d));
            }
            if !b.has_radicals()
                && let Some((p, d)) = extract_recip_cbrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, d));
            }
            None
        }
        _ => None,
    }
}
