use super::*;

/// Separable `e_2 = (S^2 - sum x_i^2) / 2` rewrite under `sum x_i = S`:
/// Handles inequalities of the form `sum_i f(x_i) >= c * e_2 + C_0` (or `<=`),
/// such as `x+y+z = 3 |- sqrt(x)+sqrt(y)+sqrt(z) >= xy+yz+zx`, by rewriting into
/// `sum_i (f(x_i) + (c/2) * x_i^2) >= C_0 + (c/2) * S^2`, proving via `prove_via_tangent_line`,
/// and linking back via exact `PolyIdentity` modulo `sum x_i - S = 0`.
pub(super) fn prove_via_e2_tangent_line(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    // Build `sum_linear = sum v_i` and `e2 = sum_{i<j} v_i * v_j`.
    let mut sum_linear = Poly::zero();
    for v in &problem.variables {
        sum_linear = sum_linear.add(&Poly::var(v), limits).ok()?;
    }
    let mut e2_poly = Poly::zero();
    for i in 0..n {
        for j in (i + 1)..n {
            let pair = Poly::var(&problem.variables[i])
                .mul(&Poly::var(&problem.variables[j]), limits)
                .ok()?;
            e2_poly = e2_poly.add(&pair, limits).ok()?;
        }
    }

    // Find `sum v_i = S` (`S > 0` rational) in assumptions.
    let mut tmp_builder = CertBuilder::new(limits);
    tmp_builder.seed_assumptions(problem);
    let mut matched_sum: Option<(usize, BigRational, BigRational)> = None;
    for (eq_p, &eq_step) in &tmp_builder.eq_steps {
        if let Ok(diff_pos) = eq_p.sub(&sum_linear, limits)
            && let Some(c) = diff_pos.as_constant()
            && c.is_negative()
        {
            matched_sum = Some((eq_step, -c, BigRational::one()));
            break;
        }
        if let Ok(diff_neg) = eq_p.add(&sum_linear, limits)
            && let Some(c) = diff_neg.as_constant()
            && c.is_positive()
        {
            matched_sum = Some((eq_step, c, -BigRational::one()));
            break;
        }
    }
    let (eq_step, s_val, eq_sign) = matched_sum?;

    // Check if one side is `c * e_2 + C_0` (`c != 0`) and the other side is a sum of `n` univariate terms.
    let detect_c_e2 = |e: &Expr| -> Option<(BigRational, BigRational)> {
        if e.has_radicals() || !e.denominators().is_empty() {
            return None;
        }
        let p = Poly::from_expr(e, limits).ok()?;
        let c0 = p
            .terms()
            .iter()
            .find(|(m, _)| m.degree() == 0)
            .map(|(_, v)| v.clone())
            .unwrap_or_else(BigRational::zero);
        let p_no_const = p.sub(&Poly::constant(c0.clone()), limits).ok()?;
        let (m0, v0) = p_no_const.terms().iter().next()?;
        let e2_coeff = e2_poly.terms().get(m0)?;
        let c = v0 / e2_coeff;
        if c.is_zero() || e2_poly.scale(&c) != p_no_const {
            return None;
        }
        Some((c, c0))
    };

    let (sum_side, c_e2, c0, is_ge) = if let Some((c, c0)) = detect_c_e2(&problem.goal.rhs) {
        (
            &problem.goal.lhs,
            c,
            c0,
            matches!(problem.goal.op, RelOp::Ge | RelOp::Gt),
        )
    } else if let Some((c, c0)) = detect_c_e2(&problem.goal.lhs) {
        (
            &problem.goal.rhs,
            c,
            c0,
            matches!(problem.goal.op, RelOp::Le | RelOp::Lt),
        )
    } else {
        return None;
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() != n {
        return None;
    }

    let half_c = &c_e2 / BigRational::from_integer(BigInt::from(2));
    let mut new_terms = Vec::with_capacity(n);
    for t in &raw_terms {
        let fvs = t.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.into_iter().next()?;
        if !problem.variables.contains(&v) {
            return None;
        }
        let quad = Expr::mk_mul(
            Expr::Num(half_c.clone()),
            Expr::mk_pow(Expr::Var(v), Expr::int(2)),
        );
        new_terms.push(Expr::mk_add(t.clone(), quad));
    }
    let sep_lhs = new_terms.into_iter().reduce(Expr::mk_add)?;
    let sep_const = &c0 + &half_c * &s_val * &s_val;
    let sep_op = match (problem.goal.op, is_ge) {
        (RelOp::Ge | RelOp::Le, true) => RelOp::Ge,
        (RelOp::Gt | RelOp::Lt, true) => RelOp::Gt,
        (RelOp::Ge | RelOp::Le, false) => RelOp::Le,
        (RelOp::Gt | RelOp::Lt, false) => RelOp::Lt,
        _ => return None,
    };
    let sep_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: sep_lhs,
            op: sep_op,
            rhs: Expr::Num(sep_const),
        },
    };
    let mut cert = prove_via_tangent_line(&sep_prob, limits)?;

    // Recompute exact cleared polynomials for `sep_prob` and `problem` after `cert.radical_lifts`!
    let lift_expr = |e: &Expr| -> Expr {
        let mut out = e.clone();
        for lift in &cert.radical_lifts {
            let target = Expr::Call("sqrt".to_string(), vec![lift.radicand.clone()]);
            out = out.replace_subtree(&target, &Expr::Var(lift.var.clone()));
        }
        out
    };
    let (_, sdl) = Poly::rational_from_expr(&lift_expr(&sep_prob.goal.lhs), limits).ok()?;
    let (_, sdr) = Poly::rational_from_expr(&lift_expr(&sep_prob.goal.rhs), limits).ok()?;
    let sep_d = sdl.mul(&sdr, limits).ok()?;
    let (pnl, pdl) = Poly::rational_from_expr(&lift_expr(&problem.goal.lhs), limits).ok()?;
    let (pnr, pdr) = Poly::rational_from_expr(&lift_expr(&problem.goal.rhs), limits).ok()?;
    let prob_d = pdl.mul(&pdr, limits).ok()?;
    let prob_raw = pnl
        .mul(&pdr, limits)
        .ok()?
        .sub(&pnr.mul(&pdl, limits).ok()?, limits)
        .ok()?;
    let prob_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => prob_raw,
        RelOp::Le | RelOp::Lt => prob_raw.neg(),
        _ => return None,
    };

    // Ratio `prob_d / sep_d` is a positive rational constant!
    let (m1, c1) = prob_d.terms().iter().next()?;
    let (m2, c2) = sep_d.terms().iter().next()?;
    if m1 != m2 || c2.is_zero() {
        return None;
    }
    let scale = c1 / c2;
    if !scale.is_positive() || sep_d.scale(&scale) != prob_d {
        return None;
    }

    let base_step = if scale.is_one() {
        cert.conclusion
    } else {
        let c_step = cert.steps.len();
        cert.steps.push(L0Rule::ConstPos(scale.clone()));
        let mul_step = cert.steps.len();
        cert.steps.push(L0Rule::MulNonNeg(c_step, cert.conclusion));
        mul_step
    };

    // `prob_target - scale * sep_target == +/- prob_d * (c/2) * (sum v + S) * (sum v - S)`!
    let sum_plus_s = sum_linear.add(&Poly::constant(s_val), limits).ok()?;
    let sign_factor = if is_ge {
        -&half_c * &eq_sign
    } else {
        &half_c * &eq_sign
    };
    let h_e2 = prob_d.mul(&sum_plus_s, limits).ok()?.scale(&sign_factor);
    let final_step = cert.steps.len();
    cert.steps.push(L0Rule::PolyIdentity {
        target: prob_target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![(h_e2.to_expr(), eq_step)],
    });
    cert.conclusion = final_step;

    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-variable `a*b*c*d = 1` pairwise decomposition:
/// For symmetric separable sums `f(a) + f(b) + f(c) + f(d) >= C` (or `<= C`) under `a*b*c*d = 1`,
/// proves the 2-variable lemma `f(u) + f(v) >= C / (1 + u*v)` (or `<=`) via pure-L0 SOS,
/// instantiates for `(a, b)` and `(c, d)`, sums them, cancels `C/(1+ab) + C/(1+cd) - C = C*(1 - abcd)/((1+ab)(1+cd))`
/// via `PolyIdentity`, and divides out `(1+ab)*(1+cd) > 0` via `DivPosFactor`!
pub(super) fn prove_via_prod_one_pairwise(
    problem: &Problem,
    template_f: &Expr,
    const_val: &BigRational,
    is_ge: bool,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if is_strict || template_f.has_radicals() || !const_val.is_positive() {
        return None;
    }
    let vars = &problem.variables;
    if vars.len() != 4 {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut var_pos = Vec::with_capacity(4);
    let mut prod_p = Poly::one();
    for v in vars {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
        prod_p = prod_p.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_p.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_p, limits).ok()?;
    let (eq_step, eq_sign) = if let Some(&s) = builder.eq_steps.get(&eq_p_pos) {
        (s, BigRational::one())
    } else if let Some(&s) = builder.eq_steps.get(&eq_p_neg) {
        (s, -BigRational::one())
    } else {
        return None;
    };

    // Build 2-variable lemma: `u > 0, v > 0 |- f(u) + f(v) >= C / (1 + u*v)` (or `<=`).
    let mut sub_u = BTreeMap::new();
    sub_u.insert("t".to_string(), Expr::Var("u".to_string()));
    let mut sub_v = BTreeMap::new();
    sub_v.insert("t".to_string(), Expr::Var("v".to_string()));
    let fu = template_f.substitute(&sub_u);
    let fv = template_f.substitute(&sub_v);
    let pair_lhs = Expr::mk_add(fu, fv);
    let pair_rhs = Expr::mk_div(
        Expr::Num(const_val.clone()),
        Expr::mk_add(
            Expr::int(1),
            Expr::mk_mul(Expr::Var("u".to_string()), Expr::Var("v".to_string())),
        ),
    );
    let pair_prob = Problem {
        variables: vec!["u".to_string(), "v".to_string()],
        assumptions: vec![
            Relation {
                lhs: Expr::Var("u".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
            Relation {
                lhs: Expr::Var("v".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
        ],
        goal: Relation {
            lhs: pair_lhs,
            op: if is_ge { RelOp::Ge } else { RelOp::Le },
            rhs: pair_rhs,
        },
    };
    let pair_cert = prove_inequality_sos(&pair_prob, 2, 8, 2, limits)?;
    if pair_cert.homogenization.is_some()
        || !pair_cert.radical_lifts.is_empty()
        || pair_cert.case_split.is_some()
    {
        return None;
    }

    // Splice `pair_cert` for `(vars[0], vars[1])` and `(vars[2], vars[3])`!
    let mut pair_concls = Vec::with_capacity(2);
    let mut pair_dens = Vec::with_capacity(2);
    let mut pair_den_steps = Vec::with_capacity(2);
    for (idx_a, idx_b) in [(0usize, 1usize), (2usize, 3usize)] {
        let mut sub_map = BTreeMap::new();
        sub_map.insert("u".to_string(), Expr::Var(vars[idx_a].clone()));
        sub_map.insert("v".to_string(), Expr::Var(vars[idx_b].clone()));
        let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
        for rule in &pair_cert.steps {
            let new_id = match rule {
                L0Rule::Assume(0) => var_pos[idx_a],
                L0Rule::Assume(1) => var_pos[idx_b],
                L0Rule::Assume(_) => return None,
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(a, b) => {
                    builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulNonNeg(a, b) => {
                    builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulPos(a, b) => {
                    builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b]))
                }
                L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|b| step_remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                        .collect(),
                }),
                L0Rule::InvertPos(a) => builder.push_step(L0Rule::InvertPos(step_remap[*a])),
                L0Rule::InvertNeg(a) => builder.push_step(L0Rule::InvertNeg(step_remap[*a])),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: step_remap[*product_step],
                    pos_factor_step: step_remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg,
                    rhs_nonneg,
                    sq_diff,
                } => builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: step_remap[*lhs_nonneg],
                    rhs_nonneg: step_remap[*rhs_nonneg],
                    sq_diff: step_remap[*sq_diff],
                }),
                L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => return None,
            };
            step_remap.push(new_id);
        }
        pair_concls.push(step_remap[pair_cert.conclusion]);

        let lhs_sub = pair_prob.goal.lhs.substitute(&sub_map);
        let rhs_sub = pair_prob.goal.rhs.substitute(&sub_map);
        let (_, dl) = Poly::rational_from_expr(&lhs_sub, limits).ok()?;
        let (_, dr) = Poly::rational_from_expr(&rhs_sub, limits).ok()?;
        let dp = dl.mul(&dr, limits).ok()?;
        let dp_step = builder.prove_pos(&dp.to_expr())?;
        pair_dens.push(dp);
        pair_den_steps.push(dp_step);
    }

    // Cross-multiply and sum: `pair_dens[1] * pair_concls[0] + pair_dens[0] * pair_concls[1] >= 0`!
    let t0 = builder.push_step(L0Rule::MulNonNeg(pair_concls[0], pair_den_steps[1]));
    let t1 = builder.push_step(L0Rule::MulNonNeg(pair_concls[1], pair_den_steps[0]));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(t0, t1));

    // Compute exact goal polynomial `target_poly` and common factor `M = (1+ab)*(1+cd) > 0`!
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    let one_ab = Poly::one()
        .add(
            &Poly::var(&vars[0]).mul(&Poly::var(&vars[1]), limits).ok()?,
            limits,
        )
        .ok()?;
    let one_cd = Poly::one()
        .add(
            &Poly::var(&vars[2]).mul(&Poly::var(&vars[3]), limits).ok()?,
            limits,
        )
        .ok()?;
    let factor_m = one_ab.mul(&one_cd, limits).ok()?;
    let factor_m_pos = builder.prove_pos(&factor_m.to_expr())?;

    // Determine exact constant scaling `k_scale` between `pair_dens[0]*pair_dens[1]` and `gld*grd*factor_m`!
    let d_pair_prod = pair_dens[0].mul(&pair_dens[1], limits).ok()?;
    let d_goal_m = gld.mul(&grd, limits).ok()?.mul(&factor_m, limits).ok()?;
    let (m1, c1) = d_pair_prod.terms().iter().next()?;
    let (m2, c2) = d_goal_m.terms().iter().next()?;
    if m1 != m2 || c2.is_zero() {
        return None;
    }
    let ratio = c1 / c2;
    if !ratio.is_positive() || d_goal_m.scale(&ratio) != d_pair_prod {
        return None;
    }

    // Ideal multiplier for `eq_poly = eq_sign * (abcd - 1)`:
    // `sum_step` has `ratio * gld * grd * ( (1+ab)*(1+cd)*(sum f) - C*(2 + ab + cd) )`
    // `ratio * factor_m * target_poly` has `ratio * gld * grd * ( (1+ab)*(1+cd)*(sum f) - C*(1+ab)*(1+cd) )`
    // Difference = `+/- ratio * gld * grd * C * (1 - abcd)`!
    let ideal_coeff_scale = if is_ge {
        -&ratio * const_val * &eq_sign
    } else {
        &ratio * const_val * &eq_sign
    };
    let h_poly = gld.mul(&grd, limits).ok()?.scale(&ideal_coeff_scale);
    let scaled_target = factor_m.mul(&target_poly, limits).ok()?.scale(&ratio);
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: scaled_target.to_expr(),
        base: Some(sum_step),
        ideal_terms: vec![(h_poly.to_expr(), eq_step)],
    });
    let div_pos = if ratio.is_one() {
        factor_m_pos
    } else {
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        builder.push_step(L0Rule::MulPos(r_pos, factor_m_pos))
    };
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: div_pos,
        quotient: target_poly.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
