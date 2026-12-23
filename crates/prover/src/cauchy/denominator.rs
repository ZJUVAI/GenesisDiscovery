use super::*;

/// Detect a pair of equal-coefficient positive power terms `c*(x^p + y^p)` (`p in {3, 4, 5}`)
/// inside denominator `d_poly`, returning `(d_lower, c, var_x, var_y, p)` where `d_poly >= d_lower`.
fn detect_denom_pow_pair(
    d_poly: &Poly,
    vars: &[String],
    limits: PolyLimits,
) -> Option<(Poly, BigRational, String, String, u32)> {
    for p in [3u32, 4u32, 5u32] {
        let mut candidates: Vec<(String, BigRational)> = Vec::new();
        for (m, c) in d_poly.terms() {
            if c.is_positive()
                && m.powers().len() == 1
                && let Some((v, &e)) = m.powers().iter().next()
                && e == p
                && vars.contains(v)
            {
                candidates.push((v.clone(), c.clone()));
            }
        }
        for i in 0..candidates.len() {
            for j in (i + 1)..candidates.len() {
                if candidates[i].1 == candidates[j].1 {
                    let c = candidates[i].1.clone();
                    let vx = &candidates[i].0;
                    let vy = &candidates[j].0;
                    let px = Poly::var(vx);
                    let py = Poly::var(vy);
                    let orig_pair = px
                        .pow(p, limits)
                        .ok()?
                        .add(&py.pow(p, limits).ok()?, limits)
                        .ok()?
                        .scale(&c);
                    let lb_pair = match p {
                        3 => px
                            .mul(&py, limits)
                            .ok()?
                            .mul(&px.add(&py, limits).ok()?, limits)
                            .ok()?
                            .scale(&c),
                        4 => {
                            let x2_y2 = px
                                .pow(2, limits)
                                .ok()?
                                .add(&py.pow(2, limits).ok()?, limits)
                                .ok()?;
                            px.mul(&py, limits)
                                .ok()?
                                .mul(&x2_y2, limits)
                                .ok()?
                                .scale(&c)
                        }
                        5 => px
                            .pow(2, limits)
                            .ok()?
                            .mul(&py.pow(2, limits).ok()?, limits)
                            .ok()?
                            .mul(&px.add(&py, limits).ok()?, limits)
                            .ok()?
                            .scale(&c),
                        _ => unreachable!(),
                    };
                    let d_lower = d_poly
                        .sub(&orig_pair, limits)
                        .ok()?
                        .add(&lb_pair, limits)
                        .ok()?;
                    return Some((d_lower, c, vx.clone(), vy.clone(), p));
                }
            }
        }
    }
    None
}

/// Pure-L0 Termwise Denominator Power-Sum AM-GM Bounding for upper-bound rational sums
/// `sum_i (N_i / D_i) <= R` (or `< R`, or `R >= sum ...`):
/// Replaces `c*(x^3 + y^3) >= c*xy(x+y)`, `c*(x^4 + y^4) >= c*xy(x^2+y^2)`, or
/// `c*(x^5 + y^5) >= c*x^2*y^2*(x+y)` inside each denominator `D_i`, solves the simplified
/// upper-bound inequality, and inline-expands the exact L0 gap proof!
pub fn prove_via_denom_pow_amgm(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    type TermInfo = (Poly, Poly, Poly, Option<(BigRational, String, String, u32)>);
    let mut terms: Vec<TermInfo> = Vec::with_capacity(k);
    let mut lowered_any = false;
    let mut red_exprs: Vec<Expr> = Vec::with_capacity(k);

    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if let Some((d_low, c, vx, vy, p)) = detect_denom_pow_pair(&d_p, &problem.variables, limits)
        {
            lowered_any = true;
            red_exprs.push(Expr::mk_div(n_p.to_expr(), d_low.to_expr()));
            terms.push((n_p, d_p, d_low, Some((c, vx, vy, p))));
        } else {
            red_exprs.push(t.clone());
            terms.push((n_p, d_p.clone(), d_p, None));
        }
    }
    if !lowered_any {
        return None;
    }

    let red_sum = red_exprs.into_iter().reduce(Expr::mk_add)?;
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: red_sum,
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: red_sum,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };
    if !quick_numeric_check(&reduced_prob) {
        return None;
    }

    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        prove_via_complement_titu(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })
    .or_else(|| {
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;
    if !reduced_cert.radical_lifts.is_empty() || reduced_cert.case_split.is_some() {
        return None;
    }

    // Build combined 100% pure-L0 certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut d_orig_pos = Vec::with_capacity(k);
    let mut d_low_pos = Vec::with_capacity(k);
    let mut d_orig_prod_pos: Option<usize> = None;
    let mut d_low_prod = Poly::one();
    let mut d_low_prod_pos: Option<usize> = None;
    for (_, d_orig, d_low, _) in &terms {
        let dop = builder.prove_pos(&d_orig.to_expr())?;
        let dlp = builder.prove_pos(&d_low.to_expr())?;
        d_orig_pos.push(dop);
        d_low_pos.push(dlp);
        d_orig_prod_pos = Some(match d_orig_prod_pos {
            None => dop,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dop)),
        });
        d_low_prod = d_low_prod.mul(d_low, limits).ok()?;
        d_low_prod_pos = Some(match d_low_prod_pos {
            None => dlp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dlp)),
        });
    }
    let d_orig_prod_pos = d_orig_prod_pos?;
    let d_low_prod_pos = d_low_prod_pos?;

    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Emit each termwise gap `N_i * (D_i - D_i') * d_other * prod_{j != i} (D_j * D_j') >= 0`!
    let mut total_gap: Option<usize> = None;
    for (i, (n_p, _, _, info)) in terms.iter().enumerate() {
        let Some((c, vx, vy, p)) = info else {
            continue;
        };
        let n_nn = builder.prove_nonneg(&n_p.to_expr())?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(vx.clone()),
            Expr::Var(vy.clone()),
        )));
        let c_pos = builder.push_step(L0Rule::ConstPos(c.clone()));
        let mut gap_i = builder.push_step(L0Rule::MulNonNeg(c_pos, sq));
        match p {
            3 => {
                let x_plus_y = builder
                    .prove_nonneg(&Expr::mk_add(Expr::Var(vx.clone()), Expr::Var(vy.clone())))?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, x_plus_y));
            }
            4 => {
                let q = Expr::mk_add(
                    Expr::mk_add(
                        Expr::mk_pow(Expr::Var(vx.clone()), Expr::int(2)),
                        Expr::mk_mul(Expr::Var(vx.clone()), Expr::Var(vy.clone())),
                    ),
                    Expr::mk_pow(Expr::Var(vy.clone()), Expr::int(2)),
                );
                let q_nn = builder.prove_nonneg(&q)?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, q_nn));
            }
            5 => {
                let x_plus_y = builder
                    .prove_nonneg(&Expr::mk_add(Expr::Var(vx.clone()), Expr::Var(vy.clone())))?;
                let q = Expr::mk_add(
                    Expr::mk_add(
                        Expr::mk_pow(Expr::Var(vx.clone()), Expr::int(2)),
                        Expr::mk_mul(Expr::Var(vx.clone()), Expr::Var(vy.clone())),
                    ),
                    Expr::mk_pow(Expr::Var(vy.clone()), Expr::int(2)),
                );
                let q_nn = builder.prove_nonneg(&q)?;
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, x_plus_y));
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, q_nn));
            }
            _ => return None,
        }
        gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, n_nn));
        if let Some(do_pos) = d_other_pos {
            gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, do_pos));
        }
        for j in 0..k {
            if j != i {
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, d_orig_pos[j]));
                gap_i = builder.push_step(L0Rule::MulNonNeg(gap_i, d_low_pos[j]));
            }
        }
        total_gap = Some(match total_gap {
            None => gap_i,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, gap_i)),
        });
    }

    // Splice `reduced_cert` and multiply by `prod_i D_i > 0`!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let red_concl = reduced_cert.conclusion + offset;
    let scaled_red = if is_strict {
        builder.push_step(L0Rule::MulPos(red_concl, d_orig_prod_pos))
    } else {
        builder.push_step(L0Rule::MulNonNeg(red_concl, d_orig_prod_pos))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_red, total_gap?));

    // Match `d_low_prod * target_poly` and divide by `d_low_prod > 0`!
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: d_low_prod.mul(&target_poly, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: d_low_prod_pos,
        quotient: target_poly.to_expr(),
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
