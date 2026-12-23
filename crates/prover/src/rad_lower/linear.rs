use super::*;

/// Try decomposing a polynomial `q` as `c * L^2 + d * S^2` (`c > 0, d >= 0`) with linear `L, S`.
fn find_linear_lower_bound(
    q_expr: &Expr,
    limits: PolyLimits,
) -> Option<(BigRational, Poly, BigRational, Poly)> {
    // Pattern A: syntactic sum of two squares `A^2 + B^2` (e.g. `a^2 + (1-b)^2` or `x^2 + 1`).
    if let Expr::Add(left, right) = q_expr {
        let extract_sq_base = |e: &Expr| -> Option<Poly> {
            match e {
                Expr::Pow(base, exp) => {
                    if let Expr::Num(r) = exp.as_ref()
                        && *r == BigRational::from_integer(BigInt::from(2))
                    {
                        return Poly::from_expr(base, limits).ok();
                    }
                    None
                }
                Expr::Num(r) if r.is_positive() => {
                    let ns = r.numer().sqrt();
                    let ds = r.denom().sqrt();
                    if &ns * &ns == *r.numer() && &ds * &ds == *r.denom() {
                        Some(Poly::constant(BigRational::new(ns, ds)))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        if let (Some(a), Some(b)) = (extract_sq_base(left), extract_sq_base(right)) {
            let half = BigRational::new(BigInt::from(1), BigInt::from(2));
            let lin = a.add(&b, limits).ok()?;
            let diff = a.sub(&b, limits).ok()?;
            return Some((half.clone(), lin, half, diff));
        }
    }

    // Pattern B: symmetric 2-variable quadratic form `A*x^2 + B*x*y + A*y^2` (`A > 0, -2A < B <= 2A`):
    // `Q = ((2A + B)/4)*(x + y)^2 + ((2A - B)/4)*(x - y)^2`!
    let q = Poly::from_expr(q_expr, limits).ok()?;
    if q.degree() == 2 && q.is_homogeneous() == Some(2) {
        let mut vars = Vec::new();
        for m in q.terms().keys() {
            for v in m.powers().keys() {
                if !vars.contains(v) {
                    vars.push(v.clone());
                }
            }
        }
        if vars.len() == 2 {
            let (vx, vy) = (&vars[0], &vars[1]);
            let m_xx = Poly::var(vx).pow(2, limits).ok()?;
            let m_yy = Poly::var(vy).pow(2, limits).ok()?;
            let m_xy = Poly::var(vx).mul(&Poly::var(vy), limits).ok()?;
            let coeff = |b: &Poly| -> BigRational {
                b.terms()
                    .keys()
                    .next()
                    .and_then(|m| q.terms().get(m).cloned())
                    .unwrap_or_else(BigRational::zero)
            };
            let a = coeff(&m_xx);
            let b = coeff(&m_xy);
            let c = coeff(&m_yy);
            let two = BigRational::from_integer(BigInt::from(2));
            let four = BigRational::from_integer(BigInt::from(4));
            if a.is_positive() && a == c {
                let c_lin = (&two * &a + &b) / &four;
                let d_sq = (&two * &a - &b) / &four;
                if c_lin.is_positive() && !d_sq.is_negative() {
                    let lin = Poly::var(vx).add(&Poly::var(vy), limits).ok()?;
                    let diff = Poly::var(vx).sub(&Poly::var(vy), limits).ok()?;
                    return Some((c_lin, lin, d_sq, diff));
                }
            }
        }
    }
    None
}

/// Pure-L0 Minkowski / completing-the-square lower bound for `sum sqrt(Q_i) >= R`.
pub fn prove_sqrt_sum_via_linear_lower(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() < 2 || raw_terms.len() > 4 {
        return None;
    }

    let mut rad_exprs: Vec<Expr> = Vec::with_capacity(raw_terms.len());
    let mut decomps: Vec<(BigRational, Poly, BigRational, Poly)> =
        Vec::with_capacity(raw_terms.len());
    for t in &raw_terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let decomp = find_linear_lower_bound(&args[0], limits)?;
        rad_exprs.push(args[0].clone());
        decomps.push(decomp);
    }

    // All terms must share the same `c > 0` so `sum sqrt(Q_i) >= sqrt(c) * (sum L_i)`.
    let common_c = decomps[0].0.clone();
    if !decomps.iter().all(|(c, _, _, _)| *c == common_c) {
        return None;
    }

    let mut sum_lin = Poly::zero();
    for (_, l, _, _) in &decomps {
        sum_lin = sum_lin.add(l, limits).ok()?;
    }

    // Reduced inequality: `sqrt(common_c) * sum_lin >= other_side`!
    let sqrt_c_expr = Expr::Call("sqrt".to_string(), vec![Expr::Num(common_c.clone())]);
    let red_lhs = Expr::mk_mul(sqrt_c_expr, sum_lin.to_expr());
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: red_lhs,
            op: RelOp::Ge,
            rhs: other_side.clone(),
        },
    };
    let SolveOutcome::Proved(red_cert) = strategy.solve(&red_prob, config) else {
        return None;
    };
    if red_cert.homogenization.is_some() {
        return None;
    }

    // Check which `L_i` are NOT already provably `>= 0` (we'll case-split on at most 3 of them).
    let mut check_b = CertBuilder::new(limits);
    check_b.seed_assumptions(problem);
    let mut split_indices: Vec<usize> = Vec::new();
    for (i, (_, l, _, _)) in decomps.iter().enumerate() {
        if check_b.prove_nonneg(&l.to_expr()).is_none() {
            split_indices.push(i);
        }
    }
    if split_indices.len() > 3 {
        return None;
    }

    lift_case_split_cert(problem, &red_cert, limits, &|leaf_prob, leaf_red| {
        build_rad_lower_tree(
            leaf_prob,
            &rad_exprs,
            &decomps,
            &common_c,
            other_side,
            leaf_red,
            &split_indices,
            limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn build_rad_lower_tree(
    problem: &Problem,
    rad_exprs: &[Expr],
    decomps: &[(BigRational, Poly, BigRational, Poly)],
    common_c: &BigRational,
    other_side: &Expr,
    red_cert: &ProofCert,
    remaining_splits: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some((&idx, rest)) = remaining_splits.split_first() {
        let split_expr = decomps[idx].1.to_expr();
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = build_rad_lower_tree(
            &nn_prob, rad_exprs, decomps, common_c, other_side, red_cert, rest, limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = build_rad_lower_tree(
            &np_prob, rad_exprs, decomps, common_c, other_side, red_cert, rest, limits,
        )?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr,
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Leaf: every `L_i` is now either provably `>= 0` OR provably `<= 0`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Lift all radicals from `red_cert` first so we can replay `red_cert` cleanly!
    // Wait: `red_cert` has `red_cert.radical_lifts` (including `sqrt(common_c)` and any `sqrt` in `other_side`).
    let mut rc_var_opt: Option<String> = None;
    let mut rc_nn_step_opt: Option<usize> = None;
    let mut rc_eq_step_opt: Option<usize> = None;
    let mut other_lifted = other_side.clone();

    let mut red_lift_remap: Vec<usize> = Vec::with_capacity(red_cert.radical_lifts.len());
    let mut red_step_remap: Vec<usize> = Vec::with_capacity(red_cert.steps.len());

    // First push any `red_cert.radical_lifts`? Wait: `red_cert.radical_lifts[j].nonneg_step` refers to `red_cert.steps`!
    // Replay `red_cert.steps` and `red_cert.radical_lifts`!
    // Since `red_cert.radical_lifts[j].nonneg_step` is an index in `red_cert.steps` BEFORE `RadicalNonNeg(j)`,
    // we can replay `red_cert.steps` in order and lazily create each lift when its `nonneg_step` is ready!
    // Even simpler: in `verify::checker`, `radical_lifts` are checked AFTER `steps`? No, `nonneg_step` must be `< step_idx`?
    // Actually `verify` checks `radical_lifts` upfront using `steps[lift.nonneg_step]`, wait — let's check:
    // `red_cert.steps` only uses `Assume(0..orig_assump_len)` (unchanged in `problem`!).
    let mut lift_created: Vec<Option<usize>> = vec![None; red_cert.radical_lifts.len()];
    for (li, rl) in red_cert.radical_lifts.iter().enumerate() {
        // Reserve lift index; we'll fill `nonneg_step` after replaying `red_cert.steps`!
        let new_li = builder.radical_lifts.len();
        builder.radical_lifts.push(rl.clone());
        lift_created[li] = Some(new_li);
        red_lift_remap.push(new_li);
        if rl.radicand == Expr::Num(common_c.clone()) && rl.degree == 2 {
            rc_var_opt = Some(rl.var.clone());
        }
        other_lifted = other_lifted.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }

    for rule in &red_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => {
                builder.push_step(L0Rule::AddNonNeg(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::MulNonNeg(a, b) => {
                builder.push_step(L0Rule::MulNonNeg(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::MulPos(a, b) => {
                builder.push_step(L0Rule::MulPos(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(red_step_remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| red_step_remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), red_step_remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: red_step_remap[*product_step],
                pos_factor_step: red_step_remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: red_step_remap[*lhs_nonneg],
                rhs_nonneg: red_step_remap[*rhs_nonneg],
                sq_diff: red_step_remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(li) => {
                let s = builder.push_step(L0Rule::RadicalNonNeg(red_lift_remap[*li]));
                if Some(&red_cert.radical_lifts[*li].var) == rc_var_opt.as_ref() {
                    rc_nn_step_opt = Some(s);
                }
                s
            }
            L0Rule::RadicalEq(li) => {
                let s = builder.push_step(L0Rule::RadicalEq(red_lift_remap[*li]));
                if Some(&red_cert.radical_lifts[*li].var) == rc_var_opt.as_ref() {
                    rc_eq_step_opt = Some(s);
                }
                s
            }
            _ => return None,
        };
        red_step_remap.push(nid);
    }
    // Remap `nonneg_step` in the copied `red_cert.radical_lifts`!
    for (li, &new_li) in red_lift_remap.iter().enumerate() {
        builder.radical_lifts[new_li].nonneg_step =
            red_step_remap[red_cert.radical_lifts[li].nonneg_step];
    }
    let red_concl = red_step_remap[red_cert.conclusion];

    // Ensure `sqrt(common_c)` is lifted!
    let (rc_var, rc_nn, rc_eq) =
        if let (Some(rv), Some(rnn), Some(req)) = (rc_var_opt, rc_nn_step_opt, rc_eq_step_opt) {
            (rv, rnn, req)
        } else {
            let c_pos = builder.push_step(L0Rule::ConstPos(common_c.clone()));
            let li = builder.radical_lifts.len();
            let rv = "__rlc".to_string();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: Expr::Num(common_c.clone()),
                nonneg_step: c_pos,
                degree: 2,
            });
            let rnn = builder.push_step(L0Rule::RadicalNonNeg(li));
            let req = builder.push_step(L0Rule::RadicalEq(li));
            (rv, rnn, req)
        };

    // Now for each `i`, lift `r_i = sqrt(Q_i)` and prove `r_i - r_c * L_i >= 0`!
    let mut sum_diff_step: Option<usize> = None;
    let mut r_vars: Vec<String> = Vec::with_capacity(rad_exprs.len());
    for (i, (q_expr, (_, l_poly, d_coeff, s_poly))) in
        rad_exprs.iter().zip(decomps.iter()).enumerate()
    {
        // Prove `Q_i >= 0` from `Q_i = c * L_i^2 + d * S_i^2`!
        let c_pos = builder.push_step(L0Rule::ConstPos(common_c.clone()));
        let l_sq = builder.push_step(L0Rule::SquareNonNeg(l_poly.to_expr()));
        let term1 = builder.push_step(L0Rule::MulNonNeg(c_pos, l_sq));
        let q_nn_base = if d_coeff.is_zero() {
            term1
        } else {
            let d_pos = builder.push_step(L0Rule::ConstPos(d_coeff.clone()));
            let s_sq = builder.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
            let term2 = builder.push_step(L0Rule::MulNonNeg(d_pos, s_sq));
            builder.push_step(L0Rule::AddNonNeg(term1, term2))
        };
        let q_nn = builder.push_step(L0Rule::PolyIdentity {
            target: q_expr.clone(),
            base: Some(q_nn_base),
            ideal_terms: vec![],
        });

        let rv = format!("__rlq{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: q_expr.clone(),
            nonneg_step: q_nn,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));
        r_vars.push(rv.clone());

        let diff_i_step = if let Some(l_nn) = builder.prove_nonneg(&l_poly.to_expr()) {
            // `L_i >= 0`: prove `r_i^2 - (r_c * L_i)^2 = d * S_i^2 >= 0` modulo `r_eq, rc_eq`, then `NonNegSquareDiff`!
            let rc_l_nn = builder.push_step(L0Rule::MulNonNeg(rc_nn, l_nn));
            let rhs_sq_base = if d_coeff.is_zero() {
                builder.push_step(L0Rule::ConstZero)
            } else {
                let d_pos = builder.push_step(L0Rule::ConstPos(d_coeff.clone()));
                let s_sq = builder.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
                builder.push_step(L0Rule::MulNonNeg(d_pos, s_sq))
            };
            // `r_i^2 - r_c^2 * L_i^2 = d*S_i^2 + (r_i^2 - Q_i) - L_i^2 * (r_c^2 - c)`!
            let sq_diff_target = Poly::var(&rv)
                .pow(2, limits)
                .ok()?
                .sub(
                    &Poly::var(&rc_var)
                        .pow(2, limits)
                        .ok()?
                        .mul(&l_poly.pow(2, limits).ok()?, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let neg_l2 = l_poly.pow(2, limits).ok()?.neg();
            let sq_diff = builder.push_step(L0Rule::PolyIdentity {
                target: sq_diff_target.to_expr(),
                base: Some(rhs_sq_base),
                ideal_terms: vec![(Expr::int(1), r_eq), (neg_l2.to_expr(), rc_eq)],
            });
            builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: r_nn,
                rhs_nonneg: rc_l_nn,
                sq_diff,
            })
        } else {
            // `-L_i >= 0`: `r_i + r_c * (-L_i) >= 0` directly!
            let neg_l_nn = builder.prove_nonneg(&l_poly.neg().to_expr())?;
            let prod = builder.push_step(L0Rule::MulNonNeg(rc_nn, neg_l_nn));
            builder.push_step(L0Rule::AddNonNeg(r_nn, prod))
        };

        sum_diff_step = Some(match sum_diff_step {
            None => diff_i_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, diff_i_step)),
        });
    }

    // Add `sum (r_i - r_c * L_i) >= 0` to `red_concl` (`d_other * (r_c * sum L_i - other) >= 0`)!
    let sum_diff = sum_diff_step?;
    let (on, od) = Poly::rational_from_expr(&other_lifted, limits).ok()?;
    let d_other_pos = builder.prove_pos(&od.to_expr())?;
    let scaled_diff = builder.push_step(L0Rule::MulNonNeg(d_other_pos, sum_diff));
    let total = builder.push_step(L0Rule::AddNonNeg(scaled_diff, red_concl));

    // Target: `od * (sum r_i) - on >= 0`!
    let mut sum_r = Poly::zero();
    for rv in &r_vars {
        sum_r = sum_r.add(&Poly::var(rv), limits).ok()?;
    }
    let target = od.mul(&sum_r, limits).ok()?.sub(&on, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
