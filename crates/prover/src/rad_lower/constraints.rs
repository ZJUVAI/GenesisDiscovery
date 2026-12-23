use super::*;

/// Relax `>=` assumptions containing `sqrt(x * y)` via `sqrt(x*y) <= (x + y)/2` in pure L0!
/// Solves e.g. `a*sqrt(b*c) + b*sqrt(c*a) + c*sqrt(a*b) >= 1 |- a+b+c >= sqrt(3)`.
pub fn prove_via_assump_sqrt_amgm(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    // Find an assumption `lhs >= rhs` (or `<=`) that has `sqrt(u * v)` terms on the larger side.
    let mut target_idx: Option<usize> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op == RelOp::Ge && a.lhs.has_radicals() && !a.rhs.has_radicals() {
            target_idx = Some(idx);
            break;
        }
    }
    let assump_idx = target_idx?;
    let orig_a = &problem.assumptions[assump_idx];

    let mut terms = Vec::new();
    flatten_add(&orig_a.lhs, &mut terms);
    if terms.is_empty() || terms.len() > 6 {
        return None;
    }

    // Parse each term as `P_i * sqrt(X_i * Y_i)` (with `P_i >= 0`, `X_i, Y_i >= 0`).
    let mut parsed: Vec<(Poly, Expr, Poly, Poly)> = Vec::new();
    let mut relaxed_lhs: Option<Expr> = None;
    for t in &terms {
        let (coeff_p, rad_e) = match t {
            Expr::Mul(a, b) => {
                if let Expr::Call(n, args) = b.as_ref()
                    && n == "sqrt"
                    && args.len() == 1
                {
                    (Poly::from_expr(a, limits).ok()?, args[0].clone())
                } else if let Expr::Call(n, args) = a.as_ref()
                    && n == "sqrt"
                    && args.len() == 1
                {
                    (Poly::from_expr(b, limits).ok()?, args[0].clone())
                } else {
                    return None;
                }
            }
            Expr::Call(n, args) if n == "sqrt" && args.len() == 1 => (Poly::one(), args[0].clone()),
            _ => return None,
        };
        let Expr::Mul(x_e, y_e) = &rad_e else {
            return None;
        };
        let xp = Poly::from_expr(x_e, limits).ok()?;
        let yp = Poly::from_expr(y_e, limits).ok()?;
        let half = BigRational::new(BigInt::from(1), BigInt::from(2));
        let am_term = coeff_p
            .mul(&xp.add(&yp, limits).ok()?, limits)
            .ok()?
            .scale(&half)
            .to_expr();
        relaxed_lhs = Some(match relaxed_lhs {
            None => am_term,
            Some(prev) => Expr::mk_add(prev, am_term),
        });
        parsed.push((coeff_p, rad_e, xp, yp));
    }
    let relaxed_lhs = relaxed_lhs?;

    let mut relaxed_prob = problem.clone();
    relaxed_prob.assumptions[assump_idx] = Relation {
        lhs: relaxed_lhs.clone(),
        op: RelOp::Ge,
        rhs: orig_a.rhs.clone(),
    };
    let SolveOutcome::Proved(sub_cert) = strategy.solve(&relaxed_prob, config) else {
        return None;
    };
    if sub_cert.case_split.is_some() || sub_cert.homogenization.is_some() {
        return None;
    }

    // Build pure-L0 proof on `problem`:
    // 1. Lift each `r_i = sqrt(X_i * Y_i)` and prove `P_i * ((X_i + Y_i)/2 - r_i) >= 0`.
    // 2. Add to `Assume(assump_idx)` (`sum P_i * r_i - rhs >= 0`) to derive `relaxed_lhs - rhs >= 0`!
    // 3. Replay `sub_cert`, mapping `Assume(assump_idx)` -> that derived step!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let orig_a_step = builder.push_step(L0Rule::Assume(assump_idx));
    let mut lift_diff_acc: Option<usize> = None;
    for (i, (cp, rad_e, xp, yp)) in parsed.iter().enumerate() {
        let cp_nn = builder.prove_nonneg(&cp.to_expr())?;
        let x_nn = builder.prove_nonneg(&xp.to_expr())?;
        let y_nn = builder.prove_nonneg(&yp.to_expr())?;
        let xy_nn = builder.push_step(L0Rule::MulNonNeg(x_nn, y_nn));
        let xy_id = builder.push_step(L0Rule::PolyIdentity {
            target: rad_e.clone(),
            base: Some(xy_nn),
            ideal_terms: vec![],
        });
        let rv = format!("__aam{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_e.clone(),
            nonneg_step: xy_id,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));

        let half = BigRational::new(BigInt::from(1), BigInt::from(2));
        let half_s = builder.push_step(L0Rule::ConstPos(half.clone()));
        let sum_xy = builder.push_step(L0Rule::AddNonNeg(x_nn, y_nn));
        let am_nn = builder.push_step(L0Rule::MulNonNeg(half_s, sum_xy));
        // `((X + Y)/2)^2 - r^2 = (1/4)*(X - Y)^2 - (r^2 - X*Y) >= 0`!
        let qtr_s = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(4),
        )));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(xp.sub(yp, limits).ok()?.to_expr()));
        let qtr_diff_sq = builder.push_step(L0Rule::MulNonNeg(qtr_s, diff_sq));
        let am_poly = xp.add(yp, limits).ok()?.scale(&half);
        let sq_diff_target = am_poly
            .pow(2, limits)
            .ok()?
            .sub(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff = builder.push_step(L0Rule::PolyIdentity {
            target: sq_diff_target.to_expr(),
            base: Some(qtr_diff_sq),
            ideal_terms: vec![(Expr::int(-1), r_eq)],
        });
        let am_ge_r = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: am_nn,
            rhs_nonneg: r_nn,
            sq_diff,
        });
        let scaled = builder.push_step(L0Rule::MulNonNeg(cp_nn, am_ge_r));
        lift_diff_acc = Some(match lift_diff_acc {
            None => scaled,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
        });
    }
    let diff_sum = lift_diff_acc?;
    let relaxed_raw = builder.push_step(L0Rule::AddNonNeg(orig_a_step, diff_sum));
    let relaxed_target = Poly::from_expr(&relaxed_lhs, limits)
        .ok()?
        .sub(&Poly::from_expr(&orig_a.rhs, limits).ok()?, limits)
        .ok()?;
    let relaxed_assump_step = builder.push_step(L0Rule::PolyIdentity {
        target: relaxed_target.to_expr(),
        base: Some(relaxed_raw),
        ideal_terms: vec![],
    });

    // Replay `sub_cert`!
    let mut sub_lift_remap: Vec<usize> = Vec::with_capacity(sub_cert.radical_lifts.len());
    for rl in &sub_cert.radical_lifts {
        let new_li = builder.radical_lifts.len();
        builder.radical_lifts.push(rl.clone());
        sub_lift_remap.push(new_li);
    }
    let mut remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) if *idx == assump_idx => relaxed_assump_step,
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: remap[*lhs_nonneg],
                rhs_nonneg: remap[*rhs_nonneg],
                sq_diff: remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(li) => {
                builder.push_step(L0Rule::RadicalNonNeg(sub_lift_remap[*li]))
            }
            L0Rule::RadicalEq(li) => builder.push_step(L0Rule::RadicalEq(sub_lift_remap[*li])),
            _ => return None,
        };
        remap.push(nid);
    }
    for (li, &new_li) in sub_lift_remap.iter().enumerate() {
        builder.radical_lifts[new_li].nonneg_step = remap[sub_cert.radical_lifts[li].nonneg_step];
    }
    let cert = builder.finish(remap[sub_cert.conclusion]);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Mixed-Denominator Cauchy-Schwarz Lower Bound:
/// For `sum_i P_i / (Q_i + sqrt((X_i + Y_i)*(X_i + Z_i))) <= R` (e.g.
/// `x / (x + sqrt((x+y)*(x+z))) + ... <= 1`), uses the pure-L0 bound
/// `sqrt((X + Y)*(X + Z)) >= X + sqrt(Y * Z)` (since `(X+Y)(X+Z) - (X+r)^2 = X*(Y+Z - 2r)` and
/// `(Y+Z)^2 - 4*Y*Z = (Y - Z)^2 >= 0`!), reducing to `sum_i P_i / (Q_i + X_i + sqrt(Y_i*Z_i)) <= R`
/// which `strategy.solve` (`sqrt_var_subst` + Buffalo Way) proves in < 2 ms!
pub fn prove_mixed_denom_sqrt_cauchy(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if !(2..=4).contains(&raw_terms.len()) {
        return None;
    }

    // Parse each term as `P_i / (Q_i + sqrt((X_i + Y_i)*(X_i + Z_i)))`!
    struct MixedTerm {
        p: Poly,
        q: Poly,
        raw_rad: Expr,
        x: Poly,
        y: Poly,
        z: Poly,
    }
    let mut parsed: Vec<MixedTerm> = Vec::with_capacity(raw_terms.len());
    let mut reduced_terms: Vec<Expr> = Vec::with_capacity(raw_terms.len());
    for t in &raw_terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let p = Poly::from_expr(num, limits).ok()?;
        let Expr::Add(da, db) = den.as_ref() else {
            return None;
        };
        let (q_e, rad_e) = if let Expr::Call(n, args) = db.as_ref()
            && n == "sqrt"
            && args.len() == 1
        {
            (da.as_ref(), &args[0])
        } else if let Expr::Call(n, args) = da.as_ref()
            && n == "sqrt"
            && args.len() == 1
        {
            (db.as_ref(), &args[0])
        } else {
            return None;
        };
        let q = Poly::from_expr(q_e, limits).ok()?;
        let Expr::Mul(f1, f2) = rad_e else {
            return None;
        };
        let p1 = Poly::from_expr(f1, limits).ok()?;
        let p2 = Poly::from_expr(f2, limits).ok()?;
        // Find common positive term `x` shared by `p1` and `p2`: `p1 = x + y`, `p2 = x + z`.
        let mut x = Poly::zero();
        for (m, c1) in p1.terms() {
            if let Some(c2) = p2.terms().get(m)
                && c1 == c2
                && c1.is_positive()
            {
                let mut mp = Poly::constant(c1.clone());
                for (v, &e) in m.powers() {
                    mp = mp.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                }
                x = x.add(&mp, limits).ok()?;
            }
        }
        if x.is_zero() {
            return None;
        }
        let y = p1.sub(&x, limits).ok()?;
        let z = p2.sub(&x, limits).ok()?;
        if y.is_zero() || z.is_zero() {
            return None;
        }
        let yz_expr = y.mul(&z, limits).ok()?.to_expr();
        let qx_expr = q.add(&x, limits).ok()?.to_expr();
        let red_den = Expr::mk_add(qx_expr, Expr::Call("sqrt".to_string(), vec![yz_expr]));
        reduced_terms.push(Expr::mk_div(p.to_expr(), red_den));
        parsed.push(MixedTerm {
            p,
            q,
            raw_rad: rad_e.clone(),
            x,
            y,
            z,
        });
    }

    let red_sum = reduced_terms.into_iter().reduce(Expr::mk_add)?;
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: if sum_on_lhs {
            Relation {
                lhs: red_sum,
                op: RelOp::Le,
                rhs: other_side.clone(),
            }
        } else {
            Relation {
                lhs: other_side.clone(),
                op: RelOp::Ge,
                rhs: red_sum,
            }
        },
    };
    let SolveOutcome::Proved(red_cert) = strategy.solve(&red_prob, config) else {
        return None;
    };
    if red_cert.homogenization.is_some() {
        return None;
    }

    lift_case_split_cert(problem, &red_cert, limits, &|leaf_prob, leaf_red| {
        if leaf_red.homogenization.is_some() {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);

        // Replay `leaf_red` first (which lifts `sqrt(Y_i * Z_i)` and proves `red_prob`!).
        let mut lift_remap = Vec::with_capacity(leaf_red.radical_lifts.len());
        let mut yz_var_map: std::collections::BTreeMap<Poly, (String, usize, usize)> =
            std::collections::BTreeMap::new();
        for rl in &leaf_red.radical_lifts {
            let new_li = builder.radical_lifts.len();
            builder.radical_lifts.push(rl.clone());
            lift_remap.push(new_li);
        }
        let mut step_remap = Vec::with_capacity(leaf_red.steps.len());
        for rule in &leaf_red.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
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
                    target: target.clone(),
                    base: base.map(|b| step_remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.clone(), step_remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: step_remap[*product_step],
                    pos_factor_step: step_remap[*pos_factor_step],
                    quotient: quotient.clone(),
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
                L0Rule::RadicalNonNeg(li) => {
                    builder.push_step(L0Rule::RadicalNonNeg(lift_remap[*li]))
                }
                L0Rule::RadicalEq(li) => builder.push_step(L0Rule::RadicalEq(lift_remap[*li])),
                _ => return None,
            };
            step_remap.push(nid);
        }
        for (li, &new_li) in lift_remap.iter().enumerate() {
            builder.radical_lifts[new_li].nonneg_step =
                step_remap[leaf_red.radical_lifts[li].nonneg_step];
            let rl = &builder.radical_lifts[new_li];
            if rl.degree == 2
                && let Ok(rp) = Poly::from_expr(&rl.radicand, limits)
            {
                let v = rl.var.clone();
                let rnn = builder.push_step(L0Rule::RadicalNonNeg(new_li));
                let req = builder.push_step(L0Rule::RadicalEq(new_li));
                yz_var_map.insert(rp, (v, rnn, req));
            }
        }
        let red_concl = step_remap[leaf_red.conclusion];

        // Now lift each `R_i = sqrt((X_i + Y_i)*(X_i + Z_i))` and prove `R_i - (X_i + r_i) >= 0`!
        let mut orig_den_polys = Vec::with_capacity(parsed.len());
        let mut orig_den_pos = Vec::with_capacity(parsed.len());
        let mut red_den_polys = Vec::with_capacity(parsed.len());
        let mut red_den_pos = Vec::with_capacity(parsed.len());
        let mut gap_steps = Vec::with_capacity(parsed.len());

        for (i, mt) in parsed.iter().enumerate() {
            let yz_p = mt.y.mul(&mt.z, limits).ok()?;
            let (r_yz_var, r_yz_nn, r_yz_eq) = yz_var_map.get(&yz_p)?.clone();
            let rad_p = Poly::from_expr(&mt.raw_rad, limits).ok()?;
            let rad_pos = builder.prove_pos(&rad_p.to_expr())?;
            let big_r = format!("__mdr{i}");
            let big_li = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: big_r.clone(),
                radicand: mt.raw_rad.clone(),
                nonneg_step: rad_pos,
                degree: 2,
            });
            let big_r_nn = builder.push_step(L0Rule::RadicalNonNeg(big_li));
            let big_r_eq = builder.push_step(L0Rule::RadicalEq(big_li));

            // Prove `Y + Z - 2 * r_yz >= 0` via `NonNegSquareDiff` on `(Y + Z)^2 - 4 * r_yz^2 = (Y - Z)^2 - 4*(r_yz^2 - Y*Z) >= 0`!
            let y_nn = builder.prove_nonneg(&mt.y.to_expr())?;
            let z_nn = builder.prove_nonneg(&mt.z.to_expr())?;
            let y_plus_z = builder.push_step(L0Rule::AddNonNeg(y_nn, z_nn));
            let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
            let two_r_yz = builder.push_step(L0Rule::MulNonNeg(two_s, r_yz_nn));
            let yz_diff_sq = builder.push_step(L0Rule::SquareNonNeg(
                mt.y.sub(&mt.z, limits).ok()?.to_expr(),
            ));
            let sq_d1_target =
                mt.y.add(&mt.z, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?
                    .sub(
                        &Poly::var(&r_yz_var)
                            .pow(2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(4.into())),
                        limits,
                    )
                    .ok()?;
            let sq_d1 = builder.push_step(L0Rule::PolyIdentity {
                target: sq_d1_target.to_expr(),
                base: Some(yz_diff_sq),
                ideal_terms: vec![(Expr::int(-4), r_yz_eq)],
            });
            let am_ge_gm = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: y_plus_z,
                rhs_nonneg: two_r_yz,
                sq_diff: sq_d1,
            });

            // Prove `big_r^2 - (X + r_yz)^2 = X*(Y + Z - 2*r_yz) + (big_r^2 - (X+Y)(X+Z)) - (r_yz^2 - Y*Z) >= 0`!
            let x_nn = builder.prove_nonneg(&mt.x.to_expr())?;
            let x_times_gap = builder.push_step(L0Rule::MulNonNeg(x_nn, am_ge_gm));
            let x_plus_r_nn = builder.push_step(L0Rule::AddNonNeg(x_nn, r_yz_nn));
            let sq_d2_target = Poly::var(&big_r)
                .pow(2, limits)
                .ok()?
                .sub(
                    &mt.x
                        .add(&Poly::var(&r_yz_var), limits)
                        .ok()?
                        .pow(2, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let sq_d2 = builder.push_step(L0Rule::PolyIdentity {
                target: sq_d2_target.to_expr(),
                base: Some(x_times_gap),
                ideal_terms: vec![(Expr::int(1), big_r_eq), (Expr::int(-1), r_yz_eq)],
            });
            let big_r_ge = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: big_r_nn,
                rhs_nonneg: x_plus_r_nn,
                sq_diff: sq_d2,
            });

            // Multiply by `P_i >= 0`: `P_i * ((Q_i + big_r) - (Q_i + X_i + r_yz)) >= 0`!
            let p_nn = builder.prove_nonneg(&mt.p.to_expr())?;
            let gap_i = builder.push_step(L0Rule::MulNonNeg(p_nn, big_r_ge));
            gap_steps.push(gap_i);

            let q_pos = builder.prove_pos(&mt.q.to_expr())?;
            let o_den_p = mt.q.add(&Poly::var(&big_r), limits).ok()?;
            let o_den_s = builder.push_step(L0Rule::AddNonNeg(q_pos, big_r_nn));
            let r_den_p =
                mt.q.add(&mt.x, limits)
                    .ok()?
                    .add(&Poly::var(&r_yz_var), limits)
                    .ok()?;
            let r_den_s = builder.push_step(L0Rule::AddNonNeg(q_pos, x_plus_r_nn));
            orig_den_polys.push(o_den_p);
            orig_den_pos.push(o_den_s);
            red_den_polys.push(r_den_p);
            red_den_pos.push(r_den_s);
        }

        // Combine: `prod(orig_dens) * red_concl + d_other * sum_i gap_i * prod_{j!=i} (orig_den_j * red_den_j) >= 0`!
        let (on, od) = Poly::rational_from_expr(other_side, limits).ok()?;
        let _ = on;
        let od_pos = builder.prove_pos(&od.to_expr())?;
        let mut prod_orig_s = od_pos;
        let mut prod_orig_p = Poly::one();
        let mut prod_red_s =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(1.into())));
        let mut prod_red_p = Poly::one();
        for i in 0..parsed.len() {
            prod_orig_s = builder.push_step(L0Rule::MulPos(prod_orig_s, orig_den_pos[i]));
            prod_orig_p = prod_orig_p.mul(&orig_den_polys[i], limits).ok()?;
            prod_red_s = builder.push_step(L0Rule::MulPos(prod_red_s, red_den_pos[i]));
            prod_red_p = prod_red_p.mul(&red_den_polys[i], limits).ok()?;
        }
        // `red_concl` already has factor `od * prod_red_p`; multiply it by `prod_orig_p`!
        let mut prod_orig_only =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(1.into())));
        for &s in &orig_den_pos {
            prod_orig_only = builder.push_step(L0Rule::MulPos(prod_orig_only, s));
        }
        let mut total = builder.push_step(L0Rule::MulNonNeg(prod_orig_only, red_concl));
        for (i, &gs) in gap_steps.iter().enumerate() {
            let mut t = builder.push_step(L0Rule::MulNonNeg(od_pos, gs));
            for j in 0..parsed.len() {
                if j != i {
                    t = builder.push_step(L0Rule::MulNonNeg(t, orig_den_pos[j]));
                    t = builder.push_step(L0Rule::MulNonNeg(t, red_den_pos[j]));
                }
            }
            total = builder.push_step(L0Rule::AddNonNeg(total, t));
        }
        let _ = prod_orig_s;

        // Register lifted denominator guards `(Q_i + big_r) > 0` for `verify_proof`!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        for (dp, &ds) in orig_den_polys.iter().zip(orig_den_pos.iter()) {
            builder.pos_steps.insert(dp.clone(), ds);
            builder.nonneg_steps.insert(dp.clone(), ds);
            builder.nz_steps.insert(dp.clone(), ds);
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
        let target = match leaf_prob.goal.op {
            RelOp::Ge => raw,
            RelOp::Le => raw.neg(),
            _ => return None,
        };
        let lifted_target = prod_red_p.mul(&target, limits).ok()?;
        let prod_id = builder.push_step(L0Rule::PolyIdentity {
            target: lifted_target.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_id,
            pos_factor_step: prod_red_s,
            quotient: target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}
