use super::*;

/// Step H: Pure-L0 Positive Variable Rescaling (`v_i = r_i * u_i`, `r_i > 0` rational).
///
/// For 2–4 variable positive-orthant inequalities whose equality point `(r_1, ..., r_n)` is a
/// non-unit positive rational tuple (e.g., `(2, 4, 8)` in `abc / ((1+a)(a+b)(b+c)(c+16)) <= 1/81`),
/// rescales `v_i = r_i * u_i` so equality moves to `(1, ..., 1)`, solves the centered problem,
/// and replays the exact linear isomorphism `u_i = (1/r_i) * v_i` back into pure L0!
pub(super) fn prove_via_pos_rescale(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    // Skip if there is an equality constraint (handled by homogenization/subst).
    if problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || a.lhs.has_transcendental()
            || a.rhs.has_transcendental()
    }) {
        return None;
    }

    // Require every variable to have a simple `v_i > 0` or `v_i >= 0` assumption.
    let mut simple_sign_idx: BTreeMap<usize, (String, bool)> = BTreeMap::new();
    let mut covered_vars: BTreeSet<String> = BTreeSet::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if let Expr::Var(v) = &a.lhs
            && a.rhs == Expr::int(0)
            && matches!(a.op, RelOp::Gt | RelOp::Ge)
        {
            simple_sign_idx.insert(idx, (v.clone(), a.op == RelOp::Gt));
            covered_vars.insert(v.clone());
        }
    }
    if covered_vars.len() != n {
        return None;
    }

    // Clear goal to `F(v) >= 0`.
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let goal_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    // If `(1, ..., 1)` is already a zero, no rescaling needed.
    let ones_pt: BTreeMap<String, BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), BigRational::one()))
        .collect();
    let goal_expr = goal_poly.to_expr();
    if goal_expr.eval_rational(&ones_pt).is_ok_and(|v| v.is_zero()) {
        return None;
    }

    // Collect non-sign inequality assumptions as `A_j(v) >= 0`.
    let mut ineq_exprs: Vec<Expr> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if simple_sign_idx.contains_key(&idx) {
            continue;
        }
        let e = match a.op {
            RelOp::Ge | RelOp::Gt => Expr::mk_sub(a.lhs.clone(), a.rhs.clone()),
            RelOp::Le | RelOp::Lt => Expr::mk_sub(a.rhs.clone(), a.lhs.clone()),
            _ => continue,
        };
        ineq_exprs.push(e);
    }

    // Fast log-space coordinate descent on the ORIGINAL rational difference `|lhs(v) - rhs(v)|`
    // (NOT the cleared polynomial, which may have spurious zeros at the boundary `v_i -> 0`!).
    let raw_diff_expr = Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone());
    let eval_obj = |t: &[f64]| -> f64 {
        let mut env = BTreeMap::new();
        for (v, &ti) in problem.variables.iter().zip(t.iter()) {
            env.insert(v.clone(), ti.exp());
        }
        let Some(fv) = raw_diff_expr.eval_f64(&env) else {
            return 1e30;
        };
        if !fv.is_finite() {
            return 1e30;
        }
        let mut pen = 0.0;
        for ie in &ineq_exprs {
            let Some(iv) = ie.eval_f64(&env) else {
                return 1e30;
            };
            if !iv.is_finite() {
                return 1e30;
            }
            if iv < 0.0 {
                pen += 1e6 * iv * iv + 1e3 * (-iv);
            }
        }
        fv.abs() + pen
    };

    let seeds: Vec<Vec<f64>> = vec![
        vec![0.0; n],
        (0..n).map(|i| 0.5 * (i as f64 + 1.0)).collect(),
        (0..n).map(|i| -0.5 * (i as f64 + 1.0)).collect(),
        vec![1.0; n],
    ];
    let mut best_t = vec![0.0; n];
    let mut best_val = f64::INFINITY;
    for mut t in seeds {
        let mut cur = eval_obj(&t);
        let mut step = 1.0f64;
        for _ in 0..40 {
            let mut improved = false;
            for i in 0..n {
                for dir in [-1.0, 1.0] {
                    let old = t[i];
                    t[i] = (old + dir * step).clamp(-4.0, 4.0);
                    let v = eval_obj(&t);
                    if v < cur {
                        cur = v;
                        improved = true;
                    } else {
                        t[i] = old;
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-6 {
                    break;
                }
            }
        }
        if cur < best_val {
            best_val = cur;
            best_t = t;
        }
    }

    // Snap each `exp(best_t[i])` to a small positive rational `p / q` (`1 <= q <= 12, 1 <= p <= 32`).
    let mut scales: BTreeMap<String, BigRational> = BTreeMap::new();
    for (v, &ti) in problem.variables.iter().zip(best_t.iter()) {
        let xf = ti.exp();
        let mut best_r: Option<(f64, BigRational)> = None;
        for q in 1..=12i64 {
            let p = (xf * q as f64).round() as i64;
            if !(1..=32).contains(&p) {
                continue;
            }
            let err = (p as f64 / q as f64 - xf).abs() / (1.0 + xf);
            if err < 0.02 && best_r.as_ref().is_none_or(|(be, _)| err < *be) {
                best_r = Some((err, BigRational::new(BigInt::from(p), BigInt::from(q))));
            }
        }
        scales.insert(v.clone(), best_r?.1);
    }

    // Verify exact zero at `scales` and not all equal to `1`.
    if scales.values().all(One::is_one) {
        return None;
    }
    if !goal_expr
        .eval_rational(&scales)
        .is_ok_and(|val| val.is_zero())
    {
        return None;
    }
    for ie in &ineq_exprs {
        if !ie
            .eval_rational(&scales)
            .is_ok_and(|val| !val.is_negative())
        {
            return None;
        }
    }

    // Build `rescaled_prob`: substitute `v_i -> r_i * v_i` in goal and non-sign assumptions.
    let fwd_map: BTreeMap<String, Expr> = scales
        .iter()
        .map(|(v, r)| {
            (
                v.clone(),
                Expr::mk_mul(Expr::Num(r.clone()), Expr::Var(v.clone())),
            )
        })
        .collect();
    let inv_map: BTreeMap<String, Expr> = scales
        .iter()
        .map(|(v, r)| {
            (
                v.clone(),
                Expr::mk_mul(Expr::Num(r.recip()), Expr::Var(v.clone())),
            )
        })
        .collect();

    let mut rescaled_assumps = Vec::with_capacity(problem.assumptions.len());
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if simple_sign_idx.contains_key(&idx) {
            rescaled_assumps.push(a.clone());
        } else {
            rescaled_assumps.push(Relation {
                lhs: a.lhs.substitute(&fwd_map),
                op: a.op,
                rhs: a.rhs.substitute(&fwd_map),
            });
        }
    }
    let rescaled_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: rescaled_assumps,
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_map),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_map),
        },
    };

    let SolveOutcome::Proved(rescaled_cert) = strategy.solve(&rescaled_prob, sub_config) else {
        return None;
    };
    if rescaled_cert.homogenization.is_some() || !rescaled_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_pos_rescale_cert(
        problem,
        &rescaled_cert,
        &simple_sign_idx,
        &scales,
        &inv_map,
        limits,
    )
}

fn replay_pos_rescale_cert(
    problem: &Problem,
    rescaled_cert: &ProofCert,
    simple_sign_idx: &BTreeMap<usize, (String, bool)>,
    scales: &BTreeMap<String, BigRational>,
    inv_map: &BTreeMap<String, Expr>,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &rescaled_cert.case_split {
        let mapped_split = cs.split_expr.substitute(inv_map);
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = replay_pos_rescale_cert(
            &nn_prob,
            &cs.nonneg_branch,
            simple_sign_idx,
            scales,
            inv_map,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = replay_pos_rescale_cert(
            &np_prob,
            &cs.nonpos_branch,
            simple_sign_idx,
            scales,
            inv_map,
            limits,
        )?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: mapped_split,
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut remap: Vec<usize> = Vec::with_capacity(rescaled_cert.steps.len());
    for rule in &rescaled_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => {
                let raw = builder.push_step(L0Rule::Assume(*idx));
                if let Some((v, is_strict)) = simple_sign_idx.get(idx) {
                    let inv_r = scales[v].recip();
                    let c_step = builder.push_step(L0Rule::ConstPos(inv_r));
                    if *is_strict {
                        builder.push_step(L0Rule::MulPos(c_step, raw))
                    } else {
                        builder.push_step(L0Rule::MulNonNeg(c_step, raw))
                    }
                } else {
                    raw
                }
            }
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => {
                builder.push_step(L0Rule::SquareNonNeg(e.substitute(inv_map)))
            }
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.substitute(inv_map),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.substitute(inv_map), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.substitute(inv_map),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let concl = remap[rescaled_cert.conclusion];
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}
