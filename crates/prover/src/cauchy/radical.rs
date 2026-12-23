use super::*;

/// Pure-L0 Cauchy-Schwarz for square-root sums:
/// Proves `sum_i (c_i * sqrt(A_i)) <= R` (or `< R`, or `R >= sum_i ...`) where `c_i > 0` are
/// rationals and `R` is either radical-free OR `c_R * sqrt(B)` (e.g., `sqrt(3)`, `sqrt(2*(a+b))`).
/// Reduces to the radical-free inequality `R^2 >= (sum c_i^2) * (sum A_i)`, then inline-expands
/// `(sum c_i^2)*(sum A_i) - (sum c_i r_i)^2 = sum_{i<j} (c_i r_j - c_j r_i)^2 - (sum c_i^2)*sum(r_i^2 - A_i) >= 0`
/// and divides out `R + sum c_i r_i > 0` via `DivPosFactor`.
/// Pure-L0 Generalized Weighted Cauchy-Schwarz for radical-sum upper bounds:
/// `sum_{i=1}^k P_i * sqrt(A_i / B_i) <= R` (or `< R`, with `R` radical-free or `P_R * sqrt(N_R / D_R)`).
///
/// For any positive polynomial weights `w_1, ..., w_k`:
///   `(sum_i P_i * sqrt(A_i / B_i))^2 <= (sum_i w_i) * (sum_i P_i^2 * A_i / (w_i * B_i))`
/// reducing to the radical-free inequality `(sum w_i) * (sum P_i^2 * A_i / (w_i * B_i)) <= R^2`,
/// and inline-expanding the exact weighted Lagrange identity into a 100% pure-L0 `ProofCert`
/// (closing with `DivPosFactor` or `NonNegSquareDiff`).
pub fn prove_radical_sum_via_cauchy(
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
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le | RelOp::Lt if problem.goal.lhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge | RelOp::Gt if problem.goal.rhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    // Parse each term as `P_i * sqrt(rad_i)` where `rad_i = A_i / B_i` (`P_i, A_i, B_i` polynomials).
    type RadTerm = (Poly, Expr, Poly, Poly); // (P_i, raw_rad_expr, A_i, B_i)
    let mut rad_terms: Vec<RadTerm> = Vec::with_capacity(k);
    for t in &raw_terms {
        rad_terms.push(extract_poly_sqrt_term(t, limits)?);
    }

    // Parse `other_side` (`R`): radical-free, `P_R * sqrt(rad_R)`, or `c / sqrt(d)`.
    let (r_sq_expr, rhs_rad): (Expr, Option<(Poly, Expr, Poly, Poly)>) =
        if !other_side.has_radicals() {
            (Expr::mk_pow(other_side.clone(), Expr::int(2)), None)
        } else if let Some((pr, rad_r, nr, dr)) = extract_poly_sqrt_term(other_side, limits) {
            let pr2 = pr.pow(2, limits).ok()?;
            let sq_e = if dr == Poly::one() {
                Expr::mk_mul(pr2.to_expr(), nr.to_expr())
            } else {
                Expr::mk_div(Expr::mk_mul(pr2.to_expr(), nr.to_expr()), dr.to_expr())
            };
            (sq_e, Some((pr, rad_r, nr, dr)))
        } else if let Expr::Div(num, den) = other_side
            && !num.has_radicals()
            && let Expr::Call(fn_name, args) = den.as_ref()
            && fn_name == "sqrt"
            && args.len() == 1
            && !args[0].has_radicals()
            && let (Ok(np), Ok(dp)) = (
                Poly::from_expr(num, limits),
                Poly::from_expr(&args[0], limits),
            )
            && let Some(dc) = dp.as_constant()
            && dc.is_positive()
        {
            // `num / sqrt(d) == (num / d) * sqrt(d)`!
            let pr = np.scale(&dc.recip());
            let sq_e = Expr::mk_div(
                Expr::mk_pow(num.as_ref().clone(), Expr::int(2)),
                args[0].clone(),
            );
            (sq_e, Some((pr, args[0].clone(), dp, Poly::one())))
        } else {
            return None;
        };

    // Build candidate weight tuples `w = [w_1, ..., w_k]`:
    let mut weight_cands: Vec<Vec<Poly>> = Vec::new();
    let all_const_p = rad_terms.iter().all(|(p, _, _, _)| p.degree() == 0);
    if all_const_p {
        // Classic Cauchy-Schwarz: `w_i = c_i^2` (matches `(sum c_i^2) * (sum A_i/B_i)`).
        if let Some(ws) = rad_terms
            .iter()
            .map(|(p, _, _, _)| p.pow(2, limits).ok())
            .collect::<Option<Vec<_>>>()
        {
            weight_cands.push(ws);
        }
    } else {
        // 1. `w_i = P_i` (e.g., `a*sqrt(b+c)` -> `(a+b+c) * sum a*(b+c)`).
        weight_cands.push(rad_terms.iter().map(|(p, _, _, _)| p.clone()).collect());
        // 2. `w_i = P_i^2` (gives `(sum P_i^2) * (sum A_i/B_i)`).
        if let Some(ws) = rad_terms
            .iter()
            .map(|(p, _, _, _)| p.pow(2, limits).ok())
            .collect::<Option<Vec<_>>>()
        {
            weight_cands.push(ws);
        }
        // 3. `w_i = 1`.
        weight_cands.push(vec![Poly::one(); k]);
    }

    // 4. For 3-variable 3-term cyclic sums, try variable & cyclic pair-sum weights
    //    (e.g., `w = (a+c, b+a, c+b)` unlocks `sum sqrt(2a/(a+b)) <= 3`!).
    if k == 3 && problem.variables.len() == 3 {
        let v0 = Poly::var(&problem.variables[0]);
        let v1 = Poly::var(&problem.variables[1]);
        let v2 = Poly::var(&problem.variables[2]);
        weight_cands.push(vec![v0.clone(), v1.clone(), v2.clone()]);
        if let (Ok(s01), Ok(s12), Ok(s20)) = (
            v0.add(&v1, limits),
            v1.add(&v2, limits),
            v2.add(&v0, limits),
        ) {
            weight_cands.push(vec![s20.clone(), s01.clone(), s12.clone()]);
            weight_cands.push(vec![s12.clone(), s20.clone(), s01.clone()]);
            weight_cands.push(vec![s01, s12, s20]);
        }
    }

    // 5. For `k == 2` with multiplicative radicands (e.g., `sqrt(a*b*c) + sqrt((1-a)*(1-b)*(1-c))`),
    //    try complementary factor pairs `w_1 = f_1, w_2 = f_2` where `f_1 + f_2` is a positive constant!
    if k == 2 {
        let mut f1s = Vec::new();
        let mut f2s = Vec::new();
        flatten_mul(&rad_terms[0].1, &mut f1s);
        flatten_mul(&rad_terms[1].1, &mut f2s);
        'pair_search: for e1 in &f1s {
            let Ok(p1) = Poly::from_expr(e1, limits) else {
                continue;
            };
            if p1.degree() == 0 {
                continue;
            }
            for e2 in &f2s {
                let Ok(p2) = Poly::from_expr(e2, limits) else {
                    continue;
                };
                if p2.degree() == 0 {
                    continue;
                }
                if let Ok(sum_p) = p1.add(&p2, limits)
                    && let Some(c) = sum_p.as_constant()
                    && c.is_positive()
                {
                    weight_cands.push(vec![p1, p2]);
                    break 'pair_search;
                }
            }
        }
    }

    for weights in weight_cands {
        if let Some(cert) = try_weighted_radical_cauchy(
            problem,
            &rad_terms,
            &weights,
            other_side,
            &r_sq_expr,
            rhs_rad.as_ref(),
            rad_on_lhs,
            is_strict,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        ) {
            return Some(cert);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_weighted_radical_cauchy(
    problem: &Problem,
    rad_terms: &[(Poly, Expr, Poly, Poly)],
    weights: &[Poly],
    other_side: &Expr,
    r_sq_expr: &Expr,
    rhs_rad: Option<&(Poly, Expr, Poly, Poly)>,
    rad_on_lhs: bool,
    is_strict: bool,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = rad_terms.len();
    let mut w_sum = Poly::zero();
    for w in weights {
        w_sum = w_sum.add(w, limits).ok()?;
    }
    if w_sum.is_zero() {
        return None;
    }

    // Build reduced radical-free inequality:
    // `(sum w_i) * sum_i (P_i^2 * A_i / (w_i * B_i)) <= R^2` (or `< R^2`),
    // cancelling exact common factors (`w_i == P_i`, `w_i == P_i^2`, `A_i == w_i * Q_i`,
    // or 3-term cyclic `w_i == B_{(i+2)%3}` sharing LCM `B_0 * B_1 * B_2`)
    // so `reduced_prob` stays minimal-degree without spurious denominators!
    let sum_terms_expr = if k == 3
        && weights[0] == rad_terms[2].3
        && weights[1] == rad_terms[0].3
        && weights[2] == rad_terms[1].3
        && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
    {
        // Common denominator is `B_0 * B_1 * B_2`: term `i` gets missing factor `B_{(i+1)%3}`!
        let mut combined_num = Poly::zero();
        for i in 0..3 {
            let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
            let term_num = p_i_sq
                .mul(&rad_terms[i].2, limits)
                .ok()?
                .mul(&rad_terms[(i + 1) % 3].3, limits)
                .ok()?;
            combined_num = combined_num.add(&term_num, limits).ok()?;
        }
        let b_all = rad_terms[0]
            .3
            .mul(&rad_terms[1].3, limits)
            .ok()?
            .mul(&rad_terms[2].3, limits)
            .ok()?;
        Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
    } else if k == 3
        && weights[0] == rad_terms[1].3
        && weights[1] == rad_terms[2].3
        && weights[2] == rad_terms[0].3
        && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
    {
        // Common denominator is `B_0 * B_1 * B_2`: term `i` gets missing factor `B_{(i+2)%3}`!
        let mut combined_num = Poly::zero();
        for i in 0..3 {
            let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
            let term_num = p_i_sq
                .mul(&rad_terms[i].2, limits)
                .ok()?
                .mul(&rad_terms[(i + 2) % 3].3, limits)
                .ok()?;
            combined_num = combined_num.add(&term_num, limits).ok()?;
        }
        let b_all = rad_terms[0]
            .3
            .mul(&rad_terms[1].3, limits)
            .ok()?
            .mul(&rad_terms[2].3, limits)
            .ok()?;
        Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
    } else {
        let mut term_exprs = Vec::with_capacity(k);
        for (i, (p_i, raw_rad, a_i, b_i)) in rad_terms.iter().enumerate() {
            let p_i_sq = p_i.pow(2, limits).ok()?;
            let (num_p, den_p) = if weights[i] == p_i_sq {
                (a_i.clone(), b_i.clone())
            } else if weights[i] == *p_i {
                (p_i.mul(a_i, limits).ok()?, b_i.clone())
            } else if let Some(a_quot) = exact_mul_quotient(raw_rad, &weights[i], limits)
                && b_i == &Poly::one()
            {
                (p_i_sq.mul(&a_quot, limits).ok()?, Poly::one())
            } else {
                (
                    p_i_sq.mul(a_i, limits).ok()?,
                    weights[i].mul(b_i, limits).ok()?,
                )
            };
            let term_e = if den_p == Poly::one() {
                num_p.to_expr()
            } else {
                Expr::mk_div(num_p.to_expr(), den_p.to_expr())
            };
            term_exprs.push(term_e);
        }
        term_exprs.into_iter().reduce(Expr::mk_add)?
    };
    let lhs_reduced = if w_sum == Poly::one() {
        sum_terms_expr
    } else {
        Expr::mk_mul(w_sum.to_expr(), sum_terms_expr)
    };

    let reduced_goal = if rad_on_lhs {
        Relation {
            lhs: lhs_reduced.clone(),
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: r_sq_expr.clone(),
        }
    } else {
        Relation {
            lhs: r_sq_expr.clone(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: lhs_reduced.clone(),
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

    let reduced_cert = prove_via_buffalo_way(&reduced_prob, false, limits)
        .or_else(|| {
            prove_inequality_sos(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })
        .or_else(|| prove_via_buffalo_way(&reduced_prob, true, limits))
        .or_else(|| {
            prove_via_prod_one_param(
                &reduced_prob,
                max_mult_deg,
                max_sos_deg,
                max_sos_vars,
                limits,
            )
        })?;
    if !reduced_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_weighted_radical_cauchy_leaf(
            leaf_prob,
            rad_terms,
            weights,
            &w_sum,
            &lhs_reduced,
            other_side,
            r_sq_expr,
            rhs_rad,
            rad_on_lhs,
            is_strict,
            &reduced_prob,
            leaf_cert,
            limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn assemble_weighted_radical_cauchy_leaf(
    problem: &Problem,
    rad_terms: &[(Poly, Expr, Poly, Poly)],
    weights: &[Poly],
    w_sum: &Poly,
    lhs_reduced: &Expr,
    other_side: &Expr,
    r_sq_expr: &Expr,
    rhs_rad: Option<&(Poly, Expr, Poly, Poly)>,
    _rad_on_lhs: bool,
    is_strict: bool,
    _reduced_prob: &Problem,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = rad_terms.len();
    let _ = r_sq_expr;
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut w_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut w_prod = Poly::one();
    let mut w_prod_pos: Option<usize> = None;
    for w in weights {
        let wp = builder.prove_pos(&w.to_expr())?;
        w_pos_steps.push(wp);
        w_prod = w_prod.mul(w, limits).ok()?;
        w_prod_pos = Some(match w_prod_pos {
            None => wp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, wp)),
        });
    }
    let w_prod_pos = w_prod_pos?;

    let mut b_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut b_prod = Poly::one();
    let mut b_prod_pos: Option<usize> = None;
    for (_, _, _, b_i) in rad_terms {
        let bp = builder.prove_pos(&b_i.to_expr())?;
        b_pos_steps.push(bp);
        b_prod = b_prod.mul(b_i, limits).ok()?;
        b_prod_pos = Some(match b_prod_pos {
            None => bp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, bp)),
        });
    }
    let b_prod_pos = b_prod_pos?;

    // Lift all LHS radicands `rad_i = A_i / B_i` -> `__cr{idx}`.
    let mut rad_lift_map: BTreeMap<Expr, (String, usize, usize)> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut l_cnt = 0usize;
    for (_, raw_rad, a_i, b_i) in rad_terms {
        if !seen.insert(raw_rad.clone()) {
            continue;
        }
        let (nn_step, is_pos) = if *b_i == Poly::one()
            && let Some(ps) = builder.prove_pos(raw_rad)
        {
            (ps, true)
        } else if let Some(ps) = builder.prove_pos(&a_i.to_expr()) {
            (ps, true)
        } else if *b_i == Poly::one()
            && let Some(ns) = builder.prove_nonneg(raw_rad)
        {
            (ns, false)
        } else {
            (builder.prove_nonneg(&a_i.to_expr())?, false)
        };
        let v = format!("__cr{l_cnt}");
        l_cnt += 1;
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: v.clone(),
            radicand: raw_rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&v), r_nn);
        if is_pos {
            builder.pos_steps.insert(Poly::var(&v), r_nn);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![raw_rad.clone()]), r_nn));
            builder.denom_guards.push((Expr::Var(v.clone()), r_nn));
        }
        rad_lift_map.insert(raw_rad.clone(), (v, r_nn, r_eq));
    }

    // Lift RHS radical `rad_R = N_R / D_R` if present.
    let rhs_is_div_sqrt = matches!(
        other_side,
        Expr::Div(_, den) if matches!(den.as_ref(), Expr::Call(fn_name, args) if fn_name == "sqrt" && args.len() == 1)
    );
    let rhs_lifted: (Expr, Option<(Poly, Poly, usize, bool)>) =
        if let Some((pr, raw_rad_r, nr, dr)) = rhs_rad {
            let (v, _, r_eq) = if let Some(existing) = rad_lift_map.get(raw_rad_r) {
                existing.clone()
            } else {
                let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(&nr.to_expr()) {
                    (ps, true)
                } else {
                    (builder.prove_nonneg(&nr.to_expr())?, false)
                };
                let v = format!("__cr{l_cnt}");
                let lidx = builder.radical_lifts.len();
                builder.radical_lifts.push(RadicalLift {
                    var: v.clone(),
                    radicand: raw_rad_r.clone(),
                    nonneg_step: nn_step,
                    degree: 2,
                });
                let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
                let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
                builder.nonneg_steps.insert(Poly::var(&v), r_nn);
                if is_pos {
                    builder.pos_steps.insert(Poly::var(&v), r_nn);
                    builder
                        .denom_guards
                        .push((Expr::Call("sqrt".into(), vec![raw_rad_r.clone()]), r_nn));
                    builder.denom_guards.push((Expr::Var(v.clone()), r_nn));
                }
                rad_lift_map.insert(raw_rad_r.clone(), (v.clone(), r_nn, r_eq));
                (v, r_nn, r_eq)
            };
            let rhs_e = other_side.replace_frac_power(raw_rad_r, 2, &v);
            (rhs_e, Some((pr.clone(), dr.clone(), r_eq, rhs_is_div_sqrt)))
        } else {
            (other_side.clone(), None)
        };

    // Guard all denominators inside radicands first (before `replace_frac_power` hides them!),
    // then guard remaining denominators in `lifted_rad_side` and `rhs_lifted.0` (so `1 / sqrt(d)` is guarded via `__cr > 0`).
    for (_, raw_rad, _, _) in rad_terms {
        if !builder.guard_all_denominators(raw_rad) {
            return None;
        }
    }
    if let Some((_, raw_rad_r, _, _)) = rhs_rad
        && !builder.guard_all_denominators(raw_rad_r)
    {
        return None;
    }
    let mut lifted_rad_side = if _rad_on_lhs {
        problem.goal.lhs.clone()
    } else {
        problem.goal.rhs.clone()
    };
    for (raw_rad, (v, _, _)) in &rad_lift_map {
        lifted_rad_side = lifted_rad_side.replace_frac_power(raw_rad, 2, v);
    }
    if !builder.guard_all_denominators(&lifted_rad_side)
        || !builder.guard_all_denominators(&rhs_lifted.0)
    {
        return None;
    }

    // Build `sum_pr_poly = sum_i P_i * r_i`.
    let mut sum_pr_poly = Poly::zero();
    for (p_i, raw_rad, _, _) in rad_terms {
        let (v, _, _) = &rad_lift_map[raw_rad];
        sum_pr_poly = sum_pr_poly
            .add(&p_i.mul(&Poly::var(v), limits).ok()?, limits)
            .ok()?;
    }

    // Inline-expand weighted Cauchy-Schwarz:
    // `sum_{i<j} (w_i * P_j * r_j - w_j * P_i * r_i)^2 * prod_{m!=i,j} w_m >= 0`.
    let mut cs_sq_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let (vi, _, _) = &rad_lift_map[&rad_terms[i].1];
            let (vj, _, _) = &rad_lift_map[&rad_terms[j].1];
            let term_a = weights[i]
                .mul(&rad_terms[j].0, limits)
                .ok()?
                .mul(&Poly::var(vj), limits)
                .ok()?;
            let term_b = weights[j]
                .mul(&rad_terms[i].0, limits)
                .ok()?
                .mul(&Poly::var(vi), limits)
                .ok()?;
            let diff_ij = term_a.sub(&term_b, limits).ok()?;
            let mut sq = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            for (m, &wm_pos) in w_pos_steps.iter().enumerate() {
                if m != i && m != j {
                    sq = builder.push_step(L0Rule::MulNonNeg(sq, wm_pos));
                }
            }
            cs_sq_sum = Some(match cs_sq_sum {
                None => sq,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, sq)),
            });
        }
    }
    let cs_sq_base = builder.push_step(L0Rule::MulNonNeg(cs_sq_sum?, b_prod_pos));

    // Substitute `B_i * r_i^2 - A_i = 0` to obtain:
    // `cs_target = W_sum * sum_i (P_i^2 * A_i * prod_{m!=i}(w_m * B_m)) - W_prod * B_prod * (sum P_i r_i)^2 >= 0`.
    let mut cs_ideal: Vec<(Expr, usize)> = Vec::with_capacity(k);
    let mut sum_num = Poly::zero();
    for i in 0..k {
        let mut prod_wb_except = Poly::one();
        for m in 0..k {
            if m != i {
                prod_wb_except = prod_wb_except
                    .mul(&weights[m], limits)
                    .ok()?
                    .mul(&rad_terms[m].3, limits)
                    .ok()?;
            }
        }
        let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
        let p2_prod = p_i_sq.mul(&prod_wb_except, limits).ok()?;
        let (_, _, r_eq) = rad_lift_map[&rad_terms[i].1];
        let coeff = w_sum.mul(&p2_prod, limits).ok()?.neg();
        cs_ideal.push((coeff.to_expr(), r_eq));
        sum_num = sum_num
            .add(&p2_prod.mul(&rad_terms[i].2, limits).ok()?, limits)
            .ok()?;
    }
    let wb_prod = w_prod.mul(&b_prod, limits).ok()?;
    let cs_target_poly = w_sum
        .mul(&sum_num, limits)
        .ok()?
        .sub(
            &wb_prod
                .mul(&sum_pr_poly.pow(2, limits).ok()?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let cs_ge = builder.push_step(L0Rule::PolyIdentity {
        target: cs_target_poly.to_expr(),
        base: Some(cs_sq_base),
        ideal_terms: cs_ideal,
    });

    // Compute exact denominators `(dl_r, dr_r)` of `reduced_prob` so we cancel the middle term cleanly!
    let (_, dl_r) = Poly::rational_from_expr(lhs_reduced, limits).ok()?;
    let (nr_r, dr_r) = Poly::rational_from_expr(r_sq_expr, limits).ok()?;
    let dl_r_pos = builder.prove_pos(&dl_r.to_expr())?;
    let dr_r_pos = builder.prove_pos(&dr_r.to_expr())?;
    let wb_prod_pos = builder.push_step(L0Rule::MulPos(w_prod_pos, b_prod_pos));

    // Splice `reduced_cert.steps` (`dl_r * nr_r - dr_r * nl_r >= 0` or `> 0`) and its homogenization!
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
    let reduced_concl = reduced_cert.conclusion + offset;

    // Combine `reduced_concl` and `cs_ge` with minimal denominator degree (avoiding `dl_r * wb_prod` blowup
    // whenever `dl_r` already equals `wb_prod`, `w_prod`, or `b_prod`!).
    let (scaled_red, scaled_cs, cancel_poly, cancel_pos) = if dl_r == wb_prod {
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (reduced_concl, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else if dl_r == w_prod {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, b_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, b_prod_pos))
        };
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (sc_red, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else if dl_r == b_prod {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, w_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, w_prod_pos))
        };
        let sc_cs = if dr_r == Poly::one() {
            cs_ge
        } else {
            builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_r_pos))
        };
        (sc_red, sc_cs, wb_prod.clone(), wb_prod_pos)
    } else {
        let sc_red = if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, wb_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, wb_prod_pos))
        };
        let dr_dl_pos = builder.push_step(L0Rule::MulPos(dr_r_pos, dl_r_pos));
        let sc_cs = builder.push_step(L0Rule::MulNonNeg(cs_ge, dr_dl_pos));
        let cp = dl_r.mul(&wb_prod, limits).ok()?;
        let cp_pos = builder.push_step(L0Rule::MulPos(dl_r_pos, wb_prod_pos));
        (sc_red, sc_cs, cp, cp_pos)
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_red, scaled_cs));

    // Divide out `cancel_poly > 0` to get `nr_r - dr_r * (sum P_i r_i)^2 >= 0` (or `> 0`)!
    let sq_diff_r = nr_r
        .sub(
            &dr_r.mul(&sum_pr_poly.pow(2, limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?;
    let combined_id = builder.push_step(L0Rule::PolyIdentity {
        target: cancel_poly.mul(&sq_diff_r, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let sq_diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: combined_id,
        pos_factor_step: cancel_pos,
        quotient: sq_diff_r.to_expr(),
    });

    // Now convert `nr_r - dr_r * (sum P_i r_i)^2` into `(r_num)^2 - (d_other * sum P_i r_i)^2`!
    let (r_num, d_other) = Poly::rational_from_expr(&rhs_lifted.0, limits).ok()?;
    let rhs_side_poly = d_other.mul(&sum_pr_poly, limits).ok()?;
    let target_poly = r_num.sub(&rhs_side_poly, limits).ok()?;
    let conj_poly = r_num.add(&rhs_side_poly, limits).ok()?;
    let expected_prod = conj_poly.mul(&target_poly, limits).ok()?;

    // Handle RHS radical substitution (`dr * r_rhs^2 - nr = 0`) if `R` had a `sqrt`.
    let (final_sq_step, rhs_ideal, extra_dr_pos) =
        if let Some((pr, dr_rad, r_eq, is_div_sqrt)) = rhs_lifted.1 {
            if is_div_sqrt {
                // `other_side = num / sqrt(d)`, so `r_num = num`, `d_other = r_rhs`,
                // `expected_prod = num^2 - r_rhs^2 * (sum P_i r_i)^2`,
                // `sq_diff_r = num^2 - d * (sum P_i r_i)^2`,
                // `expected_prod = sq_diff_r + (-(sum P_i r_i)^2) * (r_rhs^2 - d)`!
                let neg_sum_sq = sum_pr_poly.pow(2, limits).ok()?.neg();
                (sq_diff_step, vec![(neg_sum_sq.to_expr(), r_eq)], None)
            } else {
                // `r_sq_expr = pr^2 * nr / dr_rad`, and `rhs_lifted.0 = pr * r_rhs` has rational form
                // `r_num / d_other` (where `d_other` may be a positive rational constant, e.g. `3` for `(1/3)*sqrt(3)`!).
                // `expected_prod = r_num^2 - d_other^2 * (sum P_i r_i)^2`
                // `= d_other^2 * (pr^2 * r_rhs^2 - (sum P_i r_i)^2)`.
                if dr_r != dr_rad {
                    return None;
                }
                let d_other_c = d_other.as_constant()?;
                if !d_other_c.is_positive() {
                    return None;
                }
                let d2 = &d_other_c * &d_other_c;
                let scaled_sq_step = if d2.is_one() {
                    sq_diff_step
                } else {
                    let d2_pos = builder.push_step(L0Rule::ConstPos(d2.clone()));
                    builder.push_step(L0Rule::MulNonNeg(d2_pos, sq_diff_step))
                };
                let pr2 = pr.pow(2, limits).ok()?.scale(&d2);
                let dr_pos = if dr_rad == Poly::one() {
                    None
                } else {
                    Some(builder.prove_pos(&dr_rad.to_expr())?)
                };
                (scaled_sq_step, vec![(pr2.to_expr(), r_eq)], dr_pos)
            }
        } else {
            (sq_diff_step, vec![], None)
        };

    let prod_target = if let Some((_, dr_rad, _)) = &rhs_rad.as_ref().map(|(p, _, _, d)| (p, d, 0))
        && extra_dr_pos.is_some()
    {
        dr_rad.mul(&expected_prod, limits).ok()?
    } else {
        expected_prod.clone()
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: prod_target.to_expr(),
        base: Some(final_sq_step),
        ideal_terms: rhs_ideal,
    });
    let unscaled_prod_step = if let Some(dp) = extra_dr_pos {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: dp,
            quotient: expected_prod.to_expr(),
        })
    } else {
        prod_step
    };

    // Close with `DivPosFactor` if `conj_poly > 0`, otherwise `NonNegSquareDiff`!
    let concl = if let Some(conj_pos) = builder.prove_pos(&conj_poly.to_expr()) {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: unscaled_prod_step,
            pos_factor_step: conj_pos,
            quotient: target_poly.to_expr(),
        })
    } else {
        let lhs_nn = builder.prove_nonneg(&r_num.to_expr())?;
        let rhs_nn = builder.prove_nonneg(&rhs_side_poly.to_expr())?;
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff: unscaled_prod_step,
        })
    };

    let cert = ProofCert {
        radical_lifts: builder.radical_lifts,
        homogenization,
        case_split: None,
        steps: builder.steps,
        denom_guards: builder.denom_guards,
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

type RadCauchyStepPlan = (
    Problem,
    Vec<(Poly, Expr, Poly, Poly)>,
    Vec<Poly>,
    Poly,
    Expr,
    Expr,
    Expr,
    Option<(Poly, Expr, Poly, Poly)>,
    bool,
    bool,
);

pub(crate) fn step_build_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RadCauchyStepPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (rad_side, other_side, rad_on_lhs) = match problem.goal.op {
        RelOp::Le | RelOp::Lt if problem.goal.lhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge | RelOp::Gt if problem.goal.rhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(rad_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }
    let mut rad_terms = Vec::with_capacity(k);
    for t in &raw_terms {
        rad_terms.push(extract_poly_sqrt_term(t, limits)?);
    }

    let (r_sq_expr, rhs_rad): (Expr, Option<(Poly, Expr, Poly, Poly)>) =
        if !other_side.has_radicals() {
            (Expr::mk_pow(other_side.clone(), Expr::int(2)), None)
        } else if let Some((pr, rad_r, nr, dr)) = extract_poly_sqrt_term(other_side, limits) {
            let pr2 = pr.pow(2, limits).ok()?;
            let sq_e = if dr == Poly::one() {
                Expr::mk_mul(pr2.to_expr(), nr.to_expr())
            } else {
                Expr::mk_div(Expr::mk_mul(pr2.to_expr(), nr.to_expr()), dr.to_expr())
            };
            (sq_e, Some((pr, rad_r, nr, dr)))
        } else if let Expr::Div(num, den) = other_side
            && !num.has_radicals()
            && let Expr::Call(fn_name, args) = den.as_ref()
            && fn_name == "sqrt"
            && args.len() == 1
            && !args[0].has_radicals()
            && let (Ok(np), Ok(dp)) = (
                Poly::from_expr(num, limits),
                Poly::from_expr(&args[0], limits),
            )
            && let Some(dc) = dp.as_constant()
            && dc.is_positive()
        {
            let pr = np.scale(&dc.recip());
            let sq_e = Expr::mk_div(
                Expr::mk_pow(num.as_ref().clone(), Expr::int(2)),
                args[0].clone(),
            );
            (sq_e, Some((pr, args[0].clone(), dp, Poly::one())))
        } else {
            return None;
        };

    let weight_cands: Vec<Vec<Poly>> = if let Some(ws) = weights {
        if ws.len() != k {
            return None;
        }
        let mut custom = Vec::with_capacity(k);
        for w_str in ws {
            let e = expr::parse(w_str).ok()?;
            let p = Poly::from_expr(&e, limits).ok()?;
            if p.is_zero() {
                return None;
            }
            custom.push(p);
        }
        vec![custom]
    } else {
        let mut cands: Vec<Vec<Poly>> = Vec::new();
        let all_const_p = rad_terms.iter().all(|(p, _, _, _)| p.degree() == 0);
        if all_const_p {
            if let Some(ws) = rad_terms
                .iter()
                .map(|(p, _, _, _)| p.pow(2, limits).ok())
                .collect::<Option<Vec<_>>>()
            {
                cands.push(ws);
            }
        } else {
            cands.push(rad_terms.iter().map(|(p, _, _, _)| p.clone()).collect());
            if let Some(ws) = rad_terms
                .iter()
                .map(|(p, _, _, _)| p.pow(2, limits).ok())
                .collect::<Option<Vec<_>>>()
            {
                cands.push(ws);
            }
            cands.push(vec![Poly::one(); k]);
        }
        if k == 3 && problem.variables.len() == 3 {
            let v0 = Poly::var(&problem.variables[0]);
            let v1 = Poly::var(&problem.variables[1]);
            let v2 = Poly::var(&problem.variables[2]);
            cands.push(vec![v0.clone(), v1.clone(), v2.clone()]);
            if let (Ok(s01), Ok(s12), Ok(s20)) = (
                v0.add(&v1, limits),
                v1.add(&v2, limits),
                v2.add(&v0, limits),
            ) {
                cands.push(vec![s20.clone(), s01.clone(), s12.clone()]);
                cands.push(vec![s12.clone(), s20.clone(), s01.clone()]);
                cands.push(vec![s01, s12, s20]);
            }
        }
        cands
    };

    if weight_cands.is_empty() {
        return None;
    }

    let build_one = |ws: &[Poly]| -> Option<(Problem, Poly, Expr)> {
        let mut w_sum = Poly::zero();
        for w in ws {
            w_sum = w_sum.add(w, limits).ok()?;
        }
        if w_sum.is_zero() {
            return None;
        }
        let sum_terms_expr = if k == 3
            && ws[0] == rad_terms[2].3
            && ws[1] == rad_terms[0].3
            && ws[2] == rad_terms[1].3
            && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
        {
            let mut combined_num = Poly::zero();
            for i in 0..3 {
                let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
                let term_num = p_i_sq
                    .mul(&rad_terms[i].2, limits)
                    .ok()?
                    .mul(&rad_terms[(i + 1) % 3].3, limits)
                    .ok()?;
                combined_num = combined_num.add(&term_num, limits).ok()?;
            }
            let b_all = rad_terms[0]
                .3
                .mul(&rad_terms[1].3, limits)
                .ok()?
                .mul(&rad_terms[2].3, limits)
                .ok()?;
            Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
        } else if k == 3
            && ws[0] == rad_terms[1].3
            && ws[1] == rad_terms[2].3
            && ws[2] == rad_terms[0].3
            && rad_terms.iter().all(|(_, _, _, b)| *b != Poly::one())
        {
            let mut combined_num = Poly::zero();
            for i in 0..3 {
                let p_i_sq = rad_terms[i].0.pow(2, limits).ok()?;
                let term_num = p_i_sq
                    .mul(&rad_terms[i].2, limits)
                    .ok()?
                    .mul(&rad_terms[(i + 2) % 3].3, limits)
                    .ok()?;
                combined_num = combined_num.add(&term_num, limits).ok()?;
            }
            let b_all = rad_terms[0]
                .3
                .mul(&rad_terms[1].3, limits)
                .ok()?
                .mul(&rad_terms[2].3, limits)
                .ok()?;
            Expr::mk_div(combined_num.to_expr(), b_all.to_expr())
        } else {
            let mut term_exprs = Vec::with_capacity(k);
            for (i, (p_i, raw_rad, a_i, b_i)) in rad_terms.iter().enumerate() {
                let p_i_sq = p_i.pow(2, limits).ok()?;
                let (num_p, den_p) = if ws[i] == p_i_sq {
                    (a_i.clone(), b_i.clone())
                } else if ws[i] == *p_i {
                    (p_i.mul(a_i, limits).ok()?, b_i.clone())
                } else if let Some(a_quot) = exact_mul_quotient(raw_rad, &ws[i], limits)
                    && b_i == &Poly::one()
                {
                    (p_i_sq.mul(&a_quot, limits).ok()?, Poly::one())
                } else {
                    (p_i_sq.mul(a_i, limits).ok()?, ws[i].mul(b_i, limits).ok()?)
                };
                let term_e = if den_p == Poly::one() {
                    num_p.to_expr()
                } else {
                    Expr::mk_div(num_p.to_expr(), den_p.to_expr())
                };
                term_exprs.push(term_e);
            }
            term_exprs.into_iter().reduce(Expr::mk_add)?
        };
        let lhs_reduced = if w_sum == Poly::one() {
            sum_terms_expr
        } else {
            Expr::mk_mul(w_sum.to_expr(), sum_terms_expr)
        };
        let reduced_goal = if rad_on_lhs {
            Relation {
                lhs: lhs_reduced.clone(),
                op: if is_strict { RelOp::Lt } else { RelOp::Le },
                rhs: r_sq_expr.clone(),
            }
        } else {
            Relation {
                lhs: r_sq_expr.clone(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: lhs_reduced.clone(),
            }
        };
        Some((
            Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: reduced_goal,
            },
            w_sum,
            lhs_reduced,
        ))
    };

    let mut chosen = None;
    for ws in &weight_cands {
        if let Some((rp, w_sum, lhs_red)) = build_one(ws)
            && (weights.is_some() || quick_numeric_check(&rp))
        {
            chosen = Some((ws.clone(), rp, w_sum, lhs_red));
            break;
        }
    }
    let (chosen_ws, reduced_prob, w_sum, lhs_reduced) = match chosen {
        Some(t) => t,
        None => {
            let ws = weight_cands.into_iter().next()?;
            let (rp, w_sum, lhs_red) = build_one(&ws)?;
            (ws, rp, w_sum, lhs_red)
        }
    };

    Some((
        reduced_prob,
        rad_terms,
        chosen_ws,
        w_sum,
        lhs_reduced,
        other_side.clone(),
        r_sq_expr,
        rhs_rad,
        rad_on_lhs,
        is_strict,
    ))
}

pub(crate) fn step_compose_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (
        reduced_prob,
        rad_terms,
        chosen_ws,
        w_sum,
        lhs_reduced,
        other_side,
        r_sq_expr,
        rhs_rad,
        rad_on_lhs,
        is_strict,
    ) = step_build_radical_cauchy(problem, weights, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_weighted_radical_cauchy_leaf(
            leaf_prob,
            &rad_terms,
            &chosen_ws,
            &w_sum,
            &lhs_reduced,
            &other_side,
            &r_sq_expr,
            rhs_rad.as_ref(),
            rad_on_lhs,
            is_strict,
            &reduced_prob,
            leaf_cert,
            limits,
        )
    })
}
