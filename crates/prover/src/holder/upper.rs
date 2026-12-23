use super::*;

/// Pure-L0 Cauchy-Schwarz upper-bound prover for `sum_i (P_i / sqrt(D_i)) <= R` (or `< R`).
/// Reduces to the radical-free rational inequality `(sum w_i) * (sum P_i^2 / (w_i * D_i)) <= R^2`
/// for weights `w_i = 1` or `w_i = P_i`.
pub fn prove_recip_radical_upper_via_cauchy(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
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
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() || Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;

    // Try weights: (1) `w_i = P_i` (when non-constant — solves `a/sqrt(3a+2b+c) + ... <= sqrt((a+b+c)/2)`!),
    // (2) `w_i = 1`.
    let mut weight_sets: Vec<Vec<Poly>> = Vec::new();
    if terms.iter().any(|(p, _)| p.degree() >= 1) {
        weight_sets.push(terms.iter().map(|(p, _)| p.clone()).collect());
    }
    weight_sets.push(vec![Poly::one(); k]);

    for weights in weight_sets {
        let mut w_sum_poly = Poly::zero();
        for w in &weights {
            w_sum_poly = w_sum_poly.add(w, limits).ok()?;
        }
        // Build `sum_i P_i^2 / (w_i * D_i)` (simplify `P_i^2 / P_i = P_i` when `w_i == P_i`!).
        let mut frac_terms: Vec<Expr> = Vec::with_capacity(k);
        for i in 0..k {
            let (p_i, d_expr) = &terms[i];
            let w_i = &weights[i];
            let term_expr = if w_i == p_i {
                Expr::mk_div(p_i.to_expr(), d_expr.clone())
            } else if *w_i == Poly::one() {
                Expr::mk_div(Expr::mk_pow(p_i.to_expr(), Expr::int(2)), d_expr.clone())
            } else {
                Expr::mk_div(
                    Expr::mk_pow(p_i.to_expr(), Expr::int(2)),
                    Expr::mk_mul(w_i.to_expr(), d_expr.clone()),
                )
            };
            frac_terms.push(term_expr);
        }
        let mut rat_sum = frac_terms[0].clone();
        for ft in &frac_terms[1..] {
            rat_sum = Expr::mk_add(rat_sum, ft.clone());
        }
        let reduced_lhs = Expr::mk_mul(w_sum_poly.to_expr(), rat_sum);
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: reduced_lhs,
                op: if is_strict { RelOp::Lt } else { RelOp::Le },
                rhs: r_sq_expr.clone(),
            },
        };
        let SolveOutcome::Proved(reduced_cert) = strategy.solve(&reduced_prob, config) else {
            continue;
        };
        if !reduced_cert.radical_lifts.is_empty() {
            continue;
        }

        if let Some(cert) =
            lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
                assemble_cauchy_upper_cert(
                    leaf_prob,
                    &terms,
                    &weights,
                    other_side,
                    &r_sq_expr,
                    &w_sum_poly,
                    is_strict,
                    leaf_cert,
                    limits,
                )
            })
        {
            return Some(cert);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_cauchy_upper_cert(
    problem: &Problem,
    terms: &[(Poly, Expr)],
    weights: &[Poly],
    other_side: &Expr,
    r_sq_expr: &Expr,
    w_sum_poly: &Poly,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);
    let mut d_polys: Vec<Poly> = Vec::with_capacity(k);

    for (i, (_, d_expr)) in terms.iter().enumerate() {
        let d_pos = builder.prove_pos(d_expr)?;
        let d_poly = Poly::from_expr(d_expr, limits).ok()?;
        let rv = format!("__cr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: d_expr.clone(),
            nonneg_step: d_pos,
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&rv), r_pos);
        builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![d_expr.clone()]), r_pos));
        builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
        r_vars.push(rv);
        r_pos_steps.push(r_pos);
        r_eq_steps.push(r_eq);
        d_polys.push(d_poly);
    }

    // Lift any radicals on `other_side` (handles `sqrt(B)`, `(1/sqrt(2))*sqrt(a+b+c)`, etc.).
    let mut lifted_other = other_side.clone();
    let mut other_r_eqs: Vec<(Poly, usize)> = Vec::new();
    for (ri, rad) in other_side.sqrt_radicands().into_iter().enumerate() {
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) = builder.prove_pos(&rn_expr) {
            (ps, true)
        } else if let Some(ns) = builder.prove_nonneg(&rn_expr) {
            (ns, false)
        } else if let Expr::Pow(base, exp) = &rad
            && exp
                .eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c == BigRational::from_integer(BigInt::from(2)))
            && rd == Poly::one()
            && !base.has_radicals()
            && base.denominators().is_empty()
        {
            let sq_s = builder.push_step(L0Rule::SquareNonNeg(base.as_ref().clone()));
            let id_s = builder.push_step(L0Rule::PolyIdentity {
                target: rn_expr.clone(),
                base: Some(sq_s),
                ideal_terms: vec![],
            });
            (id_s, false)
        } else {
            return None;
        };
        let rv = format!("__cro{ri}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        other_r_eqs.push((eq_p, r_eq));
        lifted_other = lifted_other.replace_frac_power(&rad, 2, &rv);
    }
    if !builder.guard_all_denominators(&lifted_other) {
        return None;
    }

    // Prove `w_i > 0` and build `W_prod`, `P = prod r_j`, `N_L = sum P_i * prod_{j!=i} r_j`.
    let mut w_pos_steps: Vec<usize> = Vec::with_capacity(k);
    for w in weights {
        w_pos_steps.push(builder.prove_pos(&w.to_expr())?);
    }
    let mut prod_r = Poly::var(&r_vars[0]);
    let mut prod_r_pos = r_pos_steps[0];
    let mut w_prod = weights[0].clone();
    let mut w_prod_pos = w_pos_steps[0];
    for i in 1..k {
        prod_r = prod_r.mul(&Poly::var(&r_vars[i]), limits).ok()?;
        prod_r_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, r_pos_steps[i]));
        w_prod = w_prod.mul(&weights[i], limits).ok()?;
        w_prod_pos = builder.push_step(L0Rule::MulPos(w_prod_pos, w_pos_steps[i]));
    }

    // Inline-expand Cauchy-Schwarz:
    // `sum_{i<j} (w_i * P_j * r_i - w_j * P_i * r_j)^2 * prod_{m!=i,j} (w_m * r_m^2) >= 0`
    // which equals `W * sum_j (P_j^2 * prod_{m!=j} (w_m * r_m^2)) - W_prod * N_L^2`.
    let mut cs_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let ri = Poly::var(&r_vars[i]);
            let rj = Poly::var(&r_vars[j]);
            let diff = weights[i]
                .mul(&terms[j].0, limits)
                .ok()?
                .mul(&ri, limits)
                .ok()?
                .sub(
                    &weights[j]
                        .mul(&terms[i].0, limits)
                        .ok()?
                        .mul(&rj, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let mut t = builder.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
            for m in 0..k {
                if m == i || m == j {
                    continue;
                }
                t = builder.push_step(L0Rule::MulNonNeg(t, w_pos_steps[m]));
                let rm2 = builder.push_step(L0Rule::MulPos(r_pos_steps[m], r_pos_steps[m]));
                t = builder.push_step(L0Rule::MulNonNeg(t, rm2));
            }
            cs_sum = Some(match cs_sum {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_sum = cs_sum?;

    // Splice `reduced_cert` (`n_rsq * prod_D_red - d_rsq * W * num_rat_sum >= 0`)!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| Homogenization {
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

    // Check `reduced_concl` polynomial matches `n_rsq * D_red - d_rsq * W * N_red`.
    // Note: if `w_i == P_i`, `D_red = prod D_j`, whereas `cs_sum` has `W_prod = prod P_j`!
    // Multiply `reduced_concl` by `W_prod` (when `w_i == P_i`, `W_prod` cancels `P_i` in numerator!) or `1`!
    let (n_rsq, d_rsq) = Poly::rational_from_expr(r_sq_expr, limits).ok()?;
    let d_rsq_pos = if d_rsq == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_rsq.to_expr())?)
    };

    let all_w_eq_p = (0..k).all(|i| weights[i] == terms[i].0);
    let scaled_cs = if let Some(dp) = d_rsq_pos {
        builder.push_step(L0Rule::MulNonNeg(cs_sum, dp))
    } else {
        cs_sum
    };
    let scaled_red = if all_w_eq_p {
        if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, w_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, w_prod_pos))
        }
    } else {
        reduced_concl
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_cs, scaled_red));

    // Compute `N_L = sum P_i * prod_{j!=i} r_j`.
    let mut nl_poly = Poly::zero();
    for (i, (ti, _)) in terms.iter().enumerate() {
        let mut pe = Poly::one();
        for (j, rv) in r_vars.iter().enumerate() {
            if j != i {
                pe = pe.mul(&Poly::var(rv), limits).ok()?;
            }
        }
        nl_poly = nl_poly.add(&ti.mul(&pe, limits).ok()?, limits).ok()?;
    }

    // Rewrite `r_m^2` -> `D_m` in `cs_sum` using `r_eq_steps`!
    // Exact difference: `d_rsq * W * sum_j P_j^2 * prod_{m!=j} (w_m * r_m^2) - d_rsq * W * sum_j P_j^2 * prod_{m!=j} (w_m * D_m)`
    // Telescope `prod_{m!=j} r_m^2 - prod_{m!=j} D_m = sum_{m!=j} (r_m^2 - D_m) * (prod_{t<m, t!=j} D_t) * (prod_{t>m, t!=j} r_t^2)`!
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
    let mut r_eq_coeffs: Vec<Poly> = vec![Poly::zero(); k];
    for (j, (tj, _)) in terms.iter().enumerate() {
        let pj2 = tj.pow(2, limits).ok()?;
        let mut w_except_j = Poly::one();
        for (m, wm) in weights.iter().enumerate() {
            if m != j {
                w_except_j = w_except_j.mul(wm, limits).ok()?;
            }
        }
        let base_j = d_rsq
            .mul(w_sum_poly, limits)
            .ok()?
            .mul(&pj2, limits)
            .ok()?
            .mul(&w_except_j, limits)
            .ok()?;
        for (m, rc) in r_eq_coeffs.iter_mut().enumerate() {
            if m == j {
                continue;
            }
            let mut prefix = Poly::one();
            for (t, dt) in d_polys.iter().enumerate() {
                if t == j || t >= m {
                    continue;
                }
                prefix = prefix.mul(dt, limits).ok()?;
            }
            let mut suffix = Poly::one();
            for (t, rv) in r_vars.iter().enumerate() {
                if t == j || t <= m {
                    continue;
                }
                let rt2 = Poly::var(rv).pow(2, limits).ok()?;
                suffix = suffix.mul(&rt2, limits).ok()?;
            }
            let coeff = base_j
                .mul(&prefix, limits)
                .ok()?
                .mul(&suffix, limits)
                .ok()?
                .neg();
            *rc = rc.add(&coeff, limits).ok()?;
        }
    }
    // Also rewrite `prod D_j` in `n_rsq * W_prod * prod D_j` to `n_rsq * W_prod * P^2`!
    // `P^2 - prod D_j = sum_m (r_m^2 - D_m) * (prod_{t<m} D_t) * (prod_{t>m} r_t^2)`!
    let n_rsq_w = n_rsq.mul(&w_prod, limits).ok()?;
    for m in 0..k {
        let mut prefix = Poly::one();
        for dt in &d_polys[..m] {
            prefix = prefix.mul(dt, limits).ok()?;
        }
        let mut suffix = Poly::one();
        for rv in &r_vars[m + 1..] {
            let rt2 = Poly::var(rv).pow(2, limits).ok()?;
            suffix = suffix.mul(&rt2, limits).ok()?;
        }
        let coeff = n_rsq_w
            .mul(&prefix, limits)
            .ok()?
            .mul(&suffix, limits)
            .ok()?;
        r_eq_coeffs[m] = r_eq_coeffs[m].add(&coeff, limits).ok()?;
    }
    for (m, c) in r_eq_coeffs.into_iter().enumerate() {
        if !c.is_zero() {
            ideal_terms.push((c.to_expr(), r_eq_steps[m]));
        }
    }

    // Now `combined + ideal_terms == W_prod * (n_rsq * P^2 - d_rsq * N_L^2)`!
    let p2 = prod_r.pow(2, limits).ok()?;
    let nl2 = nl_poly.pow(2, limits).ok()?;
    let core_sq = n_rsq
        .mul(&p2, limits)
        .ok()?
        .sub(&d_rsq.mul(&nl2, limits).ok()?, limits)
        .ok()?;
    let id_step = builder.push_step(L0Rule::PolyIdentity {
        target: w_prod.mul(&core_sq, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms,
    });
    let core_sq_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: id_step,
        pos_factor_step: w_prod_pos,
        quotient: core_sq.to_expr(),
    });

    // Factor `n_rsq * P^2 - d_rsq * N_L^2` into `(nr * P + dr * N_L) * (nr * P - dr * N_L)`
    // (modulo `other_r_eqs` if `other_side` had square roots like `(1/sqrt(2)) * sqrt(a+b+c)`!).
    let (nr, dr) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let nr_p = nr.mul(&prod_r, limits).ok()?;
    let dr_nl = dr.mul(&nl_poly, limits).ok()?;
    let conj_poly = nr_p.add(&dr_nl, limits).ok()?;
    let diff_poly = nr_p.sub(&dr_nl, limits).ok()?;

    // Prove `conj_poly > 0`!
    let nr_pos = builder.prove_pos(&nr.to_expr())?;
    let nr_p_pos = builder.push_step(L0Rule::MulPos(nr_pos, prod_r_pos));
    let dr_pos = if dr == Poly::one() {
        builder.push_step(L0Rule::ConstPos(BigRational::one()))
    } else {
        builder.prove_pos(&dr.to_expr())?
    };
    let mut nl_nn_step: Option<usize> = None;
    for (i, (ti, _)) in terms.iter().enumerate() {
        let p_nn = builder.prove_nonneg(&ti.to_expr())?;
        let mut ts = p_nn;
        for (j, &rp) in r_pos_steps.iter().enumerate() {
            if j != i {
                ts = builder.push_step(L0Rule::MulNonNeg(ts, rp));
            }
        }
        nl_nn_step = Some(match nl_nn_step {
            None => ts,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
        });
    }
    let dr_nl_nn = builder.push_step(L0Rule::MulNonNeg(dr_pos, nl_nn_step?));
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(nr_p_pos, dr_nl_nn));

    // Match `conj_poly * diff_poly = nr^2 * P^2 - dr^2 * N_L^2` with `core_sq = n_rsq * P^2 - d_rsq * N_L^2`!
    let mut rhs_ideal: Vec<(Expr, usize)> = Vec::new();
    let target_factor = conj_poly.mul(&diff_poly, limits).ok()?;
    let gap = target_factor.sub(&core_sq, limits).ok()?;
    if !gap.is_zero() {
        // Simple 1- or 2-radical rewrite for `other_r_eqs` (e.g., `r_k^2 - 2 = 0`, `r_B^2 - (a+b+c) = 0`)!
        if other_r_eqs.len() == 1 {
            // Try `P^2` or `-N_L^2` as ideal multiplier.
            let eq0 = &other_r_eqs[0].0;
            if gap == p2.mul(eq0, limits).ok()? {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[0].1));
            } else if gap == nl2.mul(eq0, limits).ok()?.neg() {
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[0].1));
            } else {
                return None;
            }
        } else if other_r_eqs.len() == 2 {
            // e.g. `(1/sqrt(2)) * sqrt(a+b+c)`: `nr = __cro1`, `dr = __cro0`,
            // `nr^2 * P^2 - dr^2 * N_L^2 - (B * P^2 - k * N_L^2) = P^2 * (__cro1^2 - B) - N_L^2 * (__cro0^2 - k)`!
            let eq0 = &other_r_eqs[0].0;
            let eq1 = &other_r_eqs[1].0;
            let try_a = p2
                .mul(eq1, limits)
                .ok()?
                .sub(&nl2.mul(eq0, limits).ok()?, limits)
                .ok()?;
            let try_b = p2
                .mul(eq0, limits)
                .ok()?
                .sub(&nl2.mul(eq1, limits).ok()?, limits)
                .ok()?;
            if gap == try_a {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[1].1));
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[0].1));
            } else if gap == try_b {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[0].1));
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[1].1));
            } else {
                return None;
            }
        } else {
            return None;
        }
    }

    let factor_step = builder.push_step(L0Rule::PolyIdentity {
        target: target_factor.to_expr(),
        base: Some(core_sq_step),
        ideal_terms: rhs_ideal,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: factor_step,
        pos_factor_step: conj_pos,
        quotient: diff_poly.to_expr(),
    });

    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

pub(crate) type RecipRadCauchyPlan = (
    Problem,
    Vec<(Poly, Expr)>,
    Vec<Poly>,
    Expr,
    Expr,
    Poly,
    bool,
);

pub(crate) fn step_build_recip_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RecipRadCauchyPlan> {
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
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() || Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;
    let chosen_weights = match parse_optional_weights(weights, k, limits)? {
        Some(ws) => ws,
        None => {
            if terms.iter().any(|(p, _)| p.degree() >= 1) {
                terms.iter().map(|(p, _)| p.clone()).collect()
            } else {
                vec![Poly::one(); k]
            }
        }
    };

    let mut w_sum_poly = Poly::zero();
    for w in &chosen_weights {
        w_sum_poly = w_sum_poly.add(w, limits).ok()?;
    }
    let mut frac_terms: Vec<Expr> = Vec::with_capacity(k);
    for i in 0..k {
        let (p_i, d_expr) = &terms[i];
        let w_i = &chosen_weights[i];
        let term_expr = if w_i == p_i {
            Expr::mk_div(p_i.to_expr(), d_expr.clone())
        } else if *w_i == Poly::one() {
            Expr::mk_div(Expr::mk_pow(p_i.to_expr(), Expr::int(2)), d_expr.clone())
        } else {
            Expr::mk_div(
                Expr::mk_pow(p_i.to_expr(), Expr::int(2)),
                Expr::mk_mul(w_i.to_expr(), d_expr.clone()),
            )
        };
        frac_terms.push(term_expr);
    }
    let rat_sum = frac_terms.into_iter().reduce(Expr::mk_add)?;
    let reduced_lhs = Expr::mk_mul(w_sum_poly.to_expr(), rat_sum);
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: reduced_lhs,
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: r_sq_expr.clone(),
        },
    };
    Some((
        reduced_prob,
        terms,
        chosen_weights,
        other_side.clone(),
        r_sq_expr,
        w_sum_poly,
        is_strict,
    ))
}

pub(crate) fn step_compose_recip_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, terms, chosen_weights, other_side, r_sq_expr, w_sum_poly, is_strict) =
        step_build_recip_radical_cauchy(problem, weights, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_cauchy_upper_cert(
            leaf_prob,
            &terms,
            &chosen_weights,
            &other_side,
            &r_sq_expr,
            &w_sum_poly,
            is_strict,
            leaf_cert,
            limits,
        )
    })
}
