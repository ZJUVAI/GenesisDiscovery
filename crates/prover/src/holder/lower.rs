use super::*;

/// Pure-L0 Hölder prover for `sum_i (P_i / sqrt(D_i)) >= R` (or `> R`, or `R <= sum ...`).
pub fn prove_recip_radical_via_holder(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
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
        if p.is_zero() {
            return None;
        }
        // Only support polynomial radicands `D_i` cleanly here.
        if Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;

    // Build weight choices `w_i`: (1) `w_i = 1`, (2) `w_i = var_i` if `P_i = 1` and `k == vars.len()`.
    let mut weight_sets: Vec<Vec<Poly>> = vec![vec![Poly::one(); k]];
    if problem.variables.len() == k && terms.iter().all(|(p, _)| p.degree() == 0) {
        weight_sets.push(problem.variables.iter().map(Poly::var).collect());
    }

    for weights in weight_sets {
        let mut s_poly = Poly::zero();
        let mut m_poly = Poly::zero();
        let mut ok = true;
        for (i, (p_i, d_expr)) in terms.iter().enumerate() {
            let Ok(d_poly) = Poly::from_expr(d_expr, limits) else {
                ok = false;
                break;
            };
            let w_i = &weights[i];
            let Ok(pw) = p_i.mul(w_i, limits) else {
                ok = false;
                break;
            };
            let Ok(w2) = w_i.pow(2, limits) else {
                ok = false;
                break;
            };
            let Ok(pw3d) = pw.mul(&w2, limits).and_then(|x| x.mul(&d_poly, limits)) else {
                ok = false;
                break;
            };
            let Ok(ns) = s_poly.add(&pw, limits) else {
                ok = false;
                break;
            };
            let Ok(nm) = m_poly.add(&pw3d, limits) else {
                ok = false;
                break;
            };
            s_poly = ns;
            m_poly = nm;
        }
        if !ok || s_poly.is_zero() || m_poly.is_zero() {
            continue;
        }

        // Reduced radical-free inequality: `S^3 >= R^2 * M` (or `>`).
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: Expr::mk_pow(s_poly.to_expr(), Expr::int(3)),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::mk_mul(r_sq_expr.clone(), m_poly.to_expr()),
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
                assemble_holder_cert(
                    leaf_prob, &terms, &weights, other_side, &s_poly, &m_poly, is_strict,
                    leaf_cert, limits,
                )
            })
        {
            return Some(cert);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_holder_cert(
    problem: &Problem,
    terms: &[(Poly, Expr)],
    weights: &[Poly],
    other_side: &Expr,
    s_poly: &Poly,
    m_poly: &Poly,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift all `sqrt(D_i)` on `sum_side` AND any `sqrt(...)` on `other_side`.
    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);

    for (i, (_, d_expr)) in terms.iter().enumerate() {
        let d_pos = builder.prove_pos(d_expr)?;
        let rv = format!("__hr{i}");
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
    }

    // Lift any radicals appearing in `other_side` (e.g. `sqrt((ab+bc+ca)/(a+b+c))`).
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
        let rv = format!("__hro{ri}");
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

    // Prove `w_i > 0`, `P_i' >= 0`, `r_i' = w_i * r_i > 0`, `S > 0`, `M > 0`.
    let mut p_prime_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut p_prime_nn: Vec<usize> = Vec::with_capacity(k);
    let mut r_prime_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut r_prime_pos: Vec<usize> = Vec::with_capacity(k);

    for i in 0..k {
        let w_pos = builder.prove_pos(&weights[i].to_expr())?;
        let p_nn = builder.prove_nonneg(&terms[i].0.to_expr())?;
        let pp_poly = terms[i].0.mul(&weights[i], limits).ok()?;
        let pp_nn = if weights[i] == Poly::one() {
            p_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(p_nn, w_pos))
        };
        let rp_poly = weights[i].mul(&Poly::var(&r_vars[i]), limits).ok()?;
        let rp_pos = if weights[i] == Poly::one() {
            r_pos_steps[i]
        } else {
            builder.push_step(L0Rule::MulPos(w_pos, r_pos_steps[i]))
        };
        p_prime_polys.push(pp_poly);
        p_prime_nn.push(pp_nn);
        r_prime_polys.push(rp_poly);
        r_prime_pos.push(rp_pos);
    }

    let s_pos = builder.prove_pos(&s_poly.to_expr())?;
    let m_pos = builder.prove_pos(&m_poly.to_expr())?;

    // Compute `P = prod r_j'` (`Gt`), `prod_except[i] = prod_{j!=i} r_j'` (`Gt`), and `N_L = sum P_i' * prod_except[i]` (`Gt`).
    let mut prod_r = r_prime_polys[0].clone();
    let mut prod_r_pos = r_prime_pos[0];
    for i in 1..k {
        prod_r = prod_r.mul(&r_prime_polys[i], limits).ok()?;
        prod_r_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, r_prime_pos[i]));
    }

    let mut prod_except_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut prod_except_pos: Vec<usize> = Vec::with_capacity(k);
    let mut nl_poly = Poly::zero();
    let mut nl_nn: Option<usize> = None;
    for i in 0..k {
        let mut pe = Poly::one();
        let mut pe_pos: Option<usize> = None;
        for j in 0..k {
            if j == i {
                continue;
            }
            pe = pe.mul(&r_prime_polys[j], limits).ok()?;
            pe_pos = Some(match pe_pos {
                None => r_prime_pos[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, r_prime_pos[j])),
            });
        }
        let pep = pe_pos?;
        let term_poly = p_prime_polys[i].mul(&pe, limits).ok()?;
        nl_poly = nl_poly.add(&term_poly, limits).ok()?;
        let t_step = builder.push_step(L0Rule::MulNonNeg(p_prime_nn[i], pep));
        nl_nn = Some(match nl_nn {
            None => t_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_step)),
        });
        prod_except_polys.push(pe);
        prod_except_pos.push(pep);
    }

    // Prove `N_L > 0` (if every `P_i' > 0`, `nl_nn` is already `Gt`; otherwise prove via `builder.prove_pos` if possible).
    let nl_pos = {
        let mut strict_nl: Option<usize> = None;
        let mut all_strict = true;
        for i in 0..k {
            if let Some(pp_pos) = builder.prove_pos(&p_prime_polys[i].to_expr()) {
                let ts = builder.push_step(L0Rule::MulPos(pp_pos, prod_except_pos[i]));
                strict_nl = Some(match strict_nl {
                    None => ts,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
                });
            } else {
                all_strict = false;
                break;
            }
        }
        if all_strict {
            strict_nl?
        } else {
            // Fallback: `N_L > 0` may still be provable directly (e.g. `a*b + b*c + c*a > 0`).
            builder.prove_pos(&nl_poly.to_expr())?
        }
    };

    // Inline-expand pure-L0 Hölder identity:
    // `sum_i P_i' * prod_except[i] * (N_L * r_i' + 2 * S * P) * (N_L * r_i' - S * P)^2 >= 0`.
    let sp_poly = s_poly.mul(&prod_r, limits).ok()?;
    let sp_pos = builder.push_step(L0Rule::MulPos(s_pos, prod_r_pos));
    let two_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
    let two_sp_pos = builder.push_step(L0Rule::MulPos(two_pos, sp_pos));

    let mut holder_sum: Option<usize> = None;
    for i in 0..k {
        let nl_ri = nl_poly.mul(&r_prime_polys[i], limits).ok()?;
        let nl_ri_pos = builder.push_step(L0Rule::MulPos(nl_pos, r_prime_pos[i]));
        let lin_pos = builder.push_step(L0Rule::AddNonNeg(nl_ri_pos, two_sp_pos));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(
            nl_ri.sub(&sp_poly, limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(p_prime_nn[i], prod_except_pos[i]));
        let t2 = builder.push_step(L0Rule::MulNonNeg(t1, lin_pos));
        let t3 = builder.push_step(L0Rule::MulNonNeg(t2, diff_sq));
        holder_sum = Some(match holder_sum {
            None => t3,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t3)),
        });
    }
    let holder_sum = holder_sum?;

    // Compute `M_r = sum_i P_i' * (r_i')^2` and rewrite `M_r - M = sum_i P_i' * w_i^2 * (r_i^2 - D_i)`.
    let mut m_r = Poly::zero();
    for i in 0..k {
        let ri2 = r_prime_polys[i].pow(2, limits).ok()?;
        m_r = m_r
            .add(&p_prime_polys[i].mul(&ri2, limits).ok()?, limits)
            .ok()?;
    }

    // Divide `holder_sum == (N_L * P) * (N_L^2 * M_r - S^3 * P^2)` by `N_L * P > 0`.
    let nl_p = nl_poly.mul(&prod_r, limits).ok()?;
    let nl_p_pos = builder.push_step(L0Rule::MulPos(nl_pos, prod_r_pos));
    let nl2 = nl_poly.pow(2, limits).ok()?;
    let p2 = prod_r.pow(2, limits).ok()?;
    let s3 = s_poly.pow(3, limits).ok()?;
    let holder_core_r = nl2
        .mul(&m_r, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_id = builder.push_step(L0Rule::PolyIdentity {
        target: nl_p.mul(&holder_core_r, limits).ok()?.to_expr(),
        base: Some(holder_sum),
        ideal_terms: vec![],
    });
    let holder_core_r_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: holder_id,
        pos_factor_step: nl_p_pos,
        quotient: holder_core_r.to_expr(),
    });

    // Replace `M_r` with `M` using `r_i^2 - D_i = 0`!
    let mut ideal_m: Vec<(Expr, usize)> = Vec::with_capacity(k);
    for i in 0..k {
        let w2 = weights[i].pow(2, limits).ok()?;
        let coeff = nl2
            .mul(&p_prime_polys[i], limits)
            .ok()?
            .mul(&w2, limits)
            .ok()?
            .neg();
        ideal_m.push((coeff.to_expr(), r_eq_steps[i]));
    }
    let holder_core_m = nl2
        .mul(m_poly, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_core_m_step = builder.push_step(L0Rule::PolyIdentity {
        target: holder_core_m.to_expr(),
        base: Some(holder_core_r_step),
        ideal_terms: ideal_m,
    });

    // Splice `reduced_cert` (`S^3 * d_rsq - n_rsq * M >= 0` or `> 0`) and its homogenization!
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

    // Extract `(nr, dr)` of `lifted_other` (where `R = nr / dr`, `dr > 0`, `nr >= 0`).
    let (nr, dr) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let dr_pos = if dr == Poly::one() {
        builder.push_step(L0Rule::ConstPos(BigRational::one()))
    } else {
        builder.prove_pos(&dr.to_expr())?
    };
    let dr2_pos = builder.push_step(L0Rule::MulPos(dr_pos, dr_pos));
    let p2_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, prod_r_pos));

    // Scale `holder_core_m_step` by `dr^2` (or `d_rsq`) and combine with `p2 * reduced_concl`!
    // Check `other_side` squared rational form `(n_rsq, d_rsq)` so the denominator matches `reduced_concl`!
    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;
    let (_, d_rsq) = Poly::rational_from_expr(&r_sq_expr, limits).ok()?;
    let d_rsq_pos = if d_rsq == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_rsq.to_expr())?)
    };

    let scaled_holder = if let Some(dp) = d_rsq_pos {
        builder.push_step(L0Rule::MulNonNeg(holder_core_m_step, dp))
    } else {
        holder_core_m_step
    };
    let scaled_reduced = if is_strict {
        builder.push_step(L0Rule::MulPos(p2_pos, reduced_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(p2_pos, reduced_concl))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_holder, scaled_reduced));

    // Now `combined` proves `d_rsq * N_L^2 * M - n_rsq * P^2 * M >= 0` (or `> 0`)!
    // Notice `dr^2 * N_L^2 - nr^2 * P^2` relates to `d_rsq * N_L^2 - n_rsq * P^2` via `other_r_eqs`
    // (when `other_side = sqrt(B_n / B_d)`, `d_rsq = B_d`, `dr = 1`, `nr = __hro0`, `B_d * __hro0^2 - B_n = 0`)!
    // Build `diff_sq_target = (dr * N_L + nr * P) * (dr * N_L - nr * P) * M` (scaled if `d_rsq != dr^2`).
    let mut ideal_rhs: Vec<(Expr, usize)> = Vec::new();
    let (scale_eq, use_dr2) = if other_r_eqs.is_empty() {
        (Poly::one(), true)
    } else if other_r_eqs.len() == 1 && dr == Poly::one() {
        // `d_rsq * N_L^2 * M - n_rsq * P^2 * M + (d_rsq * nr^2 - n_rsq) * P^2 * M` = `d_rsq * M * (N_L^2 - nr^2 * P^2)`!
        //Wait: `other_r_eqs[0]` is `B_d * r^2 - B_n = 0`!
        // Multiply `combined` (which has `B_d * N_L^2 * M - B_n * P^2 * M`) by `1`:
        // `B_d * M * (N_L^2 - r^2 * P^2) = (B_d * N_L^2 * M - B_n * P^2 * M) - P^2 * M * (B_d * r^2 - B_n)`!
        let h_coeff = p2.mul(m_poly, limits).ok()?.neg();
        ideal_rhs.push((h_coeff.to_expr(), other_r_eqs[0].1));
        (d_rsq.clone(), false)
    } else {
        return None;
    };

    let dr_nl = dr.mul(&nl_poly, limits).ok()?;
    let nr_p = nr.mul(&prod_r, limits).ok()?;
    let conj_poly = dr_nl.add(&nr_p, limits).ok()?;
    let diff_poly = dr_nl.sub(&nr_p, limits).ok()?;

    // Prove `conj_poly = dr * N_L + nr * P > 0`!
    let dr_nl_pos = builder.push_step(L0Rule::MulPos(dr_pos, nl_pos));
    let nr_nn = builder.prove_nonneg(&nr.to_expr())?;
    let nr_p_nn = builder.push_step(L0Rule::MulNonNeg(nr_nn, prod_r_pos));
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(dr_nl_pos, nr_p_nn));

    let divisor_poly = if use_dr2 {
        m_poly.mul(&conj_poly, limits).ok()?
    } else {
        scale_eq
            .mul(m_poly, limits)
            .ok()?
            .mul(&conj_poly, limits)
            .ok()?
    };
    let divisor_pos = if use_dr2 {
        builder.push_step(L0Rule::MulPos(m_pos, conj_pos))
    } else if let Some(dp) = d_rsq_pos {
        let dm = builder.push_step(L0Rule::MulPos(dp, m_pos));
        builder.push_step(L0Rule::MulPos(dm, conj_pos))
    } else {
        builder.push_step(L0Rule::MulPos(m_pos, conj_pos))
    };

    // Scale `combined` if `use_dr2` and `dr^2 != d_rsq` (e.g. `d_rsq` was simplified).
    let base_step = if use_dr2 && d_rsq != dr.pow(2, limits).ok()? {
        let _ = dr2_pos;
        return None;
    } else {
        combined
    };

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: divisor_poly.mul(&diff_poly, limits).ok()?.to_expr(),
        base: Some(base_step),
        ideal_terms: ideal_rhs,
    });
    let diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: divisor_pos,
        quotient: diff_poly.to_expr(),
    });

    // Finally, relate `diff_poly = dr * N_L - nr * P` to the exact `target_poly` of `problem.goal`
    // (note `diff_poly` has extra factor `prod_i w_i` when weights != 1!).
    let mut w_prod = Poly::one();
    let mut w_prod_pos: Option<usize> = None;
    for w in weights {
        if *w != Poly::one() {
            let wp = builder.prove_pos(&w.to_expr())?;
            w_prod = w_prod.mul(w, limits).ok()?;
            w_prod_pos = Some(match w_prod_pos {
                None => wp,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, wp)),
            });
        }
    }

    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (gln, gld) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let raw_goal = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_goal,
        RelOp::Le | RelOp::Lt => raw_goal.neg(),
        _ => return None,
    };

    let concl = if diff_poly == target_poly {
        diff_step
    } else if let Some(wpp) = w_prod_pos {
        let p_id = builder.push_step(L0Rule::PolyIdentity {
            target: w_prod.mul(&target_poly, limits).ok()?.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: p_id,
            pos_factor_step: wpp,
            quotient: target_poly.to_expr(),
        })
    } else {
        builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        })
    };

    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

pub(crate) type RecipRadHolderPlan = (
    Problem,
    Vec<(Poly, Expr)>,
    Vec<Poly>,
    Expr,
    Poly,
    Poly,
    bool,
);

pub(crate) fn step_build_recip_radical_holder(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RecipRadHolderPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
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
        None => vec![Poly::one(); k],
    };

    let mut s_poly = Poly::zero();
    let mut m_poly = Poly::zero();
    for (i, (p_i, d_expr)) in terms.iter().enumerate() {
        let d_poly = Poly::from_expr(d_expr, limits).ok()?;
        let w_i = &chosen_weights[i];
        let pw = p_i.mul(w_i, limits).ok()?;
        let w2 = w_i.pow(2, limits).ok()?;
        let pw3d = pw
            .mul(&w2, limits)
            .and_then(|x| x.mul(&d_poly, limits))
            .ok()?;
        s_poly = s_poly.add(&pw, limits).ok()?;
        m_poly = m_poly.add(&pw3d, limits).ok()?;
    }
    if s_poly.is_zero() || m_poly.is_zero() {
        return None;
    }

    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_pow(s_poly.to_expr(), Expr::int(3)),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::mk_mul(r_sq_expr, m_poly.to_expr()),
        },
    };
    Some((
        reduced_prob,
        terms,
        chosen_weights,
        other_side.clone(),
        s_poly,
        m_poly,
        is_strict,
    ))
}

pub(crate) fn step_compose_recip_radical_holder(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, terms, chosen_weights, other_side, s_poly, m_poly, is_strict) =
        step_build_recip_radical_holder(problem, weights, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_holder_cert(
            leaf_prob,
            &terms,
            &chosen_weights,
            &other_side,
            &s_poly,
            &m_poly,
            is_strict,
            leaf_cert,
            limits,
        )
    })
}
