use super::*;

/// Pure-L0 Squaring Lift for `L >= R` / `L <= R` / `L > R` / `L < R` where one side is
/// radical-free and the other side has a square-root factor (e.g. `3*sqrt(3)/4`, `9*sqrt(2)/4`,
/// `sqrt(3)*a*b*c`, `sqrt(3)*sqrt(a*b*c*(a+b+c))`, `1/sqrt(10)`).
/// Squares both sides into a 100% radical-free inequality, solves via `strategy`, and divides
/// out `L + R > 0` via `DivPosFactor` in pure L0!
pub fn prove_via_square_lift(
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
    let lhs_rad = problem.goal.lhs.has_radicals();
    let rhs_rad = problem.goal.rhs.has_radicals();
    // Apply when:
    // (a) exactly one side has radicals and squares cleanly to a radical-free expression, OR
    // (b) neither side has radicals, there is a degree-2 equality constraint (e.g. `ab+bc+ca = 1` or `a^2+b^2+c^2 = 1`),
    //     and `lhs` and `rhs` have opposite homogeneous parity (so squaring makes both even-degree for Upgrade A!).
    let parity_deg2_lift = if !lhs_rad && !rhs_rad {
        let has_deg2_eq = problem.assumptions.iter().any(|a| {
            a.op == RelOp::Eq
                && a.lhs.denominators().is_empty()
                && a.rhs.denominators().is_empty()
                && Poly::from_expr(&a.lhs, limits).is_ok_and(|p| p.is_homogeneous() == Some(2))
                && Poly::from_expr(&a.rhs, limits).is_ok_and(|p| p.degree() == 0)
        });
        if has_deg2_eq
            && let (Ok((n1, d1)), Ok((n2, d2))) = (
                Poly::rational_from_expr(&problem.goal.lhs, limits),
                Poly::rational_from_expr(&problem.goal.rhs, limits),
            )
            && let (Some(dn1), Some(dd1), Some(dn2), Some(dd2)) = (
                n1.is_homogeneous(),
                d1.is_homogeneous(),
                n2.is_homogeneous(),
                d2.is_homogeneous(),
            )
        {
            let deg_l = dn1 as i32 - dd1 as i32;
            let deg_r = dn2 as i32 - dd2 as i32;
            (deg_l - deg_r).abs() % 2 == 1
        } else {
            false
        }
    } else {
        false
    };
    if !lhs_rad && !rhs_rad && !parity_deg2_lift {
        if let Some(cert) = prove_via_parity_rearrange(problem, strategy, config, limits) {
            return Some(cert);
        }
        return None;
    }
    let (lhs_sq, _) = extract_rhs_sq(&problem.goal.lhs)?;
    let (rhs_sq, _) = extract_rhs_sq(&problem.goal.rhs)?;
    if lhs_sq.has_radicals() || rhs_sq.has_radicals() {
        return None;
    }

    let sq_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_sq,
            op: problem.goal.op,
            rhs: rhs_sq,
        },
    };
    let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, config) else {
        return None;
    };
    if !sq_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &sq_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_square_lift_cert(leaf_prob, &sq_prob, leaf_cert, strategy, config, limits)
    })
}

/// Parity rearrangement for polynomial goals under a degree-2 equality constraint
/// (e.g., `a*b + b*c + c*a = 1` or `a^2 + b^2 + c^2 = 1`).
/// Splits the target `lhs - rhs` (negated for `<=`/`<`) into `even_part + odd_part >= 0`,
/// tests `A >= B` where `(A, B)` is `(even_part, -odd_part)` or `(odd_part, -even_part)`,
/// proves `A >= 0` and `B >= 0` explicitly in L0, solves `A^2 >= B^2` (purely even degree),
/// and applies `NonNegSquareDiff` + `PolyIdentity` to certify the original goal.
fn prove_via_parity_rearrange(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !problem.goal.lhs.denominators().is_empty() || !problem.goal.rhs.denominators().is_empty() {
        return None;
    }
    let has_deg2_eq = problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            && a.lhs.denominators().is_empty()
            && a.rhs.denominators().is_empty()
            && Poly::from_expr(&a.lhs, limits).is_ok_and(|p| p.is_homogeneous() == Some(2))
            && Poly::from_expr(&a.rhs, limits).is_ok_and(|p| p.degree() == 0)
    });
    if !has_deg2_eq {
        return None;
    }
    let lp = Poly::from_expr(&problem.goal.lhs, limits).ok()?;
    let rp = Poly::from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = lp.sub(&rp, limits).ok()?;
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };
    if target.num_terms() > 64 || target.degree() > 6 {
        return None;
    }
    let mut even_terms = std::collections::BTreeMap::new();
    let mut odd_terms = std::collections::BTreeMap::new();
    for (m, c) in target.terms() {
        if m.degree() % 2 == 0 {
            even_terms.insert(m.clone(), c.clone());
        } else {
            odd_terms.insert(m.clone(), c.clone());
        }
    }
    if even_terms.is_empty() || odd_terms.is_empty() {
        return None;
    }
    let even_p = Poly::from_terms(even_terms);
    let odd_p = Poly::from_terms(odd_terms);

    for (a_poly, b_poly) in [(&even_p, &odd_p.neg()), (&odd_p, &even_p.neg())] {
        let mut probe = CertBuilder::new(limits);
        probe.seed_assumptions(problem);
        let a_expr = a_poly.to_expr();
        let b_expr = b_poly.to_expr();
        if probe.prove_nonneg(&a_expr).is_none() || probe.prove_nonneg(&b_expr).is_none() {
            continue;
        }
        let a_sq = a_poly.mul(a_poly, limits).ok()?;
        let b_sq = b_poly.mul(b_poly, limits).ok()?;
        let sq_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: a_sq.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: b_sq.to_expr(),
            },
        };
        let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, config) else {
            continue;
        };
        if !sq_cert.radical_lifts.is_empty()
            || sq_cert.homogenization.is_some()
            || sq_cert.case_split.is_some()
            || !sq_cert.denom_guards.is_empty()
        {
            continue;
        }
        if sq_prob.check_proof(&sq_cert, limits).is_err() {
            continue;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let lhs_nn = builder.prove_nonneg(&a_expr)?;
        let rhs_nn = builder.prove_nonneg(&b_expr)?;
        let offset = builder.steps.len();
        for r in &sq_cert.steps {
            builder.push_step(proof::relocate::shift_rule(r, offset));
        }
        let sq_diff = offset + sq_cert.conclusion;
        let diff_step = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff,
        });
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if problem.check_proof(&cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

fn assemble_square_lift_cert(
    problem: &Problem,
    sq_prob: &Problem,
    sq_cert: &ProofCert,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift all square roots in the radical side!
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    let mut r_eqs: Vec<(Poly, usize)> = Vec::new();
    let rads: Vec<Expr> = problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
        .collect();
    if rads.len() > 4 {
        return None;
    }
    for (ri, rad) in rads.into_iter().enumerate() {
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
        let rv = format!("__sqr{ri}");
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
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![rad.clone()]), r_nn));
            builder.denom_guards.push((Expr::Var(rv.clone()), r_nn));
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        r_eqs.push((eq_p, r_eq));
        lifted_lhs = lifted_lhs.replace_frac_power(&rad, 2, &rv);
        lifted_rhs = lifted_rhs.replace_frac_power(&rad, 2, &rv);
    }

    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    if !builder.guard_all_denominators(&lifted_lhs) || !builder.guard_all_denominators(&lifted_rhs)
    {
        return None;
    }

    // Splice `sq_cert`!
    let offset = builder.steps.len();
    let homogenization = sq_cert.homogenization.as_ref().map(|h| Homogenization {
        scale_sum: h.scale_sum.clone(),
        pos_sum_step: h.pos_sum_step.map(|s| s + offset),
        check_origin: h.check_origin,
    });
    for (de, sid) in &sq_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &sq_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let sq_concl = sq_cert.conclusion + offset;

    // Build `nl*dr + nr*dl > 0` and `nl*dr - nr*dl`!
    let (nl, dl) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let a_poly = nl.mul(&dr, limits).ok()?;
    let b_poly = nr.mul(&dl, limits).ok()?;
    let conj_poly = a_poly.add(&b_poly, limits).ok()?;
    let diff_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => a_poly.sub(&b_poly, limits).ok()?,
        RelOp::Le | RelOp::Lt => b_poly.sub(&a_poly, limits).ok()?,
        _ => return None,
    };
    let conj_pos = builder.prove_pos(&conj_poly.to_expr());
    let nonneg_pair = if conj_pos.is_none() {
        let (big_p, small_p) = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => (&a_poly, &b_poly),
            RelOp::Le | RelOp::Lt => (&b_poly, &a_poly),
            _ => return None,
        };
        let big_nn = if let Some(s) = builder.prove_nonneg(&big_p.to_expr()) {
            s
        } else if !big_p.to_expr().has_radicals()
            && !big_p
                .to_expr()
                .free_vars()
                .iter()
                .any(|v| v.starts_with("__sqr"))
        {
            let nn_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: big_p.to_expr(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };
            let mut sub_cfg = config.clone();
            sub_cfg.max_multistep_depth = 0;
            let nn_cert = if let Some(sc) = crate::sos::prove_inequality_sos(
                &nn_prob,
                sub_cfg.max_multiplier_degree,
                sub_cfg.max_sos_degree,
                sub_cfg.max_sos_vars,
                limits,
            ) {
                sc
            } else if let SolveOutcome::Proved(sc) = strategy.solve(&nn_prob, &sub_cfg) {
                sc
            } else {
                return None;
            };
            if nn_cert.case_split.is_some()
                || nn_cert.homogenization.is_some()
                || !nn_cert.radical_lifts.is_empty()
            {
                return None;
            }
            let off2 = builder.steps.len();
            for (de, sid) in &nn_cert.denom_guards {
                builder.denom_guards.push((de.clone(), sid + off2));
            }
            for rule in &nn_cert.steps {
                builder.push_step(shift_rule(rule, off2));
            }
            nn_cert.conclusion + off2
        } else {
            return None;
        };
        let small_nn = builder.prove_nonneg(&small_p.to_expr())?;
        Some((big_nn, small_nn))
    } else {
        None
    };

    // Compute exact `sq_target` proved by `sq_concl` and check `conj * diff - sq_target` modulo `r_eqs`!
    let (snl, sdl) = Poly::rational_from_expr(&sq_prob.goal.lhs, limits).ok()?;
    let (snr, sdr) = Poly::rational_from_expr(&sq_prob.goal.rhs, limits).ok()?;
    let sq_raw = snl
        .mul(&sdr, limits)
        .ok()?
        .sub(&snr.mul(&sdl, limits).ok()?, limits)
        .ok()?;
    let sq_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => sq_raw,
        RelOp::Le | RelOp::Lt => sq_raw.neg(),
        _ => return None,
    };

    let want_prod = conj_poly.mul(&diff_poly, limits).ok()?;
    let gap = want_prod.sub(&sq_target, limits).ok()?;
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
    if !gap.is_zero() {
        // Reduce `gap` using `r_eqs`: `r_i^2 = rn_i / rd_i`!
        let a2 = a_poly.pow(2, limits).ok()?;
        let b2 = b_poly.pow(2, limits).ok()?;
        let _ = (a2, b2);
        // Simple monomial-free reduction: divide `gap` by `r_eqs[0]` (and `r_eqs[1]` if 2 rads)
        // by checking exact substitution of `r_i^2` in `want_prod`!
        let mut rem = gap.clone();
        for (ri, (eq_p, eq_step)) in r_eqs.iter().enumerate() {
            let rv = &builder.radical_lifts[ri].var;
            let (q, next_rem) = div_rem_by_r_sq(&rem, eq_p, rv, limits)?;
            if !q.is_zero() {
                ideal_terms.push((q.to_expr(), *eq_step));
            }
            rem = next_rem;
        }
        if !rem.is_zero() {
            return None;
        }
    }

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: want_prod.to_expr(),
        base: Some(sq_concl),
        ideal_terms,
    });
    let concl = if let Some(cp) = conj_pos {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: cp,
            quotient: diff_poly.to_expr(),
        })
    } else if let Some((lhs_nn, rhs_nn)) = nonneg_pair {
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff: prod_step,
        })
    } else {
        return None;
    };
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Divide `poly` by `eq_p = rd * r^2 - rn` (where `rd` is a non-zero constant) with respect to `r^2`.
fn div_rem_by_r_sq(
    poly: &Poly,
    eq_p: &Poly,
    r_var: &str,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    // Extract leading coefficient `rd` of `r^2` in `eq_p` (must be a non-zero constant!).
    let r2_mon = expr::Monomial::from_powers([(r_var.to_string(), 2u32)].into_iter().collect());
    let rd = eq_p.terms().get(&r2_mon)?.clone();
    if rd.is_zero() {
        return None;
    }
    let mut rem = poly.clone();
    let mut quot = Poly::zero();
    for _ in 0..8 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if e >= 2 {
                let mut new_p = m.powers().clone();
                if e == 2 {
                    new_p.remove(r_var);
                } else {
                    new_p.insert(r_var.to_string(), e - 2);
                }
                let mut term = Poly::constant(c / &rd);
                for (v, &pe) in &new_p {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        quot = quot.add(&step_q, limits).ok()?;
        let sub_p = step_q.mul(eq_p, limits).ok()?;
        rem = rem.sub(&sub_p, limits).ok()?;
    }
    Some((quot, rem))
}

pub(crate) fn step_build_square_lift(problem: &Problem) -> Option<Problem> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (lhs_sq, _) = extract_rhs_sq(&problem.goal.lhs)?;
    let (rhs_sq, _) = extract_rhs_sq(&problem.goal.rhs)?;
    if lhs_sq.has_radicals() || rhs_sq.has_radicals() {
        return None;
    }
    Some(Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_sq,
            op: problem.goal.op,
            rhs: rhs_sq,
        },
    })
}

pub(crate) fn step_compose_square_lift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let sq_prob = step_build_square_lift(problem)?;
    let min_cfg = ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: 4,
        max_sos_vars: 4,
        max_multistep_depth: 0,
        ..Default::default()
    };
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_square_lift_cert(
            leaf_prob,
            &sq_prob,
            leaf_cert,
            &crate::MinimalLeafStrategy,
            &min_cfg,
            limits,
        )
    })
}
