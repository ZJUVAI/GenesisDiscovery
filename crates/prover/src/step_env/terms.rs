//! Compile cyclic term bounds once. The reduction retains the bridge proof.
use super::homogenize::exact_quotient;
use super::{flatten_add, substitution::subst_rule};
use crate::{SolveOutcome, Strategy, find_counterexample};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse};
use num_rational::BigRational;
use num_traits::One;
use proof::{CertBuilder, relocate::shift_with_roots};
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Build cyclic term bounds `[B_0, ..., B_{n-1}]` from template `bound_str` by cyclically
/// permuting `problem.variables` (`v_j -> v_{(j + shift) % n}`).
fn build_cyclic_term_bounds(
    problem: &Problem,
    bound_str: &str,
) -> Result<(Expr, Vec<Expr>, bool), String> {
    let b0 = parse(bound_str).map_err(|e| format!("term_bound `{bound_str}`: {e}"))?;
    if !b0.free_vars().iter().all(|v| problem.variables.contains(v)) {
        return Err("term_bound contains an undeclared variable".into());
    }
    if b0.has_transcendental() {
        return Err("term_bound contains transcendental function".to_string());
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return Err("term_bound requires 2..=6 variables".to_string());
    }
    let sum_on_lhs = match problem.goal.op {
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt => {
            let mut t = Vec::new();
            flatten_add(&problem.goal.lhs, &mut t);
            t.len() == n
        }
        _ => return Err("term_bound requires inequality goal".to_string()),
    };
    let sum_side = if sum_on_lhs {
        &problem.goal.lhs
    } else {
        &problem.goal.rhs
    };
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != n {
        return Err(format!(
            "term_bound requires sum side to have {n} additive terms (got {})",
            terms.len()
        ));
    }

    let mut bounds = Vec::with_capacity(n);
    for shift in 0..n {
        let mut cyc = BTreeMap::new();
        for (j, vj) in problem.variables.iter().enumerate() {
            cyc.insert(
                vj.clone(),
                Expr::Var(problem.variables[(j + shift) % n].clone()),
            );
        }
        bounds.push(b0.substitute(&cyc));
    }
    let sum_b = bounds
        .clone()
        .into_iter()
        .reduce(Expr::mk_add)
        .ok_or_else(|| "empty cyclic bounds".to_string())?;
    Ok((sum_b, bounds, sum_on_lhs))
}

/// Prove `sum_i T_i op sum_i B_i` by proving each single-term `T_i op B_i` via pure-L0 leaf solver
/// and summing the `n` single-term certificates in pure L0.
pub(super) fn prove_cyclic_terms_bridge_cert(
    problem: &Problem,
    bound_str: &str,
    strategy: &dyn Strategy,
    limits: PolyLimits,
) -> Result<(Problem, ProofCert, bool), String> {
    let (sum_b, bounds, sum_on_lhs) = build_cyclic_term_bounds(problem, bound_str)?;
    let (sum_side, other_side) = if sum_on_lhs {
        (&problem.goal.lhs, &problem.goal.rhs)
    } else {
        (&problem.goal.rhs, &problem.goal.lhs)
    };
    // Determine direction: are we proving `sum_side >= sum_b` (`is_lower = true`) or `sum_side <= sum_b` (`is_lower = false`)?
    let is_lower = match (problem.goal.op, sum_on_lhs) {
        (RelOp::Ge | RelOp::Gt, true) | (RelOp::Le | RelOp::Lt, false) => true,
        (RelOp::Le | RelOp::Lt, true) | (RelOp::Ge | RelOp::Gt, false) => false,
        _ => return Err("term_bound requires inequality goal".to_string()),
    };

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    let n = terms.len();

    let fast_cfg = super::fast_config(true);

    // Prove each single-term `T_i >= B_i` (if `is_lower`) or `B_i >= T_i` (if `!is_lower`)!
    let mut term_certs: Vec<ProofCert> = Vec::with_capacity(n);
    for i in 0..n {
        if crate::search::deadline_exceeded() {
            return Err("term bound budget exhausted".into());
        }
        let term_goal = if is_lower {
            Relation {
                lhs: terms[i].clone(),
                op: RelOp::Ge,
                rhs: bounds[i].clone(),
            }
        } else {
            Relation {
                lhs: bounds[i].clone(),
                op: RelOp::Ge,
                rhs: terms[i].clone(),
            }
        };
        let term_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: term_goal,
        };
        if let Some(_ce) = find_counterexample(&term_prob, 128) {
            return Err(format!("term {i} bound `{}` is false", term_prob.goal));
        }
        let cert_opt = crate::sos::prove_inequality_sos_no_homog(
            &term_prob,
            1,
            fast_cfg.max_sos_degree,
            fast_cfg.max_sos_vars,
            limits,
        )
        .or_else(|| {
            let out = strategy.solve(&term_prob, &fast_cfg);
            match out {
                SolveOutcome::Proved(c) => Some(c),
                _ => None,
            }
        });
        let Some(tc) = cert_opt else {
            return Err(format!(
                "term {i} bound `{}` not proved by leaf",
                term_prob.goal
            ));
        };
        term_prob
            .check_proof(&tc, limits)
            .map_err(|e| format!("term {i}: {e}"))?;
        if tc.case_split.is_some() || tc.homogenization.is_some() {
            return Err("term_bound requires flat non-homogenized single-term cert".to_string());
        }
        term_certs.push(tc);
    }

    // Sum all `n` single-term certificates in pure L0 (`(T_0 - B_0) + ... + (T_{n-1} - B_{n-1}) >= 0`),
    // clearing each term's rational expression by multiplying by the other terms' positive denominators!
    let sum_bridge_goal = if sum_on_lhs {
        Relation {
            lhs: sum_side.clone(),
            op: if matches!(problem.goal.op, RelOp::Ge | RelOp::Gt) {
                RelOp::Ge
            } else {
                RelOp::Le
            },
            rhs: sum_b.clone(),
        }
    } else {
        Relation {
            lhs: sum_b.clone(),
            op: if matches!(problem.goal.op, RelOp::Ge | RelOp::Gt) {
                RelOp::Ge
            } else {
                RelOp::Le
            },
            rhs: sum_side.clone(),
        }
    };
    let bridge_first_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: sum_bridge_goal,
    };

    let sum_terms_cert = combine_additive_term_certs(
        &bridge_first_prob,
        &terms,
        &bounds,
        is_lower,
        &term_certs,
        limits,
    )?;

    let residual_goal = if sum_on_lhs {
        Relation {
            lhs: sum_b,
            op: problem.goal.op,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: problem.goal.op,
            rhs: sum_b,
        }
    };
    let residual_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: residual_goal,
    };
    Ok((residual_prob, sum_terms_cert, sum_on_lhs))
}

fn combine_additive_term_certs(
    bridge_prob: &Problem,
    terms: &[Expr],
    bounds: &[Expr],
    is_lower: bool,
    term_certs: &[ProofCert],
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    let n = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(bridge_prob);
    if !builder.guard_all_denominators(&bridge_prob.goal.lhs)
        || !builder.guard_all_denominators(&bridge_prob.goal.rhs)
    {
        return Err("term_bound failed to guard denominators".to_string());
    }

    // Splice each `term_certs[i]` (proving `nt_i * db_i - nb_i * dt_i >= 0` or reversed) and
    // record its cleared denominator `dt_i * db_i > 0`!
    let mut concl_steps = Vec::with_capacity(n);
    let mut den_pos_steps = Vec::with_capacity(n);
    for i in 0..n {
        let tc = &term_certs[i];
        let step_off = builder.steps.len();
        let rad_off = builder.radical_lifts.len();
        let mut rad_rename = BTreeMap::new();
        for (ridx, rl) in tc.radical_lifts.iter().enumerate() {
            let new_name = format!("__tb{i}_{ridx}_{}", rl.var);
            rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
            builder.radical_lifts.push(RadicalLift {
                var: new_name,
                radicand: rl.radicand.substitute(&rad_rename),
                nonneg_step: rl.nonneg_step + step_off,
                degree: rl.degree,
            });
        }
        for (de, gs) in &tc.denom_guards {
            let re = if rad_rename.is_empty() {
                de.clone()
            } else {
                de.substitute(&rad_rename)
            };
            builder.denom_guards.push((re, gs + step_off));
        }
        for s in &tc.steps {
            let rs = if rad_rename.is_empty() {
                s.clone()
            } else {
                subst_rule(s, &rad_rename)
            };
            builder.push_step(shift_with_roots(&rs, step_off, rad_off));
        }
        concl_steps.push(tc.conclusion + step_off);

        let (_, dt_i) = Poly::rational_from_expr(&terms[i], limits)
            .map_err(|e| format!("term {i} rational: {e}"))?;
        let (_, db_i) = Poly::rational_from_expr(&bounds[i], limits)
            .map_err(|e| format!("bound {i} rational: {e}"))?;
        let prod_di = dt_i
            .mul(&db_i, limits)
            .map_err(|e| format!("denom mul: {e}"))?;
        let di_pos = if prod_di == Poly::one() {
            builder.push_step(L0Rule::ConstPos(BigRational::one()))
        } else {
            builder
                .prove_pos(&prod_di.to_expr())
                .ok_or_else(|| format!("cannot prove term {i} denominator positive"))?
        };
        den_pos_steps.push((prod_di, di_pos));
    }

    // Scale each `concl_steps[i]` by `prod_{j != i} (dt_j * db_j) > 0` and sum!
    let mut total_step: Option<usize> = None;
    for (i, &cs_i) in concl_steps.iter().enumerate() {
        let mut s = cs_i;
        for (j, (dj, dj_pos)) in den_pos_steps.iter().enumerate() {
            if j != i && *dj != Poly::one() {
                s = builder.push_step(L0Rule::MulNonNeg(s, *dj_pos));
            }
        }
        total_step = Some(match total_step {
            None => s,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, s)),
        });
    }
    let total_s = total_step.ok_or_else(|| "empty terms".to_string())?;

    // Match `bridge_prob`'s cleared goal polynomial (cancelling any duplicate denominator factor if `dl * dr` collapsed)!
    let (bnl, bdl) = Poly::rational_from_expr(&bridge_prob.goal.lhs, limits)
        .map_err(|e| format!("bridge lhs: {e}"))?;
    let (bnr, bdr) = Poly::rational_from_expr(&bridge_prob.goal.rhs, limits)
        .map_err(|e| format!("bridge rhs: {e}"))?;
    let raw_b = bnl
        .mul(&bdr, limits)
        .and_then(|x| bnr.mul(&bdl, limits).and_then(|y| x.sub(&y, limits)))
        .map_err(|e| format!("bridge diff: {e}"))?;
    let bridge_target = match bridge_prob.goal.op {
        RelOp::Ge | RelOp::Gt => raw_b,
        RelOp::Le | RelOp::Lt => raw_b.neg(),
        _ => return Err("invalid bridge op".to_string()),
    };
    let _ = is_lower;

    let mut full_den = Poly::one();
    for (di, _) in &den_pos_steps {
        full_den = full_den.mul(di, limits).map_err(|e| e.to_string())?;
    }
    let collapsed_den = bdl.mul(&bdr, limits).map_err(|e| e.to_string())?;

    let concl = if full_den == collapsed_den {
        builder.push_step(L0Rule::PolyIdentity {
            target: bridge_target.to_expr(),
            base: Some(total_s),
            ideal_terms: vec![],
        })
    } else {
        // `total_s` proves `(full_den / collapsed_den) * bridge_target >= 0`!
        let extra_factor = exact_quotient(&full_den, &collapsed_den, limits)
            .ok_or_else(|| "term_bound denominator factor mismatch".to_string())?;
        let extra_pos = builder
            .prove_pos(&extra_factor.to_expr())
            .ok_or_else(|| "term_bound extra denom factor positivity failed".to_string())?;
        let prod_target = extra_factor
            .mul(&bridge_target, limits)
            .map_err(|e| e.to_string())?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: prod_target.to_expr(),
            base: Some(total_s),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: extra_pos,
            quotient: bridge_target.to_expr(),
        })
    };

    let cert = builder.finish(concl);
    verify_proof(bridge_prob, &cert, limits)
        .map_err(|e| format!("term_bound bridge L0 verify failed: {e}"))?;
    Ok(cert)
}
