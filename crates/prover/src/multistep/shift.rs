use super::*;

/// Pure-L0 Linear Inequality Shift:
/// When an assumption has the form `v_k >= E(other_vars)` (e.g., `a >= b + c`),
/// substitutes `v_k = E + __t` with `__t >= 0`, solves the resulting positive-orthant problem
/// via `strategy.solve`, and back-substitutes `__t -> v_k - E` (including `CaseSplitCert`!).
pub(super) fn prove_via_linear_ineq_shift(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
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
    if problem.variables.len() < 2 || problem.variables.len() > 4 {
        return None;
    }

    // Look for an assumption `v_k >= E` (or `E <= v_k`) where `E` is a non-zero positive linear combination of other vars.
    let mut found: Option<(usize, String, Expr)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (cand_v, cand_e) = match a.op {
            RelOp::Ge | RelOp::Gt => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone())
                } else {
                    continue;
                }
            }
            RelOp::Le | RelOp::Lt => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone())
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if !problem.variables.contains(&cand_v) || cand_e.has_radicals() {
            continue;
        }
        let Ok(ep) = Poly::from_expr(&cand_e, limits) else {
            continue;
        };
        if ep.degree() != 1 || ep.terms().keys().any(|m| m.powers().contains_key(&cand_v)) {
            continue;
        }
        if ep.terms().values().all(Signed::is_positive) {
            found = Some((idx, cand_v, cand_e));
            break;
        }
    }
    let (assump_idx, shift_var, base_expr) = found?;
    let t_var = "__sht".to_string();
    let mut fwd_sub = BTreeMap::new();
    fwd_sub.insert(
        shift_var.clone(),
        Expr::mk_add(base_expr.clone(), Expr::Var(t_var.clone())),
    );
    let mut back_sub = BTreeMap::new();
    back_sub.insert(
        t_var.clone(),
        Expr::mk_sub(Expr::Var(shift_var.clone()), base_expr),
    );

    let new_vars: Vec<String> = problem
        .variables
        .iter()
        .map(|v| {
            if v == &shift_var {
                t_var.clone()
            } else {
                v.clone()
            }
        })
        .collect();
    let mut new_assumps = Vec::new();
    let mut orig_map: Vec<usize> = Vec::new();
    for (i, a) in problem.assumptions.iter().enumerate() {
        if i == assump_idx {
            let op = match a.op {
                RelOp::Ge | RelOp::Le => RelOp::Ge,
                RelOp::Gt | RelOp::Lt => RelOp::Gt,
                _ => return None,
            };
            new_assumps.push(Relation {
                lhs: Expr::Var(t_var.clone()),
                op,
                rhs: Expr::int(0),
            });
            orig_map.push(i);
            continue;
        }
        // Skip bare `shift_var > 0` / `>= 0` (redundant once other vars > 0 and t >= 0).
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && v == &shift_var
            && r.is_zero()
        {
            continue;
        }
        new_assumps.push(Relation {
            lhs: a.lhs.substitute(&fwd_sub),
            op: a.op,
            rhs: a.rhs.substitute(&fwd_sub),
        });
        orig_map.push(i);
    }
    let sub_prob = Problem {
        variables: new_vars,
        assumptions: new_assumps,
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_sub),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_sub),
        },
    };
    let SolveOutcome::Proved(sub_cert) = strategy.solve(&sub_prob, sub_config) else {
        return None;
    };
    if sub_cert.homogenization.is_some() || !sub_cert.radical_lifts.is_empty() {
        return None;
    }

    replay_linear_shift_cert(problem, &sub_cert, &back_sub, &orig_map, limits)
}

fn replay_linear_shift_cert(
    problem: &Problem,
    sub_cert: &ProofCert,
    back_sub: &BTreeMap<String, Expr>,
    orig_map: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sub_cert.case_split {
        let mapped_split = cs.split_expr.substitute(back_sub);
        let new_orig_idx = problem.assumptions.len();
        let mut next_map = orig_map.to_vec();
        next_map.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: mapped_split.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            replay_linear_shift_cert(&nn_prob, &cs.nonneg_branch, back_sub, &next_map, limits)?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(mapped_split.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            replay_linear_shift_cert(&np_prob, &cs.nonpos_branch, back_sub, &next_map, limits)?;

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
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut remap = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*orig_map.get(*idx)?)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => {
                builder.push_step(L0Rule::SquareNonNeg(e.substitute(back_sub)))
            }
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.substitute(back_sub),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.substitute(back_sub), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.substitute(back_sub),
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
            _ => return None,
        };
        remap.push(nid);
    }
    let cert = builder.finish(remap[sub_cert.conclusion]);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

pub(crate) fn step_build_linear_shift(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<(Problem, BTreeMap<String, Expr>, Vec<usize>)> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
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
    if problem.variables.is_empty() || problem.variables.len() > 6 {
        return None;
    }

    // Match either `v_k >= E(other_vars)` or `v_k >= c` (`c > 0` constant, e.g. `a >= 1`).
    let mut shifts: Vec<(usize, String, Expr, RelOp)> = Vec::new();
    let mut shifted_vars: BTreeSet<String> = BTreeSet::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (cand_v, cand_e, norm_op) = match a.op {
            RelOp::Ge => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone(), RelOp::Ge)
                } else {
                    continue;
                }
            }
            RelOp::Gt => {
                if let Expr::Var(v) = &a.lhs {
                    (v.clone(), a.rhs.clone(), RelOp::Gt)
                } else {
                    continue;
                }
            }
            RelOp::Le => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone(), RelOp::Ge)
                } else {
                    continue;
                }
            }
            RelOp::Lt => {
                if let Expr::Var(v) = &a.rhs {
                    (v.clone(), a.lhs.clone(), RelOp::Gt)
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if !problem.variables.contains(&cand_v)
            || shifted_vars.contains(&cand_v)
            || cand_e.has_radicals()
        {
            continue;
        }
        let Ok(ep) = Poly::from_expr(&cand_e, limits) else {
            continue;
        };
        if ep.is_zero() || ep.degree() > 1 {
            continue;
        }
        if ep.terms().keys().any(|m| {
            m.powers()
                .keys()
                .any(|v| v == &cand_v || shifted_vars.contains(v))
        }) {
            continue;
        }
        // Only shift linear expressions of other variables synchronously (1 variable) or constant shifts on all matching variables!
        if ep.degree() == 1 && !shifts.is_empty() {
            continue;
        }
        if shifts
            .iter()
            .any(|(_, _, e, _)| Poly::from_expr(e, limits).is_ok_and(|p| p.degree() == 1))
        {
            continue;
        }
        if ep.terms().values().all(Signed::is_positive) {
            shifted_vars.insert(cand_v.clone());
            shifts.push((idx, cand_v, cand_e, norm_op));
            if ep.degree() == 1 {
                break;
            }
        }
    }
    if shifts.is_empty() {
        return None;
    }

    let mut fwd_sub = BTreeMap::new();
    let mut back_sub = BTreeMap::new();
    let mut var_rename = BTreeMap::new();
    let mut assump_to_t = BTreeMap::new();
    for (si, (idx, sv, base_e, op)) in shifts.iter().enumerate() {
        let tv = format!("__sht{si}");
        fwd_sub.insert(
            sv.clone(),
            Expr::mk_add(base_e.clone(), Expr::Var(tv.clone())),
        );
        back_sub.insert(
            tv.clone(),
            Expr::mk_sub(Expr::Var(sv.clone()), base_e.clone()),
        );
        var_rename.insert(sv.clone(), tv.clone());
        assump_to_t.insert(*idx, (tv, *op));
    }

    let new_vars: Vec<String> = problem
        .variables
        .iter()
        .map(|v| var_rename.get(v).cloned().unwrap_or_else(|| v.clone()))
        .collect();
    let mut new_assumps = Vec::new();
    let mut orig_map: Vec<usize> = Vec::new();
    for (i, a) in problem.assumptions.iter().enumerate() {
        if let Some((tv, op)) = assump_to_t.get(&i) {
            new_assumps.push(Relation {
                lhs: Expr::Var(tv.clone()),
                op: *op,
                rhs: Expr::int(0),
            });
            orig_map.push(i);
            continue;
        }
        if let (Expr::Var(v), RelOp::Gt | RelOp::Ge, Expr::Num(r)) = (&a.lhs, a.op, &a.rhs)
            && var_rename.contains_key(v)
            && r.is_zero()
        {
            continue;
        }
        new_assumps.push(Relation {
            lhs: a.lhs.substitute(&fwd_sub),
            op: a.op,
            rhs: a.rhs.substitute(&fwd_sub),
        });
        orig_map.push(i);
    }
    let sub_prob = Problem {
        variables: new_vars,
        assumptions: new_assumps,
        goal: Relation {
            lhs: problem.goal.lhs.substitute(&fwd_sub),
            op: problem.goal.op,
            rhs: problem.goal.rhs.substitute(&fwd_sub),
        },
    };
    Some((sub_prob, back_sub, orig_map))
}

pub(crate) fn step_compose_linear_shift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if child_cert.homogenization.is_some() || !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, back_sub, orig_map) = step_build_linear_shift(problem, limits)?;
    replay_linear_shift_cert(problem, child_cert, &back_sub, &orig_map, limits)
}
