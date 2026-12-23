//! Compose L0 transitivity and cut proofs. Preserve local indices under splits.
use super::{canonical_diff, substitution::subst_rule};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use proof::{CertBuilder, relocate::shift_with_roots};
use std::collections::BTreeMap;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Pure-L0 transitivity composition: `cert1` proves `L - M >= 0` (or `> 0`) and
/// `cert2` proves `M - R >= 0` (or `> 0`) => `AddNonNeg` + `PolyIdentity` proves `L - R >= 0`.
/// Recursively distributes over `case_split` in either child certificate.
pub(super) fn compose_bridge_certs(
    problem: &Problem,
    middle: &Expr,
    c1: &ProofCert,
    c2: &ProofCert,
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    if let Some(cs1) = &c1.case_split {
        let nb = compose_bridge_certs(problem, middle, &cs1.nonneg_branch, c2, limits)?;
        let pb = compose_bridge_certs(problem, middle, &cs1.nonpos_branch, c2, limits)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs1.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if let Some(cs2) = &c2.case_split {
        let nb = compose_bridge_certs(problem, middle, c1, &cs2.nonneg_branch, limits)?;
        let pb = compose_bridge_certs(problem, middle, c1, &cs2.nonpos_branch, limits)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs2.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if c1.homogenization != c2.homogenization {
        return Err(
            "InsertBridge compose requires matching homogenization across both branches"
                .to_string(),
        );
    }
    let step_off = c1.steps.len();
    let rad_off = c1.radical_lifts.len();

    let mut rad_rename = BTreeMap::new();
    let mut radical_lifts = c1.radical_lifts.clone();
    for (idx, rl) in c2.radical_lifts.iter().enumerate() {
        let new_name = format!("__br2_{idx}_{}", rl.var);
        rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
        radical_lifts.push(RadicalLift {
            var: new_name,
            radicand: rl.radicand.substitute(&rad_rename),
            nonneg_step: rl.nonneg_step + step_off,
            degree: rl.degree,
        });
    }

    let mut steps = c1.steps.clone();
    for s in &c2.steps {
        let renamed = if rad_rename.is_empty() {
            s.clone()
        } else {
            subst_rule(s, &rad_rename)
        };
        steps.push(shift_with_roots(&renamed, step_off, rad_off));
    }

    let conc1 = c1.conclusion;
    let conc2 = c2.conclusion + step_off;

    // Cross-multiply by cleared denominators if `c1` (`L - M`) or `c2` (`M - R`) has denominators!

    let mut gm = middle.clone();
    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for rl in &radical_lifts {
        gm = gm.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        gl = gl.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        gr = gr.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    let goal_op = problem.goal.op;

    let mut denom_guards = c1.denom_guards.clone();
    for (e, g) in &c2.denom_guards {
        let renamed_e = if rad_rename.is_empty() {
            e.clone()
        } else {
            e.substitute(&rad_rename)
        };
        denom_guards.push((renamed_e, g + step_off));
    }

    // Standard polynomial/rational bridge composition:
    let (goal_diff, norm_op) = canonical_diff(&Relation {
        lhs: gl.clone(),
        op: goal_op,
        rhs: gr.clone(),
    });

    // Check if `(gl - gr)` is polynomial (standard case) vs rational (`nl*dr - nr*dl`):
    let conclusion = if gl.denominators().is_empty()
        && gr.denominators().is_empty()
        && c1.denom_guards.is_empty()
        && c2.denom_guards.is_empty()
    {
        if norm_op == RelOp::Eq {
            let target_idx = steps.len();
            steps.push(L0Rule::PolyIdentity {
                target: goal_diff,
                base: None,
                ideal_terms: vec![(Expr::int(1), conc1), (Expr::int(1), conc2)],
            });
            target_idx
        } else {
            let sum_idx = steps.len();
            steps.push(L0Rule::AddNonNeg(conc1, conc2));
            let target_idx = steps.len();
            steps.push(L0Rule::PolyIdentity {
                target: goal_diff,
                base: Some(sum_idx),
                ideal_terms: vec![],
            });
            target_idx
        }
    } else {
        // Rational bridge composition (`c1` proves `nl*dm - nm*dl >= 0`, `c2` proves `nm*dr - nr*dm >= 0`):
        // `(nl*dm - nm*dl)*dr + (nm*dr - nr*dm)*dl == dm * (nl*dr - nr*dl)`!
        let (nl, dl) =
            Poly::rational_from_expr(&gl, limits).map_err(|e| format!("bridge gl: {e}"))?;
        let (nr, dr) =
            Poly::rational_from_expr(&gr, limits).map_err(|e| format!("bridge gr: {e}"))?;
        let raw_t = nl
            .mul(&dr, limits)
            .and_then(|x| nr.mul(&dl, limits).and_then(|y| x.sub(&y, limits)))
            .map_err(|e| format!("bridge target: {e}"))?;
        let target_poly = match goal_op {
            RelOp::Ge | RelOp::Gt | RelOp::Eq => raw_t,
            RelOp::Le | RelOp::Lt => raw_t.neg(),
            RelOp::Ne => return Err("bridge Ne unsupported".to_string()),
        };

        // First try the identity without scaling the child proofs.
        let try_direct = {
            let mut s_try = steps.clone();
            let sum_idx = s_try.len();
            s_try.push(L0Rule::AddNonNeg(conc1, conc2));
            let tidx = s_try.len();
            s_try.push(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(sum_idx),
                ideal_terms: vec![],
            });
            let cand = ProofCert {
                radical_lifts: radical_lifts.clone(),
                homogenization: c1.homogenization.clone(),
                case_split: None,
                steps: s_try,
                denom_guards: denom_guards.clone(),
                conclusion: tidx,
            };
            if verify_proof(problem, &cand, limits).is_ok() {
                Some((cand.steps, tidx))
            } else {
                None
            }
        };
        if let Some((s_ok, tidx)) = try_direct {
            steps = s_ok;
            tidx
        } else {
            let mut cb = CertBuilder::new(limits);
            cb.seed_assumptions(problem);
            let dl_pos = if dl == Poly::one() {
                None
            } else {
                cb.prove_pos(&dl.to_expr())
            };
            let dr_pos = if dr == Poly::one() {
                None
            } else {
                cb.prove_pos(&dr.to_expr())
            };
            let cb_off = steps.len();
            let cb_rad_off = radical_lifts.len();
            for s in &cb.steps {
                steps.push(shift_with_roots(s, cb_off, cb_rad_off));
            }
            let s1_scaled = match dr_pos {
                Some(p) => {
                    let idx = steps.len();
                    steps.push(L0Rule::MulNonNeg(conc1, p + cb_off));
                    idx
                }
                None => conc1,
            };
            let s2_scaled = match dl_pos {
                Some(p) => {
                    let idx = steps.len();
                    steps.push(L0Rule::MulNonNeg(conc2, p + cb_off));
                    idx
                }
                None => conc2,
            };
            let sum_idx = steps.len();
            steps.push(L0Rule::AddNonNeg(s1_scaled, s2_scaled));

            // The middle expression fixes the remaining factor. Enumerating
            // subsets of unrelated denominator guards grows exponentially.
            let mut dm_cands = vec![Poly::one()];
            if let Ok((_, dm)) = Poly::rational_from_expr(&gm, limits)
                && dm != Poly::one()
            {
                dm_cands.push(dm)
            }
            let mut found_concl = None;
            for dm in dm_cands {
                let mut cb2 = CertBuilder::new(limits);
                cb2.seed_assumptions(problem);
                let dm_pos_opt = if dm == Poly::one() {
                    None
                } else {
                    cb2.prove_pos(&dm.to_expr())
                };
                if dm != Poly::one() && dm_pos_opt.is_none() {
                    continue;
                }
                let Ok(prod_t) = dm.mul(&target_poly, limits) else {
                    continue;
                };
                let mut s_try = steps.clone();
                let pid = s_try.len();
                s_try.push(L0Rule::PolyIdentity {
                    target: prod_t.to_expr(),
                    base: Some(sum_idx),
                    ideal_terms: vec![],
                });
                let tidx = if let Some(dmp) = dm_pos_opt {
                    let off2 = s_try.len();
                    for s in &cb2.steps {
                        s_try.push(shift_with_roots(s, off2, radical_lifts.len()));
                    }
                    let d_idx = s_try.len();
                    s_try.push(L0Rule::DivPosFactor {
                        product_step: pid,
                        pos_factor_step: dmp + off2,
                        quotient: target_poly.to_expr(),
                    });
                    d_idx
                } else {
                    pid
                };
                let cand = ProofCert {
                    radical_lifts: radical_lifts.clone(),
                    homogenization: c1.homogenization.clone(),
                    case_split: None,
                    steps: s_try,
                    denom_guards: denom_guards.clone(),
                    conclusion: tidx,
                };
                if verify_proof(problem, &cand, limits).is_ok() {
                    steps = cand.steps;
                    found_concl = Some(tidx);
                    break;
                }
            }
            found_concl.ok_or_else(|| "rational bridge L0 composition failed".to_string())?
        }
    };

    Ok(ProofCert {
        radical_lifts,
        homogenization: c1.homogenization.clone(),
        case_split: None,
        steps,
        denom_guards,
        conclusion,
    })
}

fn cert_uses_assume(cert: &ProofCert, idx: usize) -> bool {
    if let Some(cs) = &cert.case_split {
        return cert_uses_assume(&cs.nonneg_branch, idx)
            || cert_uses_assume(&cs.nonpos_branch, idx);
    }
    cert.steps
        .iter()
        .any(|s| matches!(s, L0Rule::Assume(i) if *i == idx))
}

fn remap_assumptions(cert: &ProofCert, map: impl Fn(usize) -> usize + Copy) -> ProofCert {
    fn visit(c: &mut ProofCert, map: impl Fn(usize) -> usize + Copy) {
        if let Some(cs) = &mut c.case_split {
            visit(&mut cs.nonneg_branch, map);
            visit(&mut cs.nonpos_branch, map);
        }
        for step in &mut c.steps {
            if let L0Rule::Assume(i) = step {
                *i = map(*i);
            }
        }
    }
    let mut out = cert.clone();
    visit(&mut out, map);
    out
}

/// Pure-L0 Cut rule composition: inline `c1` (proving `lemma` from `problem.assumptions`)
/// into `c2` (proving `problem.goal` from `problem.assumptions + [lemma]`).
pub(super) fn compose_cut_certs(
    problem: &Problem,
    lemma: &Relation,
    c1: &ProofCert,
    c2: &ProofCert,
) -> Result<ProofCert, String> {
    let lemma_assume_idx = problem.assumptions.len();
    if !cert_uses_assume(c2, lemma_assume_idx) {
        return Ok(remap_assumptions(c2, |i| {
            i - usize::from(i > lemma_assume_idx)
        }));
    }
    // Distribute over `c1.case_split` cleanly!
    if let Some(cs1) = &c1.case_split {
        let c2_shifted = remap_assumptions(c2, |i| i + usize::from(i >= lemma_assume_idx));
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs1.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nb = compose_cut_certs(&nn_prob, lemma, &cs1.nonneg_branch, &c2_shifted)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs1.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let pb = compose_cut_certs(&np_prob, lemma, &cs1.nonpos_branch, &c2_shifted)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs1.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if c1.homogenization.is_some() {
        return Err("AddLemma compose requires non-homogenized lemma cert".to_string());
    }
    if c2.homogenization.is_some() {
        return Err("AddLemma compose does not inline into homogenized cert".to_string());
    }
    let (lemma_diff, _) = canonical_diff(lemma);

    fn inline_into(
        c1: &ProofCert,
        lemma_assume_idx: usize,
        lemma_diff: &Expr,
        c2: &ProofCert,
    ) -> ProofCert {
        if let Some(cs) = &c2.case_split {
            return ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(CaseSplitCert {
                    split_expr: cs.split_expr.clone(),
                    nonneg_branch: Box::new(inline_into(
                        c1,
                        lemma_assume_idx,
                        lemma_diff,
                        &cs.nonneg_branch,
                    )),
                    nonpos_branch: Box::new(inline_into(
                        c1,
                        lemma_assume_idx,
                        lemma_diff,
                        &cs.nonpos_branch,
                    )),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
        }

        let step_off = c1.steps.len();
        let rad_off = c1.radical_lifts.len();

        let mut rad_rename = BTreeMap::new();
        let mut radical_lifts = c1.radical_lifts.clone();
        for (idx, rl) in c2.radical_lifts.iter().enumerate() {
            let new_name = format!("__cut2_{idx}_{}", rl.var);
            rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
            radical_lifts.push(RadicalLift {
                var: new_name,
                radicand: rl.radicand.substitute(&rad_rename),
                nonneg_step: rl.nonneg_step + step_off,
                degree: rl.degree,
            });
        }

        let mut steps = c1.steps.clone();
        let lemma_step = c1.conclusion;
        // Note: if `lemma` has denominators (e.g. `1/a + 1/b >= 4/(a+b)`), `c1` proved the cleared
        // numerator `lemma_poly`, which matches `CertBuilder::seed_assumptions`'s rational pass or
        // direct polynomial `lemma_diff` when `lemma` is polynomial!
        let limits = PolyLimits::default();
        let cleared_lemma_target = if lemma_diff.denominators().is_empty() {
            lemma_diff.clone()
        } else if let Ok((ln, ld)) = Poly::rational_from_expr(lemma_diff, limits)
            && ld != Poly::one()
        {
            ln.to_expr()
        } else {
            lemma_diff.clone()
        };

        for s in &c2.steps {
            let mapped = match s {
                L0Rule::Assume(i) if *i == lemma_assume_idx => L0Rule::PolyIdentity {
                    target: cleared_lemma_target.clone(),
                    base: Some(lemma_step),
                    ideal_terms: vec![],
                },
                L0Rule::Assume(i) if *i > lemma_assume_idx => L0Rule::Assume(i - 1),
                other => {
                    let renamed = if rad_rename.is_empty() {
                        other.clone()
                    } else {
                        subst_rule(other, &rad_rename)
                    };
                    shift_with_roots(&renamed, step_off, rad_off)
                }
            };
            steps.push(mapped);
        }

        let mut denom_guards = c1.denom_guards.clone();
        for (e, g) in &c2.denom_guards {
            let renamed_e = if rad_rename.is_empty() {
                e.clone()
            } else {
                e.substitute(&rad_rename)
            };
            denom_guards.push((renamed_e, g + step_off));
        }

        ProofCert {
            radical_lifts,
            homogenization: None,
            case_split: None,
            steps,
            denom_guards,
            conclusion: c2.conclusion + step_off,
        }
    }

    Ok(inline_into(c1, lemma_assume_idx, &lemma_diff, c2))
}
