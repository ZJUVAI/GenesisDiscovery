//! Substitution and inverse transport of L0 certificates.
use super::Reduction;
use crate::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse};
use num_rational::BigRational;
use num_traits::{One, Zero};
use proof::relocate::remap_rule;
use std::collections::{BTreeMap, BTreeSet};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift};

fn subst_rel(r: &Relation, map: &BTreeMap<String, Expr>) -> Relation {
    Relation {
        lhs: r.lhs.substitute(map),
        op: r.op,
        rhs: r.rhs.substitute(map),
    }
}

pub(super) fn subst_rule(rule: &L0Rule, map: &BTreeMap<String, Expr>) -> L0Rule {
    match rule {
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.substitute(map)),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.substitute(map),
            base: *base,
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, idx)| (h.substitute(map), *idx))
                .collect(),
        },
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: *product_step,
            pos_factor_step: *pos_factor_step,
            quotient: quotient.substitute(map),
        },
        other => other.clone(),
    }
}

fn subst_cert_exprs(cert: &ProofCert, map: &BTreeMap<String, Expr>) -> ProofCert {
    ProofCert {
        radical_lifts: cert
            .radical_lifts
            .iter()
            .map(|rl| RadicalLift {
                var: rl.var.clone(),
                radicand: rl.radicand.substitute(map),
                nonneg_step: rl.nonneg_step,
                degree: rl.degree,
            })
            .collect(),
        homogenization: cert
            .homogenization
            .as_ref()
            .map(|h| verify::Homogenization {
                scale_sum: h.scale_sum.substitute(map),
                pos_sum_step: h.pos_sum_step,
                check_origin: h.check_origin,
            }),
        case_split: cert.case_split.as_ref().map(|cs| {
            Box::new(CaseSplitCert {
                split_expr: cs.split_expr.substitute(map),
                nonneg_branch: Box::new(subst_cert_exprs(&cs.nonneg_branch, map)),
                nonpos_branch: Box::new(subst_cert_exprs(&cs.nonpos_branch, map)),
            })
        }),
        steps: cert.steps.iter().map(|s| subst_rule(s, map)).collect(),
        denom_guards: cert
            .denom_guards
            .iter()
            .map(|(e, idx)| (e.substitute(map), *idx))
            .collect(),
        conclusion: cert.conclusion,
    }
}

#[derive(Clone, Copy)]
enum RaviAssumpMap {
    Direct(usize),
    Halved(usize, bool), // (orig_idx, is_strict): `rx > 0` from `(b + c - a) > 0` via `* (1/2)`
}

fn build_ravi_subgoal(
    problem: &Problem,
    limits: PolyLimits,
) -> Result<(Problem, Vec<RaviAssumpMap>), String> {
    if problem.variables.len() != 3 {
        return Err("ravi substitution requires exactly 3 variables".to_string());
    }
    let (va, vb, vc) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let new_vars = vec!["rx".to_string(), "ry".to_string(), "rz".to_string()];
    let mut fwd = BTreeMap::new();
    fwd.insert(va.clone(), Expr::mk_add(Expr::var("ry"), Expr::var("rz")));
    fwd.insert(vb.clone(), Expr::mk_add(Expr::var("rz"), Expr::var("rx")));
    fwd.insert(vc.clone(), Expr::mk_add(Expr::var("rx"), Expr::var("ry")));

    let two = BigRational::from_integer(2.into());
    let mut new_assums = Vec::with_capacity(problem.assumptions.len());
    let mut maps = Vec::with_capacity(problem.assumptions.len());
    for (orig_i, r) in problem.assumptions.iter().enumerate() {
        let sr = subst_rel(r, &fwd);
        // Normalize `2*rx > 0` / `2*ry > 0` / `2*rz > 0` (from `b + c > a`, etc.) to clean `rx > 0`!
        let mut normalized = None;
        if sr.lhs.denominators().is_empty()
            && sr.rhs.denominators().is_empty()
            && !sr.lhs.has_radicals()
            && !sr.rhs.has_radicals()
            && matches!(sr.op, RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le)
            && let (Ok(lp), Ok(rp)) = (
                Poly::from_expr(&sr.lhs, limits),
                Poly::from_expr(&sr.rhs, limits),
            )
            && let Ok(raw_diff) = lp.sub(&rp, limits)
        {
            let (diff, is_strict) = match sr.op {
                RelOp::Gt => (raw_diff, true),
                RelOp::Ge => (raw_diff, false),
                RelOp::Lt => (raw_diff.neg(), true),
                RelOp::Le => (raw_diff.neg(), false),
                _ => unreachable!(),
            };
            for rv in &new_vars {
                if diff == Poly::var(rv).scale(&two) {
                    normalized = Some((
                        Relation {
                            lhs: Expr::var(rv),
                            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                            rhs: Expr::int(0),
                        },
                        RaviAssumpMap::Halved(orig_i, is_strict),
                    ));
                    break;
                }
            }
        }
        if let Some((clean_rel, m)) = normalized {
            new_assums.push(clean_rel);
            maps.push(m);
        } else {
            new_assums.push(sr);
            maps.push(RaviAssumpMap::Direct(orig_i));
        }
    }

    Ok((
        Problem {
            variables: new_vars,
            assumptions: new_assums,
            goal: subst_rel(&problem.goal, &fwd),
        },
        maps,
    ))
}

/// Pure-L0 Ravi substitution tactic for `BaselineStrategy`.
/// Triggers only on 3-variable problems with at least two triangle inequalities
/// (`a+b > c` or `>=`), converts the child certificate back onto original variables
/// via `replay_ravi_cert`, and independently verifies against `problem`.
pub(crate) fn prove_via_ravi_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || problem.variables == ["rx", "ry", "rz"] {
        return None;
    }
    let (child, maps) = build_ravi_subgoal(problem, limits).ok()?;
    let halved = maps
        .iter()
        .filter(|m| matches!(m, RaviAssumpMap::Halved(..)))
        .count();
    if halved < 2 {
        return None;
    }
    let SolveOutcome::Proved(child_cert) = strategy.solve(&child, config) else {
        return None;
    };
    let inv = ravi_inverse(problem);
    let cert = replay_ravi_cert(problem, &child_cert, &inv, &maps);
    problem.check_proof(&cert, limits).ok()?;
    Some(cert)
}

fn ravi_inverse(problem: &Problem) -> BTreeMap<String, Expr> {
    let v = &problem.variables;
    ["rx", "ry", "rz"]
        .into_iter()
        .enumerate()
        .map(|(i, name)| {
            let axis = |j: usize| Expr::var(&v[j % 3]);
            let diff = Expr::mk_sub(Expr::mk_add(axis(i + 1), axis(i + 2)), axis(i));
            (
                name.into(),
                Expr::mk_mul(Expr::Num(BigRational::new(1.into(), 2.into())), diff),
            )
        })
        .collect()
}

fn replay_ravi_cert(
    problem: &Problem,
    child: &ProofCert,
    inv: &BTreeMap<String, Expr>,
    maps: &[RaviAssumpMap],
) -> ProofCert {
    if let Some(cs) = &child.case_split {
        let mut nn_maps = maps.to_vec();
        let next_orig = problem.assumptions.len()
            + maps
                .iter()
                .filter(
                    |m| matches!(m, RaviAssumpMap::Direct(i) if *i >= problem.assumptions.len()),
                )
                .count();
        nn_maps.push(RaviAssumpMap::Direct(next_orig));
        return ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.substitute(inv),
                nonneg_branch: Box::new(replay_ravi_cert(
                    problem,
                    &cs.nonneg_branch,
                    inv,
                    &nn_maps,
                )),
                nonpos_branch: Box::new(replay_ravi_cert(
                    problem,
                    &cs.nonpos_branch,
                    inv,
                    &nn_maps,
                )),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
    }

    let half = BigRational::new(1.into(), 2.into());
    let mut steps: Vec<L0Rule> = Vec::with_capacity(child.steps.len() + 4);
    let mut remap: Vec<usize> = Vec::with_capacity(child.steps.len());

    for s in &child.steps {
        let new_idx = match s {
            L0Rule::Assume(j) => match maps.get(*j).copied() {
                Some(RaviAssumpMap::Halved(orig_i, is_strict)) => {
                    let s_orig = steps.len();
                    steps.push(L0Rule::Assume(orig_i));
                    let s_half = steps.len();
                    steps.push(L0Rule::ConstPos(half.clone()));
                    let s_prod = steps.len();
                    if is_strict {
                        steps.push(L0Rule::MulPos(s_half, s_orig));
                    } else {
                        steps.push(L0Rule::MulNonNeg(s_half, s_orig));
                    }
                    s_prod
                }
                Some(RaviAssumpMap::Direct(orig_i)) => {
                    let idx = steps.len();
                    steps.push(L0Rule::Assume(orig_i));
                    idx
                }
                None => {
                    let idx = steps.len();
                    steps.push(L0Rule::Assume(*j));
                    idx
                }
            },
            other => {
                let sub_s = subst_rule(other, inv);
                let mapped_s = remap_rule(&sub_s, &remap);
                let idx = steps.len();
                steps.push(mapped_s);
                idx
            }
        };
        remap.push(new_idx);
    }

    ProofCert {
        radical_lifts: child
            .radical_lifts
            .iter()
            .map(|rl| RadicalLift {
                var: rl.var.clone(),
                radicand: rl.radicand.substitute(inv),
                nonneg_step: remap[rl.nonneg_step],
                degree: rl.degree,
            })
            .collect(),
        homogenization: child
            .homogenization
            .as_ref()
            .map(|h| verify::Homogenization {
                scale_sum: h.scale_sum.substitute(inv),
                pos_sum_step: h.pos_sum_step.map(|ps| remap[ps]),
                check_origin: h.check_origin,
            }),
        case_split: None,
        steps,
        denom_guards: child
            .denom_guards
            .iter()
            .map(|(e, gs)| (e.substitute(inv), remap[*gs]))
            .collect(),
        conclusion: remap[child.conclusion],
    }
}

pub(super) fn plan<'a>(
    p: &'a Problem,
    kind: &str,
    order: Option<&[String]>,
    scales: Option<&BTreeMap<String, String>>,
    limits: PolyLimits,
) -> Result<Reduction<'a>, String> {
    let err = || format!("{kind} substitution not applicable");
    Ok(match kind {
        "ravi" => {
            let (child, maps) = build_ravi_subgoal(p, limits)?;
            let inv = ravi_inverse(p);
            Reduction::unary(p, child, move |c, _| {
                Some(replay_ravi_cert(p, c, &inv, &maps))
            })
        }
        "rescale" => {
            let scales = scales.ok_or("rescale requires a scales map")?;
            let mut fwd = BTreeMap::new();
            let mut inv = BTreeMap::new();
            for v in &p.variables {
                if let Some(s) = scales.get(v) {
                    let c = parse(s)
                        .map_err(|e| e.to_string())?
                        .eval_rational(&BTreeMap::new())
                        .ok()
                        .filter(|q| q > &BigRational::zero())
                        .ok_or("rescale factors must be positive rationals")?;
                    fwd.insert(v.clone(), Expr::mk_mul(Expr::Num(c.clone()), Expr::var(v)));
                    inv.insert(v.clone(), Expr::mk_mul(Expr::Num(c.recip()), Expr::var(v)));
                }
            }
            if fwd.is_empty() {
                return Err("rescale matched no problem variables".into());
            }
            let child = Problem {
                variables: p.variables.clone(),
                assumptions: p.assumptions.iter().map(|r| subst_rel(r, &fwd)).collect(),
                goal: subst_rel(&p.goal, &fwd),
            };
            Reduction::unary(p, child, move |c, _| Some(subst_cert_exprs(c, &inv)))
        }
        "buffalo" => {
            let ord = order.unwrap_or(&p.variables);
            let vars = p.variables.iter().collect::<BTreeSet<_>>();
            if ord.len() < 2
                || ord.len() != p.variables.len()
                || vars.len() != ord.len()
                || ord.iter().collect::<BTreeSet<_>>() != vars
            {
                return Err("buffalo requires a permutation of all problem variables".into());
            }
            let mut fwd = BTreeMap::new();
            let mut inv = BTreeMap::new();
            let mut variables = Vec::new();
            let mut running = None;
            for (i, v) in ord.iter().rev().enumerate() {
                let b = format!("b{i}");
                let term = Expr::var(&b);
                let sum = running.map_or_else(|| term.clone(), |s| Expr::mk_add(s, term.clone()));
                running = Some(sum.clone());
                variables.push(b.clone());
                fwd.insert(v.clone(), sum);
                inv.insert(
                    b,
                    if i == 0 {
                        Expr::var(v)
                    } else {
                        Expr::mk_sub(Expr::var(v), Expr::var(&ord[ord.len() - i]))
                    },
                );
            }
            let assumptions = p
                .assumptions
                .iter()
                .map(|r| {
                    let sr = subst_rel(r, &fwd);
                    let (d, op) = super::canonical_diff(&sr);
                    if matches!(op, RelOp::Ge | RelOp::Gt)
                        && d.denominators().is_empty()
                        && !d.has_radicals()
                        && let Ok(poly) = Poly::from_expr(&d, limits)
                        && poly.num_terms() == 1
                        && poly
                            .terms()
                            .iter()
                            .next()
                            .is_some_and(|(m, c)| m.degree() == 1 && c.is_one())
                    {
                        return Relation {
                            lhs: poly.to_expr(),
                            op,
                            rhs: Expr::int(0),
                        };
                    }
                    sr
                })
                .collect();
            let child = Problem {
                variables,
                assumptions,
                goal: subst_rel(&p.goal, &fwd),
            };
            Reduction::unary(p, child, move |c, _| Some(subst_cert_exprs(c, &inv)))
        }
        "sqrt_var" => Reduction::unary(
            p,
            crate::multistep::step_build_sqrt_var(p, limits)
                .ok_or_else(err)?
                .0,
            move |c, l| crate::multistep::step_compose_sqrt_var(p, c, l),
        ),
        "cbrt_var" => Reduction::unary(
            p,
            crate::multistep::step_build_cbrt_var(p, limits)
                .ok_or_else(err)?
                .0,
            move |c, l| crate::multistep::step_compose_cbrt_var(p, c, l),
        ),
        "even_power" => Reduction::unary(
            p,
            crate::subst::step_build_even_power(p, limits)
                .ok_or_else(err)?
                .0,
            move |c, l| crate::subst::step_compose_even_power(p, c, l),
        ),
        "prod_one_param" | "prod_one_poly" => {
            let poly = kind == "prod_one_poly";
            Reduction::unary(
                p,
                crate::subst::step_build_prod_one(p, poly, limits)
                    .ok_or_else(err)?
                    .0,
                move |c, l| crate::subst::step_compose_prod_one(p, poly, c, l),
            )
        }
        "recip" => Reduction::unary(
            p,
            crate::multistep::step_build_recip(p, limits)
                .ok_or_else(err)?
                .0,
            move |c, l| crate::multistep::step_compose_recip(p, c, l),
        ),
        "linear_shift" => Reduction::unary(
            p,
            crate::multistep::step_build_linear_shift(p, limits)
                .ok_or_else(err)?
                .0,
            move |c, l| crate::multistep::step_compose_linear_shift(p, c, l),
        ),
        _ => return Err(format!("unsupported substitute kind `{kind}`")),
    })
}
