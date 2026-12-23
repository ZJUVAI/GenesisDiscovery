use super::*;

/// Pure-L0 Cyclic Telescoping Tangent Engine:
/// For homogeneous cyclic sums `sum_{i=0}^{n-1} f(v_i, v_{(i+1)%n}) >= sum_{i=0}^{n-1} h(v_i, v_{(i+1)%n})`
/// (where `h` may depend on `v_i` alone or `(v_i, v_{(i+1)%n})`, e.g., `sum a^3/b^2 >= sum a^2/b`
/// or `sum a^4/b^3 >= sum a`), discovers the exact rational telescoping slope `c` such that
/// `g(u, v) = f(u, v) - h(u, v) >= c * (u^d - v^d)`, proves this tiny 2-variable inequality
/// via pure-L0 SOS, instantiates cyclically, sums, and cancels `sum c*(v_i^d - v_{i+1}^d) == 0`
/// via `PolyIdentity`!
pub fn prove_via_cyclic_telescoping(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }
    let vars = &problem.variables;
    let n = vars.len();
    if !(3..=6).contains(&n) {
        return None;
    }

    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Flatten additions, distributing constant scalar factors `c * (A + B + ...)` -> `c*A, c*B, ...`.
    fn flatten_add_const_dist(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                flatten_add_const_dist(a, out);
                flatten_add_const_dist(b, out);
            }
            Expr::Mul(a, b) if a.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(b, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_mul((**a).clone(), t));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            Expr::Mul(a, b) if b.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(a, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_mul(t, (**b).clone()));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            Expr::Div(a, b) if b.free_vars().is_empty() => {
                let mut inner = Vec::new();
                flatten_add_const_dist(a, &mut inner);
                if inner.len() > 1 {
                    for t in inner {
                        out.push(Expr::mk_div(t, (**b).clone()));
                    }
                } else {
                    out.push(e.clone());
                }
            }
            other => out.push(other.clone()),
        }
    }

    let mut ge_terms = Vec::new();
    let mut le_terms = Vec::new();
    flatten_add_const_dist(ge_side, &mut ge_terms);
    flatten_add_const_dist(le_side, &mut le_terms);
    if ge_terms.len() != n || le_terms.len() != n {
        return None;
    }

    // Match cyclic pairs `(vars[i], vars[(i+1)%n])` to terms in `ge_terms` and `le_terms`.
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_pos = Vec::with_capacity(n);
    for v in vars {
        var_pos.push(*builder.pos_steps.get(&Poly::var(v))?);
    }

    // Build cyclic templates: try both forward `(v_i, v_{i+1})` and backward `(v_i, v_{i-1})` orderings.
    for step_dir in [1usize, n - 1] {
        let mut pair_ge: Vec<Expr> = Vec::with_capacity(n);
        let mut pair_le: Vec<Expr> = Vec::with_capacity(n);
        let mut ok_match = true;
        let mut used_ge = vec![false; n];
        let mut used_le = vec![false; n];

        for i in 0..n {
            let vi = &vars[i];
            let vj = &vars[(i + step_dir) % n];
            let mut pair_set = std::collections::BTreeSet::new();
            pair_set.insert(vi.clone());
            pair_set.insert(vj.clone());

            let found_ge = ge_terms
                .iter()
                .enumerate()
                .find(|&(idx, t)| !used_ge[idx] && t.free_vars() == pair_set);
            let Some((gi, gt)) = found_ge else {
                ok_match = false;
                break;
            };
            used_ge[gi] = true;
            pair_ge.push(gt.clone());

            let found_le = le_terms.iter().enumerate().find(|&(idx, t)| {
                if used_le[idx] {
                    return false;
                }
                let fvs = t.free_vars();
                fvs == pair_set || (fvs.len() == 1 && fvs.contains(vi))
            });
            let Some((li, lt)) = found_le else {
                ok_match = false;
                break;
            };
            used_le[li] = true;
            pair_le.push(lt.clone());
        }
        if !ok_match {
            continue;
        }

        // Verify all `n` pairs share the exact same 2-variable template `g(u, v) = ge_i - le_i`!
        let to_uv = |e: &Expr, vi: &str, vj: &str| -> Expr {
            let mut sub = BTreeMap::new();
            sub.insert(vi.to_string(), Expr::Var("u".to_string()));
            sub.insert(vj.to_string(), Expr::Var("v".to_string()));
            e.substitute(&sub)
        };
        let tmpl_ge = to_uv(&pair_ge[0], &vars[0], &vars[step_dir % n]);
        let tmpl_le = to_uv(&pair_le[0], &vars[0], &vars[step_dir % n]);
        let mut all_same = true;
        for i in 1..n {
            let vi = &vars[i];
            let vj = &vars[(i + step_dir) % n];
            if to_uv(&pair_ge[i], vi, vj) != tmpl_ge || to_uv(&pair_le[i], vi, vj) != tmpl_le {
                all_same = false;
                break;
            }
        }
        if !all_same {
            continue;
        }

        let g_expr = Expr::mk_sub(tmpl_ge, tmpl_le);
        let (gn, gd) = match Poly::rational_from_expr(&g_expr, limits) {
            Ok(p) => p,
            Err(_) => continue,
        };
        let (Some(dn), Some(dd)) = (gn.is_homogeneous(), gd.is_homogeneous()) else {
            continue;
        };
        if dn <= dd || dn - dd > 3 {
            continue;
        }
        let d_hom = dn - dd;

        // Check `g(1, 1) == 0` and estimate telescoping slope `c = (dg/du)(1, 1) / d_hom`.
        let mut env11 = BTreeMap::new();
        env11.insert("u".to_string(), BigRational::one());
        env11.insert("v".to_string(), BigRational::one());
        if g_expr.eval_rational(&env11).ok() != Some(BigRational::zero()) {
            continue;
        }

        let h = 1e-6;
        let mut ep = BTreeMap::new();
        ep.insert("u".to_string(), 1.0 + h);
        ep.insert("v".to_string(), 1.0);
        let mut em = BTreeMap::new();
        em.insert("u".to_string(), 1.0 - h);
        em.insert("v".to_string(), 1.0);
        let (Some(gp), Some(gm)) = (g_expr.eval_f64(&ep), g_expr.eval_f64(&em)) else {
            continue;
        };
        let dg_du = (gp - gm) / (2.0 * h);
        let Some(slope) = snap_rational(dg_du / (d_hom as f64), 100) else {
            continue;
        };

        // Build 2-variable problem: `u > 0, v > 0 |- g(u, v) >= slope * (u^d - v^d)`.
        let tele_uv = Expr::mk_mul(
            Expr::Num(slope.clone()),
            Expr::mk_sub(
                Expr::mk_pow(Expr::Var("u".to_string()), Expr::int(d_hom as i64)),
                Expr::mk_pow(Expr::Var("v".to_string()), Expr::int(d_hom as i64)),
            ),
        );
        let pair_prob = Problem {
            variables: vec!["u".to_string(), "v".to_string()],
            assumptions: vec![
                Relation {
                    lhs: Expr::Var("u".to_string()),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
                Relation {
                    lhs: Expr::Var("v".to_string()),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            ],
            goal: Relation {
                lhs: g_expr.clone(),
                op: RelOp::Ge,
                rhs: tele_uv.clone(),
            },
        };
        let Some(pair_cert) = prove_inequality_sos(&pair_prob, 2, 10, 2, limits) else {
            continue;
        };
        if pair_cert.homogenization.is_some()
            || !pair_cert.radical_lifts.is_empty()
            || pair_cert.case_split.is_some()
        {
            continue;
        }

        // Guard denominators of `problem.goal` and instantiate `pair_cert` cyclically!
        let mut cert_builder = CertBuilder::new(limits);
        cert_builder.seed_assumptions(problem);
        if !cert_builder.guard_all_denominators(&problem.goal.lhs)
            || !cert_builder.guard_all_denominators(&problem.goal.rhs)
        {
            continue;
        }
        let mut v_pos = Vec::with_capacity(n);
        for v in vars {
            v_pos.push(*cert_builder.pos_steps.get(&Poly::var(v))?);
        }

        let mut inst_concls = Vec::with_capacity(n);
        let mut inst_dens = Vec::with_capacity(n);
        let mut inst_den_steps = Vec::with_capacity(n);
        let mut splice_ok = true;
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub_map = BTreeMap::new();
            sub_map.insert("u".to_string(), Expr::Var(vars[i].clone()));
            sub_map.insert("v".to_string(), Expr::Var(vars[j].clone()));
            let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
            for rule in &pair_cert.steps {
                let Some(new_id) = (match rule {
                    L0Rule::Assume(0) => Some(v_pos[i]),
                    L0Rule::Assume(1) => Some(v_pos[j]),
                    L0Rule::Assume(_) => None,
                    L0Rule::ConstPos(c) => {
                        Some(cert_builder.push_step(L0Rule::ConstPos(c.clone())))
                    }
                    L0Rule::ConstZero => Some(cert_builder.push_step(L0Rule::ConstZero)),
                    L0Rule::SquareNonNeg(e) => {
                        Some(cert_builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map))))
                    }
                    L0Rule::AddNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulPos(a, b) => {
                        Some(cert_builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b])))
                    }
                    L0Rule::WeakenGtToGe(a) => {
                        Some(cert_builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])))
                    }
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => Some(
                        cert_builder.push_step(L0Rule::PolyIdentity {
                            target: target.substitute(&sub_map),
                            base: base.map(|b| step_remap[b]),
                            ideal_terms: ideal_terms
                                .iter()
                                .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                                .collect(),
                        }),
                    ),
                    L0Rule::InvertPos(a) => {
                        Some(cert_builder.push_step(L0Rule::InvertPos(step_remap[*a])))
                    }
                    L0Rule::InvertNeg(a) => {
                        Some(cert_builder.push_step(L0Rule::InvertNeg(step_remap[*a])))
                    }
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => Some(cert_builder.push_step(L0Rule::DivPosFactor {
                        product_step: step_remap[*product_step],
                        pos_factor_step: step_remap[*pos_factor_step],
                        quotient: quotient.substitute(&sub_map),
                    })),
                    L0Rule::NonNegSquareDiff {
                        lhs_nonneg,
                        rhs_nonneg,
                        sq_diff,
                    } => Some(cert_builder.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: step_remap[*lhs_nonneg],
                        rhs_nonneg: step_remap[*rhs_nonneg],
                        sq_diff: step_remap[*sq_diff],
                    })),
                    L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => None,
                }) else {
                    splice_ok = false;
                    break;
                };
                step_remap.push(new_id);
            }
            if !splice_ok {
                break;
            }
            inst_concls.push(step_remap[pair_cert.conclusion]);
            let g_sub = g_expr.substitute(&sub_map);
            let t_sub = tele_uv.substitute(&sub_map);
            let (Ok((_, dg)), Ok((_, dt))) = (
                Poly::rational_from_expr(&g_sub, limits),
                Poly::rational_from_expr(&t_sub, limits),
            ) else {
                splice_ok = false;
                break;
            };
            let Ok(dp) = dg.mul(&dt, limits) else {
                splice_ok = false;
                break;
            };
            let Some(dp_step) = cert_builder.prove_pos(&dp.to_expr()) else {
                splice_ok = false;
                break;
            };
            inst_dens.push(dp);
            inst_den_steps.push(dp_step);
        }
        if !splice_ok {
            continue;
        }

        // Cross-multiply denominators and sum!
        let mut d_all = Poly::one();
        for d in &inst_dens {
            let Ok(nd) = d_all.mul(d, limits) else {
                splice_ok = false;
                break;
            };
            d_all = nd;
        }
        if !splice_ok {
            continue;
        }
        let mut sum_step: Option<usize> = None;
        for (i, &ic) in inst_concls.iter().enumerate() {
            let mut t = ic;
            for (j, &dj_s) in inst_den_steps.iter().enumerate() {
                if i != j {
                    t = cert_builder.push_step(L0Rule::MulNonNeg(t, dj_s));
                }
            }
            sum_step = Some(match sum_step {
                None => t,
                Some(prev) => cert_builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
        let Some(acc_step) = sum_step else {
            continue;
        };

        // Match exact `target_poly` of `problem.goal` (handling any constant scaling factor `d_all / d_goal`)!
        let (Ok((gln, gld)), Ok((grn, grd))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw_diff) = gln
            .mul(&grd, limits)
            .and_then(|a| grn.mul(&gld, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let target_poly = match problem.goal.op {
            RelOp::Ge => raw_diff,
            RelOp::Le => raw_diff.neg(),
            _ => continue,
        };
        let Ok(d_goal) = gld.mul(&grd, limits) else {
            continue;
        };
        let concl = if d_all == d_goal {
            cert_builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(acc_step),
                ideal_terms: vec![],
            })
        } else if let (Some((m1, c1)), Some((m2, c2))) =
            (d_all.terms().iter().next(), d_goal.terms().iter().next())
            && m1 == m2
            && !c2.is_zero()
            && (c1 / c2).is_positive()
            && d_goal.scale(&(c1 / c2)) == d_all
        {
            let inv_ratio = c2 / c1;
            let c_pos = cert_builder.push_step(L0Rule::ConstPos(inv_ratio));
            let scaled = cert_builder.push_step(L0Rule::MulNonNeg(c_pos, acc_step));
            cert_builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(scaled),
                ideal_terms: vec![],
            })
        } else {
            continue;
        };
        let cert = cert_builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
