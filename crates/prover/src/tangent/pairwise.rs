use super::*;

/// Pure-L0 4-variable `a*b*c*d = 1` Pairwise Product Collapse:
/// For `a, b, c, d > 0`, `a*b*c*d = 1`, and `f(a) + f(b) + f(c) + f(d) >= C` (or `<= C`),
/// proves the 2-var lemma `f(u) + f(v) >= C / (1 + u*v)` (since `C/(1+a*b) + C/(1+c*d) == C`
/// identically modulo `a*b*c*d - 1 = 0`!), instantiates on `(a, b)` and `(c, d)`, and sums in pure L0!
/// Solves e.g. `1/(1+a)^2 + 1/(1+b)^2 + 1/(1+c)^2 + 1/(1+d)^2 >= 1` (`abcd = 1`).
pub fn prove_via_abcd_pairwise_collapse(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) || problem.variables.len() != 4 {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let vars = &problem.variables;
    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    for v in vars {
        base_b.pos_steps.get(&Poly::var(v))?;
    }
    let mut prod_p = Poly::one();
    for v in vars {
        prod_p = prod_p.mul(&Poly::var(v), limits).ok()?;
    }
    let eq_p_pos = prod_p.sub(&Poly::one(), limits).ok()?;
    let eq_p_neg = Poly::one().sub(&prod_p, limits).ok()?;
    let (eq_step, eq_sign) = if let Some(&s) = base_b.eq_steps.get(&eq_p_pos) {
        (s, BigRational::one())
    } else if let Some(&s) = base_b.eq_steps.get(&eq_p_neg) {
        (s, -BigRational::one())
    } else {
        return None;
    };

    let (sum_expr, const_val, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => {
            let c = Poly::from_expr(&problem.goal.rhs, limits)
                .ok()?
                .as_constant()?;
            (&problem.goal.lhs, c, true)
        }
        RelOp::Le => {
            let c = Poly::from_expr(&problem.goal.rhs, limits)
                .ok()?
                .as_constant()?;
            (&problem.goal.lhs, c, false)
        }
        _ => return None,
    };
    let mut terms = Vec::new();
    flatten_add(sum_expr, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    // Check that all 4 terms are `f(a), f(b), f(c), f(d)` for the same 1-var rational function `f(t)`!
    let mut by_var: Vec<Option<Expr>> = vec![None; 4];
    for t in &terms {
        let fvs = t.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.iter().next()?;
        let idx = vars.iter().position(|x| x == v)?;
        if by_var[idx].is_some() {
            return None;
        }
        by_var[idx] = Some(t.clone());
    }
    let f_t = by_var[0].as_ref()?.substitute(
        &[(vars[0].clone(), Expr::Var("__pt".to_string()))]
            .into_iter()
            .collect(),
    );
    let (fn_t, fd_t) = Poly::rational_from_expr(&f_t, limits).ok()?;
    for i in 1..4 {
        let exp_i = f_t.substitute(
            &[("__pt".to_string(), Expr::Var(vars[i].clone()))]
                .into_iter()
                .collect(),
        );
        let (en, ed) = Poly::rational_from_expr(&exp_i, limits).ok()?;
        let (an, ad) = Poly::rational_from_expr(by_var[i].as_ref()?, limits).ok()?;
        if an.mul(&ed, limits).ok()? != en.mul(&ad, limits).ok()? {
            return None;
        }
    }
    let _ = fn_t;

    // 2-var lemma: `f(__pu) + f(__pv) >= C / (1 + __pu * __pv)` (or `<=`)!
    let fu = f_t.substitute(
        &[("__pt".to_string(), Expr::Var("__pu".to_string()))]
            .into_iter()
            .collect(),
    );
    let fv = f_t.substitute(
        &[("__pt".to_string(), Expr::Var("__pv".to_string()))]
            .into_iter()
            .collect(),
    );
    let g_uv = Expr::mk_div(
        Expr::Num(const_val.clone()),
        Expr::mk_add(
            Expr::int(1),
            Expr::mk_mul(Expr::Var("__pu".to_string()), Expr::Var("__pv".to_string())),
        ),
    );
    let pair_prob = Problem {
        variables: vec!["__pu".to_string(), "__pv".to_string()],
        assumptions: vec![
            Relation {
                lhs: Expr::Var("__pu".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
            Relation {
                lhs: Expr::Var("__pv".to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
        ],
        goal: Relation {
            lhs: Expr::mk_add(fu, fv),
            op: if is_ge_sum { RelOp::Ge } else { RelOp::Le },
            rhs: g_uv,
        },
    };
    let pair_cert_opt = prove_inequality_sos(&pair_prob, 2, 8, 2, limits);
    let (pair_cert, use_uv_assump) = if let Some(c) = pair_cert_opt {
        (c, false)
    } else {
        // Fallback on the cleared polynomial with single product assumption `__pu * __pv > 0`
        // (eliminates zero-weight `u, v` blocks and avoids unguarded `1 + u` denominators!).
        let (pnl, pdl) = Poly::rational_from_expr(&pair_prob.goal.lhs, limits).ok()?;
        let (pnr, pdr) = Poly::rational_from_expr(&pair_prob.goal.rhs, limits).ok()?;
        let praw = pnl
            .mul(&pdr, limits)
            .ok()?
            .sub(&pnr.mul(&pdl, limits).ok()?, limits)
            .ok()?;
        let ptarget = if is_ge_sum { praw } else { praw.neg() };
        let uv_prob = Problem {
            variables: vec!["__pu".to_string(), "__pv".to_string()],
            assumptions: vec![Relation {
                lhs: Expr::mk_mul(Expr::Var("__pu".to_string()), Expr::Var("__pv".to_string())),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            }],
            goal: Relation {
                lhs: ptarget.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        (prove_inequality_sos(&uv_prob, 0, 8, 2, limits)?, true)
    };
    if pair_cert.homogenization.is_some()
        || !pair_cert.radical_lifts.is_empty()
        || pair_cert.case_split.is_some()
    {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let v_pos: Vec<usize> = vars
        .iter()
        .map(|v| builder.pos_steps.get(&Poly::var(v)).copied())
        .collect::<Option<Vec<_>>>()?;

    let splice_pair = |i: usize, j: usize, b: &mut CertBuilder| -> Option<usize> {
        let mut sub_map = BTreeMap::new();
        sub_map.insert("__pu".to_string(), Expr::Var(vars[i].clone()));
        sub_map.insert("__pv".to_string(), Expr::Var(vars[j].clone()));
        let uv_pos = if use_uv_assump {
            Some(b.push_step(L0Rule::MulPos(v_pos[i], v_pos[j])))
        } else {
            None
        };
        let mut remap = Vec::with_capacity(pair_cert.steps.len());
        for rule in &pair_cert.steps {
            let nid = match rule {
                L0Rule::Assume(0) => {
                    if let Some(uv) = uv_pos {
                        uv
                    } else {
                        v_pos[i]
                    }
                }
                L0Rule::Assume(1) => v_pos[j],
                L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    b.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(x, y) => b.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
                L0Rule::MulNonNeg(x, y) => b.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
                L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => b.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|bs| remap[bs]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => b.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        Some(remap[pair_cert.conclusion])
    };

    let s_ab = splice_pair(0, 1, &mut builder)?;
    let s_cd = splice_pair(2, 3, &mut builder)?;
    let d_var = |i: usize| -> Option<Poly> {
        Poly::from_expr(
            &fd_t.to_expr().substitute(
                &[("__pt".to_string(), Expr::Var(vars[i].clone()))]
                    .into_iter()
                    .collect(),
            ),
            limits,
        )
        .ok()
    };
    let d0 = d_var(0)?;
    let d1 = d_var(1)?;
    let d2 = d_var(2)?;
    let d3 = d_var(3)?;
    let d_ab = d0.mul(&d1, limits).ok()?;
    let d_cd = d2.mul(&d3, limits).ok()?;
    let one_ab = Poly::one()
        .add(
            &Poly::var(&vars[0]).mul(&Poly::var(&vars[1]), limits).ok()?,
            limits,
        )
        .ok()?;
    let one_cd = Poly::one()
        .add(
            &Poly::var(&vars[2]).mul(&Poly::var(&vars[3]), limits).ok()?,
            limits,
        )
        .ok()?;
    let fac_for_ab = d_cd.mul(&one_cd, limits).ok()?;
    let fac_for_cd = d_ab.mul(&one_ab, limits).ok()?;
    let fac_ab_pos = builder.prove_pos(&fac_for_ab.to_expr())?;
    let fac_cd_pos = builder.prove_pos(&fac_for_cd.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(fac_ab_pos, s_ab));
    let t2 = builder.push_step(L0Rule::MulNonNeg(fac_cd_pos, s_cd));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(t1, t2));

    // Notice `(1+ab)*(1+cd)*d_all*(f(a)+f(b)+f(c)+f(d) - C) == sum_step + C * d_all * (abcd - 1)`!
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let prod_one = one_ab.mul(&one_cd, limits).ok()?;
    let prod_one_pos = builder.prove_pos(&prod_one.to_expr())?;
    let d_all = d_ab.mul(&d_cd, limits).ok()?;
    let d_goal = gld.mul(&grd, limits).ok()?;
    let scale = if d_all == d_goal {
        BigRational::one()
    } else if let (Some((m1, c1)), Some((m2, c2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !c2.is_zero()
        && (c1 / c2).is_positive()
        && d_goal.scale(&(c1 / c2)) == d_all
    {
        c2 / c1
    } else {
        return None;
    };
    let scaled_sum = if scale.is_one() {
        sum_step
    } else {
        let cp = builder.push_step(L0Rule::ConstPos(scale));
        builder.push_step(L0Rule::MulNonNeg(cp, sum_step))
    };
    let ideal_coeff = if is_ge_sum {
        -&const_val * &eq_sign
    } else {
        &const_val * &eq_sign
    };
    let lifted_target = prod_one.mul(&target, limits).ok()?;
    let lifted_step = builder.push_step(L0Rule::PolyIdentity {
        target: lifted_target.to_expr(),
        base: Some(scaled_sum),
        ideal_terms: vec![(d_goal.scale(&ideal_coeff).to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: lifted_step,
        pos_factor_step: prod_one_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
