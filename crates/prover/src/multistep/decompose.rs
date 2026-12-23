use super::*;

fn flatten_add_ms(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add_ms(a, out);
            flatten_add_ms(b, out);
        }
        other => out.push(other.clone()),
    }
}

/// Pure-L0 Goal Splitting:
/// For `sum_{i=1}^{2m} T_i >= C` (or `<= C`) with `2m in {4, 6, 8}` and constant `C`,
/// splits into `G_1 >= C_1` and `G_2 >= C_2` (where `C_1 = G_1(1,...,1)`, `C_2 = G_2(1,...,1)`,
/// `C_1 + C_2 == C`), proves both subgoals recursively, and combines them with `AddNonNeg`!
pub(super) fn prove_via_goal_split(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let (sum_side, const_val, is_ge_sum) = match problem.goal.op {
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
    flatten_add_ms(sum_side, &mut terms);
    let k = terms.len();
    if !(4..=12).contains(&k) || !k.is_multiple_of(2) {
        return None;
    }
    let half = k / 2;
    let g1 = terms[..half].iter().cloned().reduce(Expr::mk_add)?;
    let g2 = terms[half..].iter().cloned().reduce(Expr::mk_add)?;

    // Evaluate at `(1, ..., 1)` to get exact rational split `C_1 + C_2 = C`.
    let env1: BTreeMap<String, BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), BigRational::one()))
        .collect();
    let c1 = g1.eval_rational(&env1).ok()?;
    let c2 = g2.eval_rational(&env1).ok()?;
    if &c1 + &c2 != const_val {
        return None;
    }

    let op = if is_ge_sum { RelOp::Ge } else { RelOp::Le };
    let p1 = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: g1.clone(),
            op,
            rhs: Expr::Num(c1.clone()),
        },
    };
    let p2 = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: g2.clone(),
            op,
            rhs: Expr::Num(c2.clone()),
        },
    };

    let SolveOutcome::Proved(cert1) = strategy.solve(&p1, sub_config) else {
        return None;
    };
    if cert1.case_split.is_some()
        || cert1.homogenization.is_some()
        || !cert1.radical_lifts.is_empty()
    {
        return None;
    }
    let SolveOutcome::Proved(cert2) = strategy.solve(&p2, sub_config) else {
        return None;
    };
    if cert2.case_split.is_some()
        || cert2.homogenization.is_some()
        || !cert2.radical_lifts.is_empty()
    {
        return None;
    }

    // Splice `cert1` and `cert2` into `builder` and combine via `d2 * goal1 + d1 * goal2`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let splice = |cert: &ProofCert, b: &mut CertBuilder| -> Option<usize> {
        let mut remap = Vec::with_capacity(cert.steps.len());
        for rule in &cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => b.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => b.push_step(L0Rule::SquareNonNeg(e.clone())),
                L0Rule::AddNonNeg(x, y) => b.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
                L0Rule::MulNonNeg(x, y) => b.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
                L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => b.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: base.map(|bs| remap[bs]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.clone(), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => b.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.clone(),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        Some(remap[cert.conclusion])
    };
    let s1 = splice(&cert1, &mut builder)?;
    let s2 = splice(&cert2, &mut builder)?;

    let (_, d1) = Poly::rational_from_expr(&g1, limits).ok()?;
    let (_, d2) = Poly::rational_from_expr(&g2, limits).ok()?;
    let d1_pos = builder.prove_pos(&d1.to_expr())?;
    let d2_pos = builder.prove_pos(&d2.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(d2_pos, s1));
    let t2 = builder.push_step(L0Rule::MulNonNeg(d1_pos, s2));
    let sum_s = builder.push_step(L0Rule::AddNonNeg(t1, t2));

    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let d_all = d1.mul(&d2, limits).ok()?;
    let d_goal = gld.mul(&grd, limits).ok()?;
    let base_step = if d_all == d_goal {
        sum_s
    } else if let (Some((m1, cc1)), Some((m2, cc2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !cc2.is_zero()
        && (cc1 / cc2).is_positive()
        && d_goal.scale(&(cc1 / cc2)) == d_all
    {
        let c_pos = builder.push_step(L0Rule::ConstPos(cc2 / cc1));
        builder.push_step(L0Rule::MulNonNeg(c_pos, sum_s))
    } else {
        return None;
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-variable 3-subset decomposition:
/// For `sum_{S of size 3 in {a,b,c,d}} f(S) >= C * (a^d + b^d + c^d + d^d)` (e.g.
/// `sum (a^3+b^3+c^3)/(a+b+c) >= a^2+b^2+c^2+d^2`), proves the 3-var template
/// `f(u,v,w) >= (C/3) * (u^d + v^d + w^d)` and sums over all 4 triples!
pub(super) fn prove_via_subset_decomp(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) || problem.variables.len() != 4 {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    // Only handle unconstrained positive-orthant 4-var problems.
    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    if !base_b.eq_steps.is_empty() {
        return None;
    }
    for v in &problem.variables {
        base_b.pos_steps.get(&Poly::var(v))?;
    }

    let (sum_side, other_side, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };
    let mut terms = Vec::new();
    flatten_add_ms(sum_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    // Check that each term uses exactly 3 of the 4 variables, covering all 4 triples!
    let mut triples: Vec<([usize; 3], Expr)> = Vec::with_capacity(4);
    for t in &terms {
        let fvs = t.free_vars();
        if fvs.len() != 3 {
            return None;
        }
        let mut idxs = Vec::with_capacity(3);
        for (i, v) in problem.variables.iter().enumerate() {
            if fvs.contains(v) {
                idxs.push(i);
            }
        }
        if idxs.len() != 3 {
            return None;
        }
        triples.push(([idxs[0], idxs[1], idxs[2]], t.clone()));
    }
    // Check `other_side` is `c * (a^d + b^d + c^d + d^d)` (`d in 1..=4`).
    let other_p = Poly::from_expr(other_side, limits).ok()?;
    let d_pow = other_p.is_homogeneous()?;
    if !(1..=4).contains(&d_pow) || other_p.terms().len() != 4 {
        return None;
    }
    let mut pow_sum = Poly::zero();
    for v in &problem.variables {
        pow_sum = pow_sum
            .add(&Poly::var(v).pow(d_pow, limits).ok()?, limits)
            .ok()?;
    }
    let (_, c_rhs) = other_p.terms().iter().next()?;
    if pow_sum.scale(c_rhs) != other_p {
        return None;
    }
    // Canonicalize `triples[0]` to `(__s0, __s1, __s2)` and check all 4 triples match it!
    let s_vars = ["__s0", "__s1", "__s2"];
    let mut c_map = BTreeMap::new();
    for (k, &vi) in triples[0].0.iter().enumerate() {
        c_map.insert(
            problem.variables[vi].clone(),
            Expr::Var(s_vars[k].to_string()),
        );
    }
    let tmpl = triples[0].1.substitute(&c_map);
    let (tn, td) = Poly::rational_from_expr(&tmpl, limits).ok()?;
    for (idxs, t_expr) in &triples[1..] {
        let mut sub = BTreeMap::new();
        for (k, &vi) in idxs.iter().enumerate() {
            sub.insert(
                s_vars[k].to_string(),
                Expr::Var(problem.variables[vi].clone()),
            );
        }
        let exp_e = tmpl.substitute(&sub);
        let (en, ed) = Poly::rational_from_expr(&exp_e, limits).ok()?;
        let (an, ad) = Poly::rational_from_expr(t_expr, limits).ok()?;
        if an.mul(&ed, limits).ok()? != en.mul(&ad, limits).ok()? {
            return None;
        }
    }
    let _ = tn;

    let c_per_triple = c_rhs / BigRational::from_integer(3.into());
    let mut rhs3 = Poly::zero();
    for sv in &s_vars {
        rhs3 = rhs3
            .add(&Poly::var(*sv).pow(d_pow, limits).ok()?, limits)
            .ok()?;
    }
    let sub_prob = Problem {
        variables: s_vars.iter().map(|s| (*s).to_string()).collect(),
        assumptions: s_vars
            .iter()
            .map(|s| Relation {
                lhs: Expr::Var((*s).to_string()),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            })
            .collect(),
        goal: Relation {
            lhs: tmpl.clone(),
            op: RelOp::Ge,
            rhs: rhs3.scale(&c_per_triple).to_expr(),
        },
    };
    let sub_cert = match strategy.solve(&sub_prob, sub_config) {
        SolveOutcome::Proved(c)
            if c.case_split.is_none()
                && c.homogenization.is_none()
                && c.radical_lifts.is_empty() =>
        {
            c
        }
        _ => crate::sos::prove_inequality_sos(&sub_prob, 2, 6, 3, limits)?,
    };
    if sub_cert.case_split.is_some()
        || sub_cert.homogenization.is_some()
        || !sub_cert.radical_lifts.is_empty()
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
    let v_pos: Vec<usize> = problem
        .variables
        .iter()
        .map(|v| builder.pos_steps.get(&Poly::var(v)).copied())
        .collect::<Option<Vec<_>>>()?;

    let mut inst_concls = Vec::with_capacity(4);
    let mut inst_den_steps = Vec::with_capacity(4);
    let mut d_all = Poly::one();
    for (idxs, _) in &triples {
        let mut sub_map = BTreeMap::new();
        for (k, &vi) in idxs.iter().enumerate() {
            sub_map.insert(
                s_vars[k].to_string(),
                Expr::Var(problem.variables[vi].clone()),
            );
        }
        let mut remap = Vec::with_capacity(sub_cert.steps.len());
        for rule in &sub_cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => v_pos[idxs[*idx]],
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => {
                    builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                }
                L0Rule::AddNonNeg(x, y) => {
                    builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulNonNeg(x, y) => {
                    builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.substitute(&sub_map),
                    base: base.map(|b| remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.substitute(&sub_map),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        let d_i_expr = td.to_expr().substitute(&sub_map);
        let d_i_step = builder.prove_pos(&d_i_expr)?;
        let d_i_poly = Poly::from_expr(&d_i_expr, limits).ok()?;
        d_all = d_all.mul(&d_i_poly, limits).ok()?;
        inst_concls.push(remap[sub_cert.conclusion]);
        inst_den_steps.push(d_i_step);
    }

    let mut sum_step: Option<usize> = None;
    for (i, &ic) in inst_concls.iter().enumerate() {
        let mut t = ic;
        for (j, &dj_s) in inst_den_steps.iter().enumerate() {
            if i != j {
                t = builder.push_step(L0Rule::MulNonNeg(t, dj_s));
            }
        }
        sum_step = Some(match sum_step {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let acc_step = sum_step?;
    let (gln, gld) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target = if is_ge_sum { raw } else { raw.neg() };
    let d_goal = gld.mul(&grd, limits).ok()?;
    let base_step = if d_all == d_goal {
        acc_step
    } else if let (Some((m1, cc1)), Some((m2, cc2))) =
        (d_all.terms().iter().next(), d_goal.terms().iter().next())
        && m1 == m2
        && !cc2.is_zero()
        && (cc1 / cc2).is_positive()
        && d_goal.scale(&(cc1 / cc2)) == d_all
    {
        let c_pos = builder.push_step(L0Rule::ConstPos(cc2 / cc1));
        builder.push_step(L0Rule::MulNonNeg(c_pos, acc_step))
    } else {
        return None;
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
