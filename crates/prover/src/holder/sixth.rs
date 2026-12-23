use super::*;

/// Extract `(radicand, degree)` if `e` is `sqrt(A)` (`deg=2`) or `A^(1/3)` (`deg=3`).
fn extract_pure_root(e: &Expr) -> Option<(Expr, u32)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => Some((args[0].clone(), 2)),
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&std::collections::BTreeMap::new())
                && r == BigRational::new(BigInt::from(1), BigInt::from(3))
            {
                return Some((base.as_ref().clone(), 3));
            }
            None
        }
        _ => None,
    }
}

/// Pure-L0 6th-power lift for `sqrt(A) <= B^(1/3)` / `B^(1/3) >= sqrt(A)` (and strict):
/// Reduces to the radical-free polynomial inequality `A^3 <= B^2` (`B^2 - A^3 >= 0`),
/// proved via `strategy.solve` (including Buffalo Way `CaseSplitCert`!), and compiles back
/// using `r2^6 - r1^6 = (r2 - r1) * (r2^5 + r2^4*r1 + r2^3*r1^2 + r2^2*r1^3 + r2*r1^4 + r1^5)`
/// + `NonNegSquareDiff` + `RadicalLift(deg=2, deg=3)`!
pub fn prove_via_sixth_power_lift(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (a_expr, d_l) = extract_pure_root(&problem.goal.lhs)?;
    let (b_expr, d_r) = extract_pure_root(&problem.goal.rhs)?;
    if !((d_l == 2 && d_r == 3) || (d_l == 3 && d_r == 2)) {
        return None;
    }
    if a_expr.has_radicals() || b_expr.has_radicals() {
        return None;
    }
    // Raise both sides to the 6th power: `lhs^6 op rhs^6`.
    let lhs6 = Expr::mk_pow(a_expr.clone(), Expr::int(if d_l == 2 { 3 } else { 2 }));
    let rhs6 = Expr::mk_pow(b_expr.clone(), Expr::int(if d_r == 2 { 3 } else { 2 }));
    let sixth_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs6,
            op: problem.goal.op,
            rhs: rhs6,
        },
    };
    let sixth_cert =
        if let Some(bc) = crate::buffalo::prove_via_buffalo_way(&sixth_prob, false, limits) {
            bc
        } else if let SolveOutcome::Proved(sc) = strategy.solve(&sixth_prob, config) {
            sc
        } else {
            return None;
        };
    if !sixth_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &sixth_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_sixth_power_leaf(leaf_prob, leaf_cert, &a_expr, d_l, &b_expr, d_r, limits)
    })
}

fn assemble_sixth_power_leaf(
    problem: &Problem,
    sixth_cert: &ProofCert,
    a_expr: &Expr,
    d_l: u32,
    b_expr: &Expr,
    d_r: u32,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if sixth_cert.homogenization.is_some() {
        return None;
    }
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(a_expr) || !builder.guard_all_denominators(b_expr) {
        return None;
    }
    let (an, ad) = Poly::rational_from_expr(a_expr, limits).ok()?;
    let (bn, bd) = Poly::rational_from_expr(b_expr, limits).ok()?;
    let ad_pos = builder.prove_pos(&ad.to_expr())?;
    let bd_pos = builder.prove_pos(&bd.to_expr())?;
    let a_nn = builder.prove_nonneg(&an.to_expr())?;
    let b_nn = builder.prove_nonneg(&bn.to_expr())?;

    // Lift `r_l = (a_expr)^(1/d_l)` and `r_r = (b_expr)^(1/d_r)`.
    let lift_l = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r6l".to_string(),
        radicand: a_expr.clone(),
        nonneg_step: a_nn,
        degree: d_l,
    });
    let rl_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_l));
    let rl_eq = builder.push_step(L0Rule::RadicalEq(lift_l));

    let lift_r = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r6r".to_string(),
        radicand: b_expr.clone(),
        nonneg_step: b_nn,
        degree: d_r,
    });
    let rr_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_r));
    let rr_eq = builder.push_step(L0Rule::RadicalEq(lift_r));

    // Replay `sixth_cert.steps` directly into `builder` (same assumptions!).
    let mut remap = Vec::with_capacity(sixth_cert.steps.len());
    for rule in &sixth_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let sixth_concl = remap[sixth_cert.conclusion];

    // `sixth_concl` proves `(big_num^p - small_num^q) >= 0` cleared by `ad^p_l * bd^p_r`.
    // Using `ad * rl^{d_l} - an = 0` and `bd * rr^{d_r} - bn = 0`:
    // Let `(hi_v, hi_nn, lo_v, lo_nn)` be `(rl, rl_nn, rr, rr_nn)` for `Ge` or reversed for `Le`.
    let (hi_v, hi_nn, lo_v, lo_nn) = match problem.goal.op {
        RelOp::Ge => ("__r6l", rl_nn, "__r6r", rr_nn),
        RelOp::Le => ("__r6r", rr_nn, "__r6l", rl_nn),
        _ => return None,
    };
    let p_hi = Poly::var(hi_v);
    let p_lo = Poly::var(lo_v);
    // Step 1: prove `hi^6 - lo^6 >= 0` from `sixth_concl` via `PolyIdentity` modulo `rl_eq, rr_eq` and `DivPosFactor` on `ad^{p_l} * bd^{p_r}`!
    let p_l = if d_l == 2 { 3u32 } else { 2u32 };
    let p_r = if d_r == 2 { 3u32 } else { 2u32 };
    let mut denom_p = Poly::one();
    let mut denom_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    for _ in 0..p_l {
        denom_p = denom_p.mul(&ad, limits).ok()?;
        denom_s = builder.push_step(L0Rule::MulPos(denom_s, ad_pos));
    }
    for _ in 0..p_r {
        denom_p = denom_p.mul(&bd, limits).ok()?;
        denom_s = builder.push_step(L0Rule::MulPos(denom_s, bd_pos));
    }

    // Exact ideal quotients:
    // `ad^{p_l} * rl^6 - an^{p_l} = (ad * rl^{d_l} - an) * sum_{j=0}^{p_l-1} (ad*rl^{d_l})^j * an^{p_l-1-j}`
    let build_geom = |base_a: &Poly, base_b: &Poly, k: u32| -> Option<Poly> {
        let mut g = Poly::zero();
        for j in 0..k {
            let t = base_a
                .pow(j, limits)
                .ok()?
                .mul(&base_b.pow(k - 1 - j, limits).ok()?, limits)
                .ok()?;
            g = g.add(&t, limits).ok()?;
        }
        Some(g)
    };
    let ad_rl = ad
        .mul(&Poly::var("__r6l").pow(d_l, limits).ok()?, limits)
        .ok()?;
    let bd_rr = bd
        .mul(&Poly::var("__r6r").pow(d_r, limits).ok()?, limits)
        .ok()?;
    let q_l = build_geom(&ad_rl, &an, p_l)?
        .mul(&bd.pow(p_r, limits).ok()?, limits)
        .ok()?;
    let q_r = build_geom(&bd_rr, &bn, p_r)?
        .mul(&ad.pow(p_l, limits).ok()?, limits)
        .ok()?;
    let (ql_signed, qr_signed) = match problem.goal.op {
        RelOp::Ge => (q_l, q_r.neg()),
        RelOp::Le => (q_l.neg(), q_r),
        _ => return None,
    };
    let hi6_minus_lo6 = p_hi
        .pow(6, limits)
        .ok()?
        .sub(&p_lo.pow(6, limits).ok()?, limits)
        .ok()?;
    let scaled_diff = denom_p.mul(&hi6_minus_lo6, limits).ok()?;
    let scaled_step = builder.push_step(L0Rule::PolyIdentity {
        target: scaled_diff.to_expr(),
        base: Some(sixth_concl),
        ideal_terms: vec![(ql_signed.to_expr(), rl_eq), (qr_signed.to_expr(), rr_eq)],
    });
    let diff6_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: scaled_step,
        pos_factor_step: denom_s,
        quotient: hi6_minus_lo6.to_expr(),
    });

    // Step 2: `hi^6 - lo^6 = (hi^3)^2 - (lo^3)^2 >= 0` -> `NonNegSquareDiff` -> `hi^3 - lo^3 >= 0`!
    let hi2 = builder.push_step(L0Rule::MulNonNeg(hi_nn, hi_nn));
    let hi3 = builder.push_step(L0Rule::MulNonNeg(hi2, hi_nn));
    let lo2 = builder.push_step(L0Rule::MulNonNeg(lo_nn, lo_nn));
    let lo3 = builder.push_step(L0Rule::MulNonNeg(lo2, lo_nn));
    let diff3_step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: hi3,
        rhs_nonneg: lo3,
        sq_diff: diff6_step,
    });

    // Step 3: `hi >= 0, lo >= 0, hi^3 - lo^3 >= 0` -> `NonNegSquareDiff` (k=3) -> `hi - lo >= 0`!
    // Works cleanly even for nonstrict `a, b, c >= 0` where `hi = lo = 0` is attained on the boundary!
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: hi_nn,
        rhs_nonneg: lo_nn,
        sq_diff: diff3_step,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

pub(crate) fn step_build_sixth_power_lift(
    problem: &Problem,
) -> Option<(Problem, Expr, u32, Expr, u32)> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (a_expr, d_l) = extract_pure_root(&problem.goal.lhs)?;
    let (b_expr, d_r) = extract_pure_root(&problem.goal.rhs)?;
    if !((d_l == 2 && d_r == 3) || (d_l == 3 && d_r == 2)) {
        return None;
    }
    if a_expr.has_radicals() || b_expr.has_radicals() {
        return None;
    }
    let lhs6 = Expr::mk_pow(a_expr.clone(), Expr::int(if d_l == 2 { 3 } else { 2 }));
    let rhs6 = Expr::mk_pow(b_expr.clone(), Expr::int(if d_r == 2 { 3 } else { 2 }));
    let sixth_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs6,
            op: problem.goal.op,
            rhs: rhs6,
        },
    };
    Some((sixth_prob, a_expr, d_l, b_expr, d_r))
}

pub(crate) fn step_compose_sixth_power_lift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, a_expr, d_l, b_expr, d_r) = step_build_sixth_power_lift(problem)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_sixth_power_leaf(leaf_prob, leaf_cert, &a_expr, d_l, &b_expr, d_r, limits)
    })
}
