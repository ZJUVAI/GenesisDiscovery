use super::*;

/// Detect 2-term univariate denominator `c + d * x^k` with `c > 0, d > 0, k >= 2`
/// where `m = k * d / (c + d)` is an exact integer (`1 <= m < k`), so `c + d*x^k >= (c + d)*x^m` on `x > 0`.
fn detect_amgm_denom(d_poly: &Poly) -> Option<(BigRational, BigRational, String, u32, u32)> {
    if d_poly.num_terms() != 2 {
        return None;
    }
    let mut c_val: Option<BigRational> = None;
    let mut term_info: Option<(BigRational, String, u32)> = None;
    for (m, coeff) in d_poly.terms() {
        if !coeff.is_positive() {
            return None;
        }
        if m.degree() == 0 {
            c_val = Some(coeff.clone());
        } else if m.powers().len() == 1 {
            let (v, &k) = m.powers().iter().next()?;
            if k >= 2 {
                term_info = Some((coeff.clone(), v.clone(), k));
            }
        }
    }
    let (c, (d, var, k)) = (c_val?, term_info?);
    let sum_cd = &c + &d;
    let m_rat = BigRational::from_integer(num_bigint::BigInt::from(k)) * &d / &sum_cd;
    if !m_rat.is_integer() {
        return None;
    }
    let m_u32 = u32::try_from(m_rat.numer()).ok()?;
    if m_u32 == 0 || m_u32 >= k {
        return None;
    }
    Some((c, d, var, k, m_u32))
}

/// Pure-L0 Reverse AM-GM (Cauchy reverse technique) for `sum_i P_i / (c_i + d_i * x_i^{k_i}) >= R`:
/// Uses `P_i / (c_i + d_i*x_i^k) >= P_i/c_i - (d_i / (c_i*(c_i+d_i))) * P_i * x_i^{k-m}`
/// (since `c_i + d_i*x_i^k - (c_i+d_i)*x_i^m >= 0`), eliminating ALL denominators in one step!
pub fn prove_via_reverse_am_gm(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    type RevTerm = (Poly, Poly, BigRational, BigRational, String, u32, u32);
    let mut terms: Vec<RevTerm> = Vec::with_capacity(k);
    let mut lower_poly = Poly::zero();

    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        let (c, d, var, deg_k, deg_m) = detect_amgm_denom(&d_p)?;
        let sum_cd = &c + &d;
        // Lower bound polynomial: `P_i / c - (d / (c * (c + d))) * P_i * x^{k - m}`.
        let x_rem = Poly::var(&var).pow(deg_k - deg_m, limits).ok()?;
        let part1 = n_p.scale(&(BigRational::one() / &c));
        let part2 = n_p.mul(&x_rem, limits).ok()?.scale(&(&d / (&c * &sum_cd)));
        let lb_i = part1.sub(&part2, limits).ok()?;
        lower_poly = lower_poly.add(&lb_i, limits).ok()?;
        terms.push((n_p, d_p, c, d, var, deg_k, deg_m));
    }

    // Solve the denominator-free reduced inequality `lower_poly >= other_side` (or `>`)!
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: lower_poly.to_expr(),
            op: problem.goal.op,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: problem.goal.op,
            rhs: lower_poly.to_expr(),
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };
    if !quick_numeric_check(&reduced_prob) {
        return None;
    }
    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )?;
    if reduced_cert.homogenization.is_some() || !reduced_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_reverse_amgm_leaf(leaf_prob, &terms, other_side, is_strict, leaf_cert, limits)
    })
}

fn assemble_reverse_amgm_leaf(
    problem: &Problem,
    terms: &[(Poly, Poly, BigRational, BigRational, String, u32, u32)],
    other_side: &Expr,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if reduced_cert.homogenization.is_some() || !reduced_cert.radical_lifts.is_empty() {
        return None;
    }
    let k = terms.len();
    // Build combined 100% pure-L0 certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Prove every `D_i > 0` and every `P_i >= 0` and every `x_i > 0`, and prove each univariate
    // AM-GM gap `c_i + d_i*x_i^k - (c_i + d_i)*x_i^m >= 0` via univariate pure-L0 SOS!
    let mut d_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut gap_steps: Vec<usize> = Vec::with_capacity(k);
    let mut d_prod = Poly::one();
    let mut d_prod_pos: Option<usize> = None;

    for (n_p, d_p, c, d, var, deg_k, deg_m) in terms {
        let dp = builder.prove_pos(&d_p.to_expr())?;
        d_pos_steps.push(dp);
        d_prod = d_prod.mul(d_p, limits).ok()?;
        d_prod_pos = Some(match d_prod_pos {
            None => dp,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, dp)),
        });

        let x_pos = builder.prove_pos(&Expr::var(var))?;
        let p_nn = builder.prove_nonneg(&n_p.to_expr())?;

        // Prove univariate `c + d*x^k - (c+d)*x^m >= 0` on `x > 0`!
        let sum_cd = c + d;
        let uni_poly = d_p
            .sub(
                &Poly::var(var).pow(*deg_m, limits).ok()?.scale(&sum_cd),
                limits,
            )
            .ok()?;
        let uni_prob = Problem {
            variables: vec![var.clone()],
            assumptions: vec![Relation {
                lhs: Expr::var(var),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            }],
            goal: Relation {
                lhs: uni_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let uni_cert = prove_inequality_sos(&uni_prob, 1, 8, 1, limits)?;
        if uni_cert.case_split.is_some()
            || uni_cert.homogenization.is_some()
            || !uni_cert.radical_lifts.is_empty()
        {
            return None;
        }
        // Splice `uni_cert`, mapping `Assume(0)` -> `x_pos`!
        let mut remap = Vec::with_capacity(uni_cert.steps.len());
        for rule in &uni_cert.steps {
            let mapped = match rule {
                L0Rule::Assume(0) => x_pos,
                other => {
                    let r_shifted = remap_rule(other, &remap);
                    builder.push_step(r_shifted)
                }
            };
            remap.push(mapped);
        }
        let amgm_step = remap[uni_cert.conclusion];

        // Multiply by `(d / (c*(c+d))) * P_i * x^{k - m} >= 0`!
        let coeff_pos = builder.push_step(L0Rule::ConstPos(d / (c * &sum_cd)));
        let mut term_gap = builder.push_step(L0Rule::MulNonNeg(coeff_pos, p_nn));
        for _ in 0..(deg_k - deg_m) {
            term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, x_pos));
        }
        term_gap = builder.push_step(L0Rule::MulNonNeg(term_gap, amgm_step));
        gap_steps.push(term_gap);
    }

    // Multiply each `gap_steps[i]` by `prod_{j!=i} D_j > 0` and sum!
    let (_, d_other) = Poly::rational_from_expr(other_side, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    let mut total_gap: Option<usize> = None;
    for (i, &gs) in gap_steps.iter().enumerate() {
        let mut g = gs;
        for (j, &dj) in d_pos_steps.iter().enumerate() {
            if j != i {
                g = builder.push_step(L0Rule::MulNonNeg(g, dj));
            }
        }
        if let Some(do_pos) = d_other_pos {
            g = builder.push_step(L0Rule::MulNonNeg(g, do_pos));
        }
        total_gap = Some(match total_gap {
            None => g,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, g)),
        });
    }

    // Splice `reduced_cert` and multiply by `prod D_i > 0`!
    let offset = builder.steps.len();
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let red_concl = reduced_cert.conclusion + offset;
    let d_prod_pos = d_prod_pos?;
    let scaled_red = if is_strict {
        builder.push_step(L0Rule::MulPos(red_concl, d_prod_pos))
    } else {
        builder.push_step(L0Rule::MulNonNeg(red_concl, d_prod_pos))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(total_gap?, scaled_red));

    // Match `target_poly` of `problem.goal` via `PolyIdentity`!
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target_poly.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

type RevAmgmTerm = (Poly, Poly, BigRational, BigRational, String, u32, u32);

pub(crate) fn step_build_reverse_amgm(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<(Problem, Vec<RevAmgmTerm>, Expr, bool)> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut terms: Vec<RevAmgmTerm> = Vec::with_capacity(k);
    let mut lower_poly = Poly::zero();
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        let (c, d, var, deg_k, deg_m) = detect_amgm_denom(&d_p)?;
        let sum_cd = &c + &d;
        let x_rem = Poly::var(&var).pow(deg_k - deg_m, limits).ok()?;
        let part1 = n_p.scale(&(BigRational::one() / &c));
        let part2 = n_p.mul(&x_rem, limits).ok()?.scale(&(&d / (&c * &sum_cd)));
        let lb_i = part1.sub(&part2, limits).ok()?;
        lower_poly = lower_poly.add(&lb_i, limits).ok()?;
        terms.push((n_p, d_p, c, d, var, deg_k, deg_m));
    }

    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: lower_poly.to_expr(),
            op: problem.goal.op,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: problem.goal.op,
            rhs: lower_poly.to_expr(),
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };
    Some((reduced_prob, terms, other_side.clone(), is_strict))
}

pub(crate) fn step_compose_reverse_amgm(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (_, terms, other_side, is_strict) = step_build_reverse_amgm(problem, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_reverse_amgm_leaf(leaf_prob, &terms, &other_side, is_strict, leaf_cert, limits)
    })
}
