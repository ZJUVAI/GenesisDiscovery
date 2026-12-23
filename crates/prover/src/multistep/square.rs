use super::*;

/// Step G: Pure-L0 Signed / Odd-Degree Square Lift (`B > 0 && B^2 - A^2 >= 0 => A <= B`).
///
/// Handles two high-leverage families:
/// 1. **Sphere / Quadratic-Constraint Cubic Inequalities** (e.g. `x^2+y^2+z^2 = 2 |- x+y+z <= xyz + 2`,
///    `a^2+b^2+c^2 = 9 |- 2(a+b+c) - abc <= 10`): rewrites `big - small = C - P(x)` with constant `C > 0`,
///    proves `C^2 - P(x)^2 >= 0` (degree-6 SOS mod the quadratic constraint), and lifts back via a
///    2-branch `CaseSplitCert` on `P(x) >= 0` vs `-P(x) >= 0` (works even when `P(x)` changes sign!).
/// 2. **Odd-Degree Rational Homogenization with Even-Degree Constraint** (e.g. `ab+bc+ca = 1 |-
///    1/(a+b)+1/(b+c)+1/(c+a)-1/(a+b+c) >= 2`): proves `big > 0`, `small > 0`, and `big^2 >= small^2`
///    (which now homogenizes cleanly against `ab+bc+ca = 1`!), then divides out `big + small > 0`.
pub(super) fn prove_via_abs_square_lift(
    problem: &Problem,
    strategy: &dyn Strategy,
    sub_config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Ge | RelOp::Lt | RelOp::Gt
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
    // Require a degree-2 equality constraint (sphere, `ab+bc+ca = k`, etc.).
    let has_quad_eq = problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                .is_ok_and(|(num, _)| num.degree() == 2)
    });
    if !has_quad_eq {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let (big_p, small_p) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (nl.mul(&dr, limits).ok()?, nr.mul(&dl, limits).ok()?),
        RelOp::Le | RelOp::Lt => (nr.mul(&dl, limits).ok()?, nl.mul(&dr, limits).ok()?),
        _ => return None,
    };

    // Case 1: Polynomial goal (`dl == 1 && dr == 1`) with `big_p - small_p = C - P(x)` (`C > 0`, `deg(P) == 3`).
    if dl == Poly::one() && dr == Poly::one() {
        let diff = big_p.sub(&small_p, limits).ok()?;
        let c_val = diff
            .terms()
            .get(&expr::Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if c_val.is_positive() && diff.degree() == 3 {
            let p_poly = Poly::constant(c_val.clone()).sub(&diff, limits).ok()?;
            let c_sq = Poly::constant(&c_val * &c_val);
            let p_sq = p_poly.pow(2, limits).ok()?;
            let sq_target = c_sq.sub(&p_sq, limits).ok()?;
            let sq_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: sq_target.to_expr(),
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            };
            if let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, sub_config)
                && sq_cert.homogenization.is_none()
                && sq_cert.radical_lifts.is_empty()
                && let Some(cert) = assemble_signed_square_lift(
                    problem,
                    &sq_cert,
                    &Poly::constant(c_val),
                    &p_poly,
                    &diff,
                    limits,
                )
            {
                return Some(cert);
            }
        }
    }

    // Case 2: Odd-degree rational / polynomial goal where `big_p` and `small_p` are both homogeneous
    // of different degrees (`d_b != d_s`) and `big_p > 0, small_p > 0` (e.g., `ab+bc+ca = 1 |- sum 1/(a+b) - 1/(a+b+c) >= 2`).
    if let (Some(db), Some(ds)) = (big_p.is_homogeneous(), small_p.is_homogeneous())
        && db != ds
        && 2 * db.max(ds) <= 12
    {
        let mut check_b = CertBuilder::new(limits);
        check_b.seed_assumptions(problem);
        if check_b.prove_pos(&big_p.to_expr()).is_some()
            && check_b.prove_pos(&small_p.to_expr()).is_some()
        {
            let big_sq = Expr::mk_pow(big_p.to_expr(), Expr::int(2));
            let small_sq = Expr::mk_pow(small_p.to_expr(), Expr::int(2));
            let sq_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: big_sq,
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: small_sq,
                },
            };
            if let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, sub_config)
                && sq_cert.homogenization.is_none()
                && sq_cert.radical_lifts.is_empty()
                && let Some(cert) =
                    assemble_pos_square_lift(problem, &sq_cert, &big_p, &small_p, limits)
            {
                return Some(cert);
            }
        }
    }

    None
}

fn assemble_signed_square_lift(
    problem: &Problem,
    sq_cert: &ProofCert,
    c_poly: &Poly,
    p_poly: &Poly,
    target_diff: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sq_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = assemble_signed_square_lift(
            &nn_prob,
            &cs.nonneg_branch,
            c_poly,
            p_poly,
            target_diff,
            limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = assemble_signed_square_lift(
            &np_prob,
            &cs.nonpos_branch,
            c_poly,
            p_poly,
            target_diff,
            limits,
        )?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let split_expr = p_poly.to_expr();
    let new_idx = problem.assumptions.len();

    // Branch 1 (`P >= 0`): `C + P > 0`, so `C - P = (C^2 - P^2) / (C + P) >= 0`!
    let mut b1 = CertBuilder::new(limits);
    let mut nn_prob = problem.clone();
    nn_prob.assumptions.push(Relation {
        lhs: split_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    b1.seed_assumptions(&nn_prob);
    let off = b1.steps.len();
    for (de, sid) in &sq_cert.denom_guards {
        b1.denom_guards.push((de.clone(), sid + off));
    }
    for rule in &sq_cert.steps {
        b1.push_step(proof::relocate::shift_rule(rule, off));
    }
    let sq_s = sq_cert.conclusion + off;
    let c_pos = b1.prove_pos(&c_poly.to_expr())?;
    let p_nn = b1.push_step(L0Rule::Assume(new_idx));
    let c_plus_p_pos = b1.push_step(L0Rule::AddNonNeg(c_pos, p_nn));
    let conj_p = c_poly.add(p_poly, limits).ok()?;
    let lifted_prod = conj_p.mul(target_diff, limits).ok()?;
    let pid = b1.push_step(L0Rule::PolyIdentity {
        target: lifted_prod.to_expr(),
        base: Some(sq_s),
        ideal_terms: vec![],
    });
    let concl1 = b1.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: c_plus_p_pos,
        quotient: target_diff.to_expr(),
    });
    let nonneg_branch = b1.finish(concl1);

    // Branch 2 (`-P >= 0`): `C > 0` and `-P >= 0`, so `C - P = C + (-P) > 0`!
    let mut b2 = CertBuilder::new(limits);
    let mut np_prob = problem.clone();
    np_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(split_expr.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    b2.seed_assumptions(&np_prob);
    let c_pos2 = b2.prove_pos(&c_poly.to_expr())?;
    let neg_p_nn = b2.push_step(L0Rule::Assume(new_idx));
    let sum2 = b2.push_step(L0Rule::AddNonNeg(c_pos2, neg_p_nn));
    let concl2 = b2.push_step(L0Rule::PolyIdentity {
        target: target_diff.to_expr(),
        base: Some(sum2),
        ideal_terms: vec![],
    });
    let nonpos_branch = b2.finish(concl2);

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg_branch),
            nonpos_branch: Box::new(nonpos_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}

fn assemble_pos_square_lift(
    problem: &Problem,
    sq_cert: &ProofCert,
    big_p: &Poly,
    small_p: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(cs) = &sq_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            assemble_pos_square_lift(&nn_prob, &cs.nonneg_branch, big_p, small_p, limits)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            assemble_pos_square_lift(&np_prob, &cs.nonpos_branch, big_p, small_p, limits)?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        return if verify_proof(problem, &cert, limits).is_ok() {
            Some(cert)
        } else {
            None
        };
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let off = builder.steps.len();
    for (de, sid) in &sq_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + off));
    }
    for rule in &sq_cert.steps {
        builder.push_step(proof::relocate::shift_rule(rule, off));
    }
    let sq_s = sq_cert.conclusion + off;
    let big_pos = builder.prove_pos(&big_p.to_expr())?;
    let small_pos = builder.prove_pos(&small_p.to_expr())?;
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(big_pos, small_pos));
    let conj_p = big_p.add(small_p, limits).ok()?;
    let target = big_p.sub(small_p, limits).ok()?;
    let lifted = conj_p.mul(&target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(sq_s),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: conj_pos,
        quotient: target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}
