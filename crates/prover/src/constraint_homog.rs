//! Pure-L0 Constraint-Driven Homogenization Engine (`constraint_homog.rs`).
//!
//! 1. **Unused-Constraint Drop (`prove_via_drop_unused_constraints`)**:
//!    When the goal is already homogeneous (e.g. `ab+bc+ca = 1 |- sum ab/(4ab+4ca+bc) <= 1/3`),
//!    dropping non-homogeneous equality/inequality constraints allows the homogeneous SOS engine
//!    to solve it directly in pure L0 (unused assumptions require zero proof steps).
//!
//! 2. **Inequality-Constraint Homogenization (`prove_via_ineq_homog`)**:
//!    Given `P(x) <= C` (or `C >= P(x)`) with `P` positive homogeneous of degree `d` and `C > 0`,
//!    replaces positive constants `k` inside positive numerators of the `>=` side with `k * P(x) / C`
//!    to homogenize the goal. The gap `(orig - homog)` is a positive multiple of `C - P(x) >= 0`.
//!    (Solves `mo_int_P15`, `chen_neq_P12`, etc. in pure L0!)
//!
//! 3. **Rational Equality-Constraint Homogenization (`prove_via_rat_eq_homog`)**:
//!    Given an equality assumption that clears denominators to `P_high(x) = P_low(x)` where both
//!    are positive homogeneous with `deg(P_high) - deg(P_low) = delta > 0` (e.g.
//!    `a + b + c = 1/a + 1/b + 1/c` <=> `abc(a+b+c) = ab+bc+ca`, `delta = 2`), multiplies the
//!    lower-degree side of the goal by `(P_low / P_high)^m` (or `(P_high / P_low)^m`) to make both
//!    sides homogeneous, proves the homogeneous goal, and links back via `PolyIdentity` modulo
//!    `P_high - P_low = 0`. (Solves `mo_int_P13`, `chen_neq_P14`, etc. in pure L0!)

use crate::counterexample::find_counterexample;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Signed;
use proof::CertBuilder;
use proof::branches::lift_case_split_cert;
use proof::relocate::shift_rule;
use verify::{L0Rule, Problem, ProofCert, verify_proof};

/// Check if an expression is a pure homogeneous rational function, returning its net degree.
fn homog_degree(e: &Expr, limits: PolyLimits) -> Option<i32> {
    if e.has_radicals() || e.has_transcendental() {
        return None;
    }
    let (n, d) = Poly::rational_from_expr(e, limits).ok()?;
    let dn = if n.is_zero() {
        return None;
    } else {
        n.is_homogeneous()?
    };
    let dd = d.is_homogeneous()?;
    Some(dn as i32 - dd as i32)
}

/// Check if an assumption is a simple sign constraint (`x > 0` or `x >= 0`).
fn is_simple_var_sign(rel: &Relation, vars: &[String]) -> bool {
    if !matches!(rel.op, RelOp::Gt | RelOp::Ge) {
        return false;
    }
    if let Expr::Var(v) = &rel.lhs
        && vars.contains(v)
        && rel
            .rhs
            .eval_rational(&std::collections::BTreeMap::new())
            .is_ok_and(|c| c == BigRational::from_integer(BigInt::from(0)))
    {
        return true;
    }
    false
}

/// Remap `Assume(i)` step indices when an assumption subset was used.
fn remap_assumptions(rule: &L0Rule, index_map: &[usize]) -> L0Rule {
    match rule {
        L0Rule::Assume(i) => L0Rule::Assume(index_map[*i]),
        other => other.clone(),
    }
}

fn remap_cert_assumptions(cert: &ProofCert, index_map: &[usize]) -> ProofCert {
    if let Some(cs) = &cert.case_split {
        let mut extended = index_map.to_vec();
        // CaseSplit adds 1 assumption at the end of the child problem.
        extended.push(index_map.len());
        return ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(verify::CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(remap_cert_assumptions(&cs.nonneg_branch, &extended)),
                nonpos_branch: Box::new(remap_cert_assumptions(&cs.nonpos_branch, &extended)),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
    }
    ProofCert {
        radical_lifts: cert.radical_lifts.clone(),
        homogenization: cert.homogenization.clone(),
        case_split: None,
        steps: cert
            .steps
            .iter()
            .map(|r| remap_assumptions(r, index_map))
            .collect(),
        denom_guards: cert.denom_guards.clone(),
        conclusion: cert.conclusion,
    }
}

/// If the goal is ALREADY homogeneous and there are non-homogeneous constraints (like `ab+bc+ca = 1`),
/// try dropping those constraints and proving the stronger unconstrained homogeneous inequality!
pub fn prove_via_drop_unused_constraints(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
    ) {
        return None;
    }
    let dl = homog_degree(&problem.goal.lhs, limits)?;
    let dr = homog_degree(&problem.goal.rhs, limits)?;
    if dl != dr {
        return None;
    }
    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if is_simple_var_sign(a, &problem.variables) {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }
    if keep_assums.len() == problem.assumptions.len() {
        return None;
    }
    let relaxed = Problem {
        variables: problem.variables.clone(),
        assumptions: keep_assums,
        goal: problem.goal.clone(),
    };
    if find_counterexample(&relaxed, 256).is_some() {
        return None;
    }
    let SolveOutcome::Proved(cert) = strategy.solve(&relaxed, config) else {
        return None;
    };
    let remapped = remap_cert_assumptions(&cert, &index_map);
    if verify_proof(problem, &remapped, limits).is_ok() {
        return Some(remapped);
    }
    None
}

/// Replace every positive constant `c` inside additive sums of degree-`d` homogeneous terms
/// with `c * scale_expr` (where `scale_expr = P(x) / C` has degree `d`).
fn replace_const_in_deg_sum(
    e: &Expr,
    target_deg: u32,
    scale_expr: &Expr,
    limits: PolyLimits,
) -> Expr {
    match e {
        Expr::Add(a, b) => Expr::mk_add(
            replace_const_in_deg_sum(a, target_deg, scale_expr, limits),
            replace_const_in_deg_sum(b, target_deg, scale_expr, limits),
        ),
        Expr::Div(num, den) => {
            // Only replace constants inside numerator if denominator is homogeneous of degree `target_deg`.
            if !den.has_radicals()
                && let Ok(dp) = Poly::from_expr(den, limits)
                && dp.is_homogeneous() == Some(target_deg)
            {
                let new_num = replace_const_in_poly_sum(num, scale_expr);
                return Expr::mk_div(new_num, den.as_ref().clone());
            }
            e.clone()
        }
        Expr::Mul(a, b) => {
            if let Ok(c) = a.eval_rational(&std::collections::BTreeMap::new())
                && c.is_positive()
            {
                return Expr::mk_mul(
                    a.as_ref().clone(),
                    replace_const_in_deg_sum(b, target_deg, scale_expr, limits),
                );
            }
            if let Ok(c) = b.eval_rational(&std::collections::BTreeMap::new())
                && c.is_positive()
            {
                return Expr::mk_mul(
                    replace_const_in_deg_sum(a, target_deg, scale_expr, limits),
                    b.as_ref().clone(),
                );
            }
            e.clone()
        }
        _ => e.clone(),
    }
}

fn replace_const_in_poly_sum(e: &Expr, scale_expr: &Expr) -> Expr {
    if let Ok(c) = e.eval_rational(&std::collections::BTreeMap::new())
        && c.is_positive()
    {
        return Expr::mk_mul(e.clone(), scale_expr.clone());
    }
    match e {
        Expr::Add(a, b) => Expr::mk_add(
            replace_const_in_poly_sum(a, scale_expr),
            replace_const_in_poly_sum(b, scale_expr),
        ),
        Expr::Mul(a, b) => {
            if let Ok(c) = a.eval_rational(&std::collections::BTreeMap::new())
                && c.is_positive()
            {
                return Expr::mk_mul(a.as_ref().clone(), replace_const_in_poly_sum(b, scale_expr));
            }
            e.clone()
        }
        _ => e.clone(),
    }
}

/// Inequality-constraint homogenization:
/// Given `P(x) <= C` (or `C >= P(x)`) with `P` positive homogeneous of degree `d`,
/// homogenize positive numerators in `>=` side by replacing constant `k` with `k * P(x) / C`.
pub fn prove_via_ineq_homog(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let (ge_side, le_side, ge_on_lhs) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };
    // Require `le_side` to be a positive constant (degree 0).
    let _le_const = le_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()?;

    // Find an assumption `P(x) <= C` or `C >= P(x)` with `P` homogeneous of degree `d >= 1`, `C > 0`.
    let mut found: Option<(usize, Poly, BigRational, u32)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (p_expr, c_expr) = match a.op {
            RelOp::Le | RelOp::Lt => (&a.lhs, &a.rhs),
            RelOp::Ge | RelOp::Gt => (&a.rhs, &a.lhs),
            _ => continue,
        };
        if let Ok(c_val) = c_expr.eval_rational(&std::collections::BTreeMap::new())
            && c_val.is_positive()
            && !p_expr.has_radicals()
            && p_expr.denominators().is_empty()
            && let Ok(p_poly) = Poly::from_expr(p_expr, limits)
            && let Some(d) = p_poly.is_homogeneous()
            && d >= 1
        {
            found = Some((idx, p_poly, c_val, d));
            break;
        }
    }
    let (assump_idx, p_poly, c_val, deg_p) = found?;
    let scale_expr = Expr::mk_div(p_poly.to_expr(), Expr::Num(c_val.clone()));
    let homog_ge = replace_const_in_deg_sum(ge_side, deg_p, &scale_expr, limits);
    if homog_ge == *ge_side {
        return None;
    }
    // Check that `homog_ge` is now homogeneous of degree 0!
    if homog_degree(&homog_ge, limits) != Some(0) {
        return None;
    }

    // Build strengthened homogeneous problem (keep only sign assumptions).
    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if is_simple_var_sign(a, &problem.variables) {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }
    let homog_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: keep_assums,
        goal: Relation {
            lhs: homog_ge.clone(),
            op: RelOp::Ge,
            rhs: le_side.clone(),
        },
    };
    if find_counterexample(&homog_prob, 256).is_some() {
        return None;
    }
    let homog_cert = solve_homog_no_unit(&homog_prob, strategy, config, limits)?;

    // Assemble pure-L0 proof!
    // `orig_diff = n_orig * d_le - n_le * d_orig`
    // `homog_diff = n_hom * d_le - n_le * d_hom` (proved by `homog_cert`)
    // Check exact polynomial quotient `(d_hom * orig_diff - d_orig * homog_diff) == Q * (C - P)`
    // where `Q >= 0`!
    let (n_orig, d_orig) = Poly::rational_from_expr(ge_side, limits).ok()?;
    let (n_hom, d_hom) = Poly::rational_from_expr(&homog_ge, limits).ok()?;
    let (n_le, d_le) = Poly::rational_from_expr(le_side, limits).ok()?;
    let orig_diff = n_orig
        .mul(&d_le, limits)
        .ok()?
        .sub(&n_le.mul(&d_orig, limits).ok()?, limits)
        .ok()?;
    let gap_poly = d_hom
        .mul(&n_orig, limits)
        .ok()?
        .sub(&d_orig.mul(&n_hom, limits).ok()?, limits)
        .ok()?
        .mul(&d_le, limits)
        .ok()?;
    let c_minus_p = Poly::constant(c_val).sub(&p_poly, limits).ok()?;

    // Verify `gap_poly` is divisible by `c_minus_p` with positive quotient `Q`!
    let q_poly = exact_poly_div(&gap_poly, &c_minus_p, limits)?;
    let cert_opt = lift_case_split_cert(problem, &homog_cert, limits, &|leaf_prob, leaf_cert| {
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);
        if !builder.guard_all_denominators(&leaf_prob.goal.lhs)
            || !builder.guard_all_denominators(&leaf_prob.goal.rhs)
        {
            return None;
        }
        let q_nn = builder
            .prove_pos(&q_poly.to_expr())
            .or_else(|| builder.prove_nonneg(&q_poly.to_expr()))?;
        let d_orig_pos = builder.prove_pos(&d_orig.to_expr())?;
        let d_hom_pos = builder.prove_pos(&d_hom.to_expr())?;
        let assump_step = builder.push_step(L0Rule::Assume(assump_idx));
        let gap_ge = builder.push_step(L0Rule::MulNonNeg(q_nn, assump_step));

        let mut leaf_index_map = index_map.clone();
        for extra in problem.assumptions.len()..leaf_prob.assumptions.len() {
            leaf_index_map.push(extra);
        }
        let remapped = remap_cert_assumptions(leaf_cert, &leaf_index_map);
        let offset = builder.steps.len();
        for rule in &remapped.steps {
            builder.push_step(shift_rule(rule, offset));
        }
        for (g_expr, g_step) in &remapped.denom_guards {
            builder.denom_guards.push((g_expr.clone(), g_step + offset));
        }
        let hom_concl = remapped.conclusion + offset;

        let scaled_hom = builder.push_step(L0Rule::MulNonNeg(d_orig_pos, hom_concl));
        let sum_step = builder.push_step(L0Rule::AddNonNeg(scaled_hom, gap_ge));
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: sum_step,
            pos_factor_step: d_hom_pos,
            quotient: orig_diff.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    });
    let _ = ge_on_lhs;
    cert_opt
}

/// Rational Equality-Constraint Homogenization:
/// Given `P_high(x) = P_low(x)` (after clearing denominators of an equality assumption, with both
/// positive homogeneous and `deg(P_high) - deg(P_low) = delta > 0`, e.g. `a+b+c = 1/a+1/b+1/c`),
/// multiplies one side of the goal by `(P_low / P_high)^m` so both sides become homogeneous!
pub fn prove_via_rat_eq_homog(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let dl = homog_degree(&problem.goal.lhs, limits)?;
    let dr = homog_degree(&problem.goal.rhs, limits)?;
    if dl == dr {
        return None;
    }

    // Find an equality assumption clearing to `P_high = P_low` with `deg(P_high) > deg(P_low)`.
    let mut found: Option<(usize, Poly, Poly, i32)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok((nl, dl_a)) = Poly::rational_from_expr(&a.lhs, limits) else {
            continue;
        };
        let Ok((nr, dr_a)) = Poly::rational_from_expr(&a.rhs, limits) else {
            continue;
        };
        let Ok(p1) = nl.mul(&dr_a, limits) else {
            continue;
        };
        let Ok(p2) = nr.mul(&dl_a, limits) else {
            continue;
        };
        if let (Some(d1), Some(d2)) = (p1.is_homogeneous(), p2.is_homogeneous())
            && d1 != d2
        {
            if d1 > d2 {
                found = Some((idx, p1, p2, (d1 - d2) as i32));
            } else {
                found = Some((idx, p2, p1, (d2 - d1) as i32));
            }
            break;
        }
    }
    let (assump_idx, p_high, p_low, delta) = found?;
    let deg_diff = (dl - dr).abs();
    if deg_diff % delta != 0 {
        return None;
    }
    let m = (deg_diff / delta) as u32;
    if m == 0 || m > 2 {
        return None;
    }

    // Multiply the side with the HIGHER degree by `(P_low / P_high)^m`,
    // or multiply the side with the LOWER degree by `(P_high / P_low)^m`.
    // Using `(P_low / P_high)^m` on the higher-degree side keeps degree minimal!
    let ratio = Expr::mk_pow(
        Expr::mk_div(p_low.to_expr(), p_high.to_expr()),
        Expr::int(m as i64),
    );
    let (new_lhs, new_rhs) = if dl > dr {
        (
            Expr::mk_mul(problem.goal.lhs.clone(), ratio),
            problem.goal.rhs.clone(),
        )
    } else {
        (
            problem.goal.lhs.clone(),
            Expr::mk_mul(problem.goal.rhs.clone(), ratio),
        )
    };

    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if is_simple_var_sign(a, &problem.variables) {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }
    let homog_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: keep_assums,
        goal: Relation {
            lhs: new_lhs.clone(),
            op: problem.goal.op,
            rhs: new_rhs.clone(),
        },
    };
    if find_counterexample(&homog_prob, 256).is_some() {
        return None;
    }
    let homog_cert = solve_homog_no_unit(&homog_prob, strategy, config, limits)?;

    // Assemble pure-L0 proof!
    // Modulo `P_high - P_low = 0` (`Assume(assump_idx)`), `P_low^m == P_high^m`!
    // So `homog_diff == P_high^m * orig_diff` (modulo `P_high - P_low = 0`),
    // and canceling `P_high^m > 0` via `DivPosFactor` yields `orig_diff >= 0`!
    let (nl, dl_g) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr_g) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr_g, limits)
            .ok()?
            .sub(&nr.mul(&dl_g, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl_g, limits)
            .ok()?
            .sub(&nl.mul(&dr_g, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };

    let (nhl, dhl) = Poly::rational_from_expr(&new_lhs, limits).ok()?;
    let (nhr, dhr) = Poly::rational_from_expr(&new_rhs, limits).ok()?;
    let hom_diff = match problem.goal.op {
        RelOp::Ge => nhl
            .mul(&dhr, limits)
            .ok()?
            .sub(&nhr.mul(&dhl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nhr
            .mul(&dhl, limits)
            .ok()?
            .sub(&nhl.mul(&dhr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };

    let p_high_m = p_high.pow(m, limits).ok()?;
    // `target = p_high_m * orig_diff`, check `(target - hom_diff)` is divisible by `p_high - p_low`!
    let target_prod = p_high_m.mul(&orig_diff, limits).ok()?;
    let eq_poly = {
        let a = &problem.assumptions[assump_idx];
        let (anl, adl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
        let (anr, adr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
        anl.mul(&adr, limits)
            .ok()?
            .sub(&anr.mul(&adl, limits).ok()?, limits)
            .ok()?
    };
    let gap = target_prod.sub(&hom_diff, limits).ok()?;
    let h_ideal = exact_poly_div(&gap, &eq_poly, limits)?;

    lift_case_split_cert(problem, &homog_cert, limits, &|leaf_prob, leaf_cert| {
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);
        if !builder.guard_all_denominators(&leaf_prob.goal.lhs)
            || !builder.guard_all_denominators(&leaf_prob.goal.rhs)
        {
            return None;
        }
        let eq_step = builder.push_step(L0Rule::Assume(assump_idx));
        let ph_pos = if let Some(ps) = builder.prove_pos(&p_high.to_expr()) {
            ps
        } else if let Some(c_low) = p_low.as_constant()
            && c_low.is_positive()
        {
            // `p_high = c_low > 0` modulo `eq_step` (`p_high - c_low = 0` or `c_low - p_high = 0`).
            let c_pos = builder.push_step(L0Rule::ConstPos(c_low.clone()));
            let diff = p_high.sub(&Poly::constant(c_low), limits).ok()?;
            let sign = if diff == eq_poly {
                1i64
            } else if diff == eq_poly.neg() {
                -1i64
            } else {
                return None;
            };
            builder.push_step(L0Rule::PolyIdentity {
                target: p_high.to_expr(),
                base: Some(c_pos),
                ideal_terms: vec![(Expr::int(sign), eq_step)],
            })
        } else {
            return None;
        };
        let mut ph_m_pos = ph_pos;
        for _ in 1..m {
            ph_m_pos = builder.push_step(L0Rule::MulPos(ph_m_pos, ph_pos));
        }

        let mut leaf_index_map = index_map.clone();
        for extra in problem.assumptions.len()..leaf_prob.assumptions.len() {
            leaf_index_map.push(extra);
        }
        let remapped = remap_cert_assumptions(leaf_cert, &leaf_index_map);
        let offset = builder.steps.len();
        for rule in &remapped.steps {
            builder.push_step(shift_rule(rule, offset));
        }
        for (g_expr, g_step) in &remapped.denom_guards {
            builder.denom_guards.push((g_expr.clone(), g_step + offset));
        }
        let hom_concl = remapped.conclusion + offset;

        let prod_step = builder.push_step(L0Rule::PolyIdentity {
            target: target_prod.to_expr(),
            base: Some(hom_concl),
            ideal_terms: vec![(h_ideal.to_expr(), eq_step)],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: ph_m_pos,
            quotient: orig_diff.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}

/// Check if a certificate tree contains any `Homogenization` or `RadicalLift` in any leaf.
fn cert_has_homog_or_rad(cert: &ProofCert) -> bool {
    if let Some(cs) = &cert.case_split {
        cert_has_homog_or_rad(&cs.nonneg_branch) || cert_has_homog_or_rad(&cs.nonpos_branch)
    } else {
        cert.homogenization.is_some() || !cert.radical_lifts.is_empty()
    }
}

/// Solve a homogeneous subproblem WITHOUT `HomogUnit` so the certificate can be spliced
/// cleanly into an inhomogeneous parent problem.
fn solve_homog_no_unit(
    homog_prob: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(c) = crate::sos::prove_inequality_sos_no_homog(
        homog_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    ) {
        return Some(c);
    }
    if let Some(c) = crate::buffalo::prove_via_buffalo_way(homog_prob, true, limits)
        && !cert_has_homog_or_rad(&c)
    {
        return Some(c);
    }
    if let SolveOutcome::Proved(c) = strategy.solve(homog_prob, config)
        && !cert_has_homog_or_rad(&c)
    {
        return Some(c);
    }
    None
}

/// Unconstrained real `a * b * c = 1` AM-GM on squares:
/// For ANY real `a, b, c` with `a * b * c = 1`, `a^2 + b^2 + c^2 >= 3` holds unconditionally
/// (since `a^2, b^2, c^2 >= 0` and `(a^2+b^2+c^2)^3 - 27*(a*b*c)^2 >= 0`).
/// Appends `a^2 + b^2 + c^2 >= 3` as a derived lemma and proves the goal via SOS.
pub fn prove_via_real_prod_one_sq_amgm(
    problem: &Problem,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }
    let (a, b, c) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let abc = Poly::var(a)
        .mul(&Poly::var(b), limits)
        .ok()?
        .mul(&Poly::var(c), limits)
        .ok()?;
    let target_eq1 = abc.sub(&Poly::one(), limits).ok()?;
    let target_eq2 = target_eq1.neg();
    let mut eq_idx: Option<(usize, i64)> = None;
    for (idx, rel) in problem.assumptions.iter().enumerate() {
        if rel.op != RelOp::Eq || rel.lhs.has_radicals() || rel.rhs.has_radicals() {
            continue;
        }
        if let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&rel.lhs, limits),
            Poly::from_expr(&rel.rhs, limits),
        ) && let Ok(diff) = pl.sub(&pr, limits)
        {
            if diff == target_eq1 {
                eq_idx = Some((idx, 1));
                break;
            }
            if diff == target_eq2 {
                eq_idx = Some((idx, -1));
                break;
            }
        }
    }
    let (assump_idx, eq_sign) = eq_idx?;

    let sum_sq = Expr::mk_add(
        Expr::mk_add(
            Expr::mk_pow(Expr::Var(a.clone()), Expr::int(2)),
            Expr::mk_pow(Expr::Var(b.clone()), Expr::int(2)),
        ),
        Expr::mk_pow(Expr::Var(c.clone()), Expr::int(2)),
    );
    let mut aug_prob = problem.clone();
    let lemma_idx = aug_prob.assumptions.len();
    aug_prob.assumptions.push(Relation {
        lhs: sum_sq.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(3),
    });
    let aug_cert = crate::sos::prove_inequality_sos_no_homog(
        &aug_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    )?;
    if !aug_cert.radical_lifts.is_empty()
        || aug_cert.homogenization.is_some()
        || aug_cert.case_split.is_some()
    {
        return None;
    }

    // Build pure-L0 proof of `a^2 + b^2 + c^2 - 3 >= 0` from `abc = 1`!
    // Identity: `(x + y + z)^3 - 27*x*y*z = (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)/2 + 3*((x+y)(x-y)^2 + ...)`?
    // Even simpler: `2 * ((x+y+z)^3 - 27xyz) = (x+y+z)*sum(x-y)^2 + 3*sum(x+y)(x-y)^2`?
    // Wait: check at x=2,y=1,z=1: (4)^3 - 54 = 10; 2*10 = 20.
    // Exact 3-var AM-GM SOS for x,y,z >= 0:
    // `x^3 + y^3 + z^3 - 3xyz = (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)/2 >= 0`
    // and `(x+y+z)^3 - 27xyz = (x+y+z)*(...)` -> use `x = a^2, y = b^2, z = c^2`:
    // `(a^2+b^2+c^2)^3 - 27*(abc)^2 = 1/2 * (a^2+b^2+c^2) * ((a^2-b^2)^2 + (b^2-c^2)^2 + (c^2-a^2)^2)`
    // + `3 * (a^2*(b^2-c^2)^2 + b^2*(c^2-a^2)^2 + c^2*(a^2-b^2)^2)`!
    // Check: expand `(x+y+z)^3 - 27xyz = x^3+y^3+z^3 + 3(x^2y+xy^2+y^2z+yz^2+z^2x+zx^2) - 21xyz`
    // = `(x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2)/2` [= x^3+y^3+z^3 - 3xyz]
    // + `3*(x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2)` [= 3(xy^2+xz^2+yz^2+yx^2+zx^2+zy^2 - 6xyz)]!
    // TOTAL = x^3+y^3+z^3 + 3*sum(x^2y+xy^2) - 21xyz == (x+y+z)^3 - 27xyz! EXACT!!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(assump_idx));
    let x_e = Expr::mk_pow(Expr::Var(a.clone()), Expr::int(2));
    let y_e = Expr::mk_pow(Expr::Var(b.clone()), Expr::int(2));
    let z_e = Expr::mk_pow(Expr::Var(c.clone()), Expr::int(2));
    let x_nn = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(a.clone())));
    let y_nn = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(b.clone())));
    let z_nn = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(c.clone())));
    let xy_nn = builder.push_step(L0Rule::AddNonNeg(x_nn, y_nn));
    let s_nn = builder.push_step(L0Rule::AddNonNeg(xy_nn, z_nn));

    let sq_xy = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(x_e.clone(), y_e.clone())));
    let sq_yz = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(y_e.clone(), z_e.clone())));
    let sq_zx = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(z_e.clone(), x_e.clone())));
    let sq_12 = builder.push_step(L0Rule::AddNonNeg(sq_xy, sq_yz));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq_12, sq_zx));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let part1_a = builder.push_step(L0Rule::MulNonNeg(half, s_nn));
    let part1 = builder.push_step(L0Rule::MulNonNeg(part1_a, sq_all));

    let c3 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
    let w1 = builder.push_step(L0Rule::MulNonNeg(x_nn, sq_yz));
    let w2 = builder.push_step(L0Rule::MulNonNeg(y_nn, sq_zx));
    let w3 = builder.push_step(L0Rule::MulNonNeg(z_nn, sq_xy));
    let w12 = builder.push_step(L0Rule::AddNonNeg(w1, w2));
    let w123 = builder.push_step(L0Rule::AddNonNeg(w12, w3));
    let part2 = builder.push_step(L0Rule::MulNonNeg(c3, w123));
    let amgm_raw = builder.push_step(L0Rule::AddNonNeg(part1, part2));

    // Replace `27*(abc)^2` by `27` using `abc - 1 = 0`:
    // `(a^2+b^2+c^2)^3 - 27 = amgm_raw + 27 * (abc + 1) * (abc - 1)`.
    let sum_sq_p = Poly::from_expr(&sum_sq, limits).ok()?;
    let cube_target = sum_sq_p
        .pow(3, limits)
        .ok()?
        .sub(
            &Poly::constant(BigRational::from_integer(BigInt::from(27))),
            limits,
        )
        .ok()?;
    let h_abc = abc
        .add(&Poly::one(), limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(27 * eq_sign)));
    let cube_diff = builder.push_step(L0Rule::PolyIdentity {
        target: cube_target.to_expr(),
        base: Some(amgm_raw),
        ideal_terms: vec![(h_abc.to_expr(), eq_step)],
    });
    let rhs3_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
    let lemma_step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s_nn,
        rhs_nonneg: rhs3_pos,
        sq_diff: cube_diff,
    });

    // Splice `aug_cert`, replacing `Assume(lemma_idx)` with `PolyIdentity { base: Some(lemma_step) }`!
    let offset = builder.steps.len();
    for rule in &aug_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(i) if *i == lemma_idx => L0Rule::PolyIdentity {
                target: Expr::mk_sub(sum_sq.clone(), Expr::int(3)),
                base: Some(lemma_step),
                ideal_terms: vec![],
            },
            other => shift_rule(other, offset),
        };
        builder.push_step(mapped);
    }
    for (g_expr, g_step) in &aug_cert.denom_guards {
        builder.denom_guards.push((g_expr.clone(), g_step + offset));
    }
    let concl = aug_cert.conclusion + offset;
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Exact multivariate polynomial division `num / den` using true graded-lex monomial order
/// (returns `Some(q)` iff `num == q * den`).
pub(crate) fn exact_poly_div(num: &Poly, den: &Poly, limits: PolyLimits) -> Option<Poly> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(Poly::zero());
    }
    // Collect sorted variable list so graded-lex is a valid multiplicative monomial order!
    let mut vars_set = std::collections::BTreeSet::new();
    for m in num.terms().keys().chain(den.terms().keys()) {
        for v in m.powers().keys() {
            vars_set.insert(v.clone());
        }
    }
    let vars: Vec<String> = vars_set.into_iter().collect();
    let glex_key = |m: &expr::Monomial| -> (u32, Vec<u32>) {
        let exps: Vec<u32> = vars
            .iter()
            .map(|v| m.powers().get(v).copied().unwrap_or(0))
            .collect();
        (m.degree(), exps)
    };
    let (lead_m, lead_c) = den
        .terms()
        .iter()
        .max_by(|(m1, _), (m2, _)| glex_key(m1).cmp(&glex_key(m2)))?;
    let mut rem = num.clone();
    let mut quot = Poly::zero();
    for _ in 0..4096 {
        if rem.is_zero() {
            return Some(quot);
        }
        let (rm, rc) = rem
            .terms()
            .iter()
            .max_by(|(m1, _), (m2, _)| glex_key(m1).cmp(&glex_key(m2)))?;
        let mut q_powers = std::collections::BTreeMap::new();
        for (v, &e) in rm.powers() {
            let le = lead_m.powers().get(v).copied().unwrap_or(0);
            if e < le {
                return None;
            }
            if e > le {
                q_powers.insert(v.clone(), e - le);
            }
        }
        for v in lead_m.powers().keys() {
            if !rm.powers().contains_key(v) {
                return None;
            }
        }
        let qc = rc / lead_c;
        let mut term = Poly::constant(qc);
        for (v, e) in q_powers {
            term = term.mul(&Poly::var(&v).pow(e, limits).ok()?, limits).ok()?;
        }
        quot = quot.add(&term, limits).ok()?;
        rem = rem.sub(&term.mul(den, limits).ok()?, limits).ok()?;
    }
    None
}
