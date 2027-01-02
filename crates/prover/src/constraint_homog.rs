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
use crate::sos::prove_domain_obligation;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use proof::branches::lift_case_split_cert;
use proof::relocate::shift_rule;
use std::collections::BTreeMap;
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
        let is_homog_ineq = matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && !a.lhs.has_transcendental()
            && !a.rhs.has_transcendental()
            && match (homog_degree(&a.lhs, limits), homog_degree(&a.rhs, limits)) {
                (Some(dl), Some(dr)) => dl == dr,
                (Some(_), None) => a.rhs == Expr::int(0),
                (None, Some(_)) => a.lhs == Expr::int(0),
                _ => false,
            };
        if is_simple_var_sign(a, &problem.variables) || is_homog_ineq {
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

/// Replace positive constants inside denominators of `Div(num, den)` where `num` is homogeneous
/// of degree `target_deg` (or where homogenizing the denominator matches degree).
fn replace_const_in_denom_sum(
    e: &Expr,
    scale_deg: u32,
    scale_expr: &Expr,
    limits: PolyLimits,
) -> Expr {
    match e {
        Expr::Add(a, b) => Expr::mk_add(
            replace_const_in_denom_sum(a, scale_deg, scale_expr, limits),
            replace_const_in_denom_sum(b, scale_deg, scale_expr, limits),
        ),
        Expr::Div(num, den) => {
            if !den.has_radicals()
                && den.denominators().is_empty()
                && let Ok(dp) = Poly::from_expr(den, limits)
                && dp.is_homogeneous().is_none()
                && dp.degree() == scale_deg
            {
                let new_den = replace_const_in_poly_sum(den, scale_expr);
                if new_den != *den.as_ref() {
                    return Expr::mk_div(num.as_ref().clone(), new_den);
                }
            }
            e.clone()
        }
        Expr::Mul(a, b) => {
            if let Ok(c) = a.eval_rational(&BTreeMap::new())
                && c.is_positive()
            {
                return Expr::mk_mul(
                    a.as_ref().clone(),
                    replace_const_in_denom_sum(b, scale_deg, scale_expr, limits),
                );
            }
            if let Ok(c) = b.eval_rational(&BTreeMap::new())
                && c.is_positive()
            {
                return Expr::mk_mul(
                    replace_const_in_denom_sum(a, scale_deg, scale_expr, limits),
                    b.as_ref().clone(),
                );
            }
            e.clone()
        }
        _ => e.clone(),
    }
}

/// Inequality-constraint homogenization:
/// Given a positive homogeneous inequality assumption `P_small <= P_big` with `deg(P_small) != deg(P_big)`
/// (e.g. `P(x) <= C`, `P(x) >= C`, or `2*(a+b+c) <= ab+bc+ca`), strengthens the goal into a
/// homogeneous inequality by replacing constants in positive numerators/denominators or scaling
/// one side, proves the homogeneous goal, and links back in pure L0 via `exact_poly_div`.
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
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Collect all homogeneous-pair inequality assumptions `P_small <= P_big` with `d_s != d_b`.
    let mut candidates: Vec<(usize, Poly, Poly, u32, u32)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let (small_e, big_e) = match a.op {
            RelOp::Le | RelOp::Lt => (&a.lhs, &a.rhs),
            RelOp::Ge | RelOp::Gt => (&a.rhs, &a.lhs),
            _ => continue,
        };
        if small_e.has_radicals()
            || big_e.has_radicals()
            || !small_e.denominators().is_empty()
            || !big_e.denominators().is_empty()
        {
            continue;
        }
        if let (Ok(ps), Ok(pb)) = (
            Poly::from_expr(small_e, limits),
            Poly::from_expr(big_e, limits),
        ) && !ps.is_zero()
            && !pb.is_zero()
            && let (Some(ds), Some(db)) = (ps.is_homogeneous(), pb.is_homogeneous())
            && ds != db
            && ps.terms().values().all(Signed::is_positive)
            && pb.terms().values().all(Signed::is_positive)
        {
            candidates.push((idx, ps, pb, ds, db));
        }
    }
    if candidates.is_empty() {
        return None;
    }

    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let is_homog_ineq = matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && !a.lhs.has_transcendental()
            && !a.rhs.has_transcendental()
            && match (homog_degree(&a.lhs, limits), homog_degree(&a.rhs, limits)) {
                (Some(dl), Some(dr)) => dl == dr,
                (Some(_), None) => a.rhs == Expr::int(0),
                (None, Some(_)) => a.lhs == Expr::int(0),
                _ => false,
            };
        if is_simple_var_sign(a, &problem.variables) || is_homog_ineq {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }

    let (n_ge_orig, d_ge_orig) = Poly::rational_from_expr(ge_side, limits).ok()?;
    let (n_le_orig, d_le_orig) = Poly::rational_from_expr(le_side, limits).ok()?;
    let orig_diff = n_ge_orig
        .mul(&d_le_orig, limits)
        .ok()?
        .sub(&n_le_orig.mul(&d_ge_orig, limits).ok()?, limits)
        .ok()?;
    let orig_den = d_ge_orig.mul(&d_le_orig, limits).ok()?;

    for (assump_idx, p_small, p_big, ds, db) in candidates {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let assump_poly = p_big.sub(&p_small, limits).ok()?;
        let ratio_le_1 = Expr::mk_div(p_small.to_expr(), p_big.to_expr());
        let ratio_ge_1 = Expr::mk_div(p_big.to_expr(), p_small.to_expr());

        // Generate candidate strengthened homogeneous pairs `(hom_ge, hom_le)` such that
        // `hom_ge >= hom_le` implies `ge_side >= le_side` under `p_small <= p_big`.
        let mut pair_cands: Vec<(Expr, Expr)> = Vec::new();

        // Case 1: `P(x) <= C` (`ds >= 1, db == 0`):
        // - replace constants in positive numerators of `ge_side` by `* (P/C)`
        // - replace constants in positive denominators of `le_side` by `* (P/C)`
        if ds >= 1 && db == 0 {
            let h_ge = replace_const_in_deg_sum(ge_side, ds, &ratio_le_1, limits);
            if h_ge != *ge_side {
                pair_cands.push((h_ge, le_side.clone()));
            }
            let h_le = replace_const_in_denom_sum(le_side, ds, &ratio_le_1, limits);
            if h_le != *le_side {
                pair_cands.push((ge_side.clone(), h_le));
            }
        }
        // Case 2: `C <= P(x)` (`ds == 0, db >= 1`):
        // - replace constants in positive denominators of `ge_side` by `* (P/C)`
        // - replace constants in positive numerators of `le_side` by `* (P/C)`
        if ds == 0 && db >= 1 {
            let h_ge = replace_const_in_denom_sum(ge_side, db, &ratio_ge_1, limits);
            if h_ge != *ge_side {
                pair_cands.push((h_ge, le_side.clone()));
            }
            let h_le = replace_const_in_deg_sum(le_side, db, &ratio_ge_1, limits);
            if h_le != *le_side {
                pair_cands.push((ge_side.clone(), h_le));
            }
        }
        // Case 3: Both sides already homogeneous of different degrees `dg != dl`:
        if let (Some(dg), Some(dl)) = (homog_degree(ge_side, limits), homog_degree(le_side, limits))
            && dg != dl
        {
            let delta = db as i32 - ds as i32; // nonzero
            if (dg - dl) % delta == 0 {
                let m = (dg - dl) / delta;
                if (1..=2).contains(&m) {
                    // `dg - dl == m * (db - ds)` => `ge * (p_small/p_big)^m` has deg `dl`
                    // AND `ge * (p_small/p_big)^m <= ge`!
                    let scaled_ge = Expr::mk_mul(
                        ge_side.clone(),
                        Expr::mk_pow(ratio_le_1.clone(), Expr::int(m as i64)),
                    );
                    pair_cands.push((scaled_ge, le_side.clone()));
                }
            }
        }

        for (hom_ge, hom_le) in pair_cands {
            let (Some(dhg), Some(dhl)) =
                (homog_degree(&hom_ge, limits), homog_degree(&hom_le, limits))
            else {
                continue;
            };
            if dhg != dhl {
                continue;
            }
            let homog_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: keep_assums.clone(),
                goal: Relation {
                    lhs: hom_ge.clone(),
                    op: RelOp::Ge,
                    rhs: hom_le.clone(),
                },
            };
            if find_counterexample(&homog_prob, 256).is_some() {
                continue;
            }
            let Some((n_hg, d_hg)) = Poly::rational_from_expr(&hom_ge, limits).ok() else {
                continue;
            };
            let Some((n_hl, d_hl)) = Poly::rational_from_expr(&hom_le, limits).ok() else {
                continue;
            };
            let Some(hom_diff) = n_hg.mul(&d_hl, limits).ok().and_then(|a| {
                d_hg.mul(&n_hl, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            }) else {
                continue;
            };
            let Some(hom_den) = d_hg.mul(&d_hl, limits).ok() else {
                continue;
            };
            // `gap_poly = hom_den * orig_diff - orig_den * hom_diff == Q * (p_big - p_small)`
            let Some(gap_poly) = hom_den.mul(&orig_diff, limits).ok().and_then(|a| {
                orig_den
                    .mul(&hom_diff, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            }) else {
                continue;
            };
            let Some(q_poly) = exact_poly_div(&gap_poly, &assump_poly, limits) else {
                continue;
            };
            // Quick check that `q_poly` is nonneg before running the full solver on `homog_prob`.
            let mut probe_b = CertBuilder::new(limits);
            probe_b.seed_assumptions(problem);
            let mut probe_budget = 4usize;
            let q_ok = probe_b.prove_pos(&q_poly.to_expr()).is_some()
                || probe_b.prove_nonneg(&q_poly.to_expr()).is_some()
                || {
                    let ob = proof::DomainObligation {
                        problem: Problem {
                            variables: problem.variables.clone(),
                            assumptions: keep_assums.clone(),
                            goal: Relation {
                                lhs: q_poly.to_expr(),
                                op: RelOp::Ge,
                                rhs: Expr::int(0),
                            },
                        },
                        required_sign: proof::Sign::Nonnegative,
                    };
                    prove_domain_obligation(&ob, &mut probe_budget, limits).is_some()
                };
            if !q_ok {
                continue;
            }

            let Some(homog_cert) = solve_homog_no_unit(&homog_prob, strategy, config, limits)
            else {
                continue;
            };

            if let Some(cert) =
                lift_case_split_cert(problem, &homog_cert, limits, &|leaf_prob, leaf_cert| {
                    let mut builder = CertBuilder::new(limits);
                    builder.seed_assumptions(leaf_prob);
                    let mut budget = 8usize;
                    let mut guard_helper = |obligation: &proof::DomainObligation| {
                        prove_domain_obligation(obligation, &mut budget, limits)
                    };
                    if !builder.guard_all_denominators_with(
                        leaf_prob,
                        &leaf_prob.goal.lhs,
                        &mut guard_helper,
                    ) || !builder.guard_all_denominators_with(
                        leaf_prob,
                        &leaf_prob.goal.rhs,
                        &mut guard_helper,
                    ) {
                        return None;
                    }
                    let q_nn = builder
                        .prove_pos(&q_poly.to_expr())
                        .or_else(|| builder.prove_nonneg(&q_poly.to_expr()))
                        .or_else(|| {
                            let ob = proof::DomainObligation {
                                problem: Problem {
                                    variables: leaf_prob.variables.clone(),
                                    assumptions: leaf_prob.assumptions.clone(),
                                    goal: Relation {
                                        lhs: q_poly.to_expr(),
                                        op: RelOp::Ge,
                                        rhs: Expr::int(0),
                                    },
                                },
                                required_sign: proof::Sign::Nonnegative,
                            };
                            let c = prove_domain_obligation(&ob, &mut budget, limits)?;
                            builder.import_domain_cert(&ob, &c)
                        })?;
                    let orig_den_pos = builder.prove_pos(&orig_den.to_expr())?;
                    let hom_den_pos = builder.prove_pos(&hom_den.to_expr())?;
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

                    let scaled_hom = builder.push_step(L0Rule::MulNonNeg(orig_den_pos, hom_concl));
                    let sum_step = builder.push_step(L0Rule::AddNonNeg(scaled_hom, gap_ge));
                    let target_prod = hom_den.mul(&orig_diff, limits).ok()?;
                    let aligned = builder.push_step(L0Rule::PolyIdentity {
                        target: target_prod.to_expr(),
                        base: Some(sum_step),
                        ideal_terms: vec![],
                    });
                    let concl = builder.push_step(L0Rule::DivPosFactor {
                        product_step: aligned,
                        pos_factor_step: hom_den_pos,
                        quotient: orig_diff.to_expr(),
                    });
                    let cert = builder.finish(concl);
                    if verify_proof(leaf_prob, &cert, limits).is_ok() {
                        return Some(cert);
                    }
                    None
                })
            {
                return Some(cert);
            }
        }
    }
    None
}

/// Factor a homogeneous denominator polynomial `p` in `<= 3` variables by extracting monomial
/// factors and `(v_i + v_j)` linear factors so expression-level homogenization exposes shared
/// cyclic factors like `(a + b) * (a + c)` for LCM clearing!
fn factor_homog_denom_expr(p: &Poly, vars: &[String], limits: PolyLimits) -> Expr {
    if p.degree() < 2 || vars.len() > 3 {
        return p.to_expr();
    }
    let mut rem = p.clone();
    let mut factors: Vec<Expr> = Vec::new();
    for v in vars {
        let vp = Poly::var(v);
        while rem.degree() >= 2
            && let Some(q) = exact_poly_div(&rem, &vp, limits)
        {
            factors.push(Expr::Var(v.clone()));
            rem = q;
        }
    }
    for i in 0..vars.len() {
        for j in (i + 1)..vars.len() {
            if let Ok(sum_p) = Poly::var(&vars[i]).add(&Poly::var(&vars[j]), limits) {
                while rem.degree() >= 2
                    && let Some(q) = exact_poly_div(&rem, &sum_p, limits)
                {
                    factors.push(Expr::mk_add(
                        Expr::Var(vars[i].clone()),
                        Expr::Var(vars[j].clone()),
                    ));
                    rem = q;
                }
            }
        }
    }
    if factors.is_empty() {
        return p.to_expr();
    }
    if rem != Poly::one() {
        factors.push(rem.to_expr());
    }
    factors
        .into_iter()
        .reduce(Expr::mk_mul)
        .unwrap_or_else(|| p.to_expr())
}

/// Homogenize a polynomial `p` by multiplying lower-degree monomials by `(P_high / P_low)^k`
/// where `deg(P_high) - deg(P_low) = delta > 0`.
/// Returns `Some(expr)` when every monomial's degree deficit is a multiple of `delta`.
fn homogenize_poly_with_pair(
    p: &Poly,
    p_high: &Poly,
    p_low: &Poly,
    delta: u32,
    vars: &[String],
    factor_denom: bool,
    limits: PolyLimits,
) -> Option<Expr> {
    if p.is_zero() || p.is_homogeneous().is_some() {
        return Some(if factor_denom {
            factor_homog_denom_expr(p, vars, limits)
        } else {
            p.to_expr()
        });
    }
    let max_d = p.degree();
    let mut max_steps = 0u32;
    for m in p.terms().keys() {
        let diff = max_d - m.degree();
        if !diff.is_multiple_of(delta) {
            return None;
        }
        max_steps = max_steps.max(diff / delta);
    }
    if max_steps == 0 || max_steps > 3 {
        return None;
    }
    // Multiply `p` by `P_low^max_steps`, replacing each term `c*m` with
    // `c * m * P_high^steps * P_low^(max_steps - steps)` so the numerator is a pure homogeneous Poly!
    let mut num_poly = Poly::zero();
    for (m, c) in p.terms() {
        let steps = (max_d - m.degree()) / delta;
        let mut term = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            term = term.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
        }
        if steps > 0 {
            term = term.mul(&p_high.pow(steps, limits).ok()?, limits).ok()?;
        }
        let low_pow = max_steps - steps;
        if low_pow > 0 {
            term = term.mul(&p_low.pow(low_pow, limits).ok()?, limits).ok()?;
        }
        num_poly = num_poly.add(&term, limits).ok()?;
    }
    let den_poly = p_low.pow(max_steps, limits).ok()?;
    let num_expr = if factor_denom {
        factor_homog_denom_expr(&num_poly, vars, limits)
    } else {
        num_poly.to_expr()
    };
    if let Some(c_den) = den_poly.as_constant() {
        if c_den.is_one() {
            Some(num_expr)
        } else {
            Some(Expr::mk_div(num_expr, Expr::Num(c_den)))
        }
    } else {
        Some(Expr::mk_div(num_expr, den_poly.to_expr()))
    }
}

/// Recursively homogenize an inhomogeneous rational expression AST using `P_high = P_low`
/// (`deg(P_high) - deg(P_low) = delta > 0`).
fn homogenize_expr_with_pair(
    e: &Expr,
    p_high: &Poly,
    p_low: &Poly,
    delta: u32,
    vars: &[String],
    is_denom: bool,
    limits: PolyLimits,
) -> Option<Expr> {
    if e.denominators().is_empty()
        && let Ok(p) = Poly::from_expr(e, limits)
    {
        return homogenize_poly_with_pair(&p, p_high, p_low, delta, vars, is_denom, limits);
    }
    match e {
        Expr::Add(a, b) => {
            let ha = homogenize_expr_with_pair(a, p_high, p_low, delta, vars, false, limits)?;
            let hb = homogenize_expr_with_pair(b, p_high, p_low, delta, vars, false, limits)?;
            let da = homog_degree(&ha, limits)?;
            let db = homog_degree(&hb, limits)?;
            if da == db {
                Some(Expr::mk_add(ha, hb))
            } else {
                let diff = (da - db).abs();
                if diff % (delta as i32) != 0 {
                    return None;
                }
                let m = (diff / (delta as i32)) as u32;
                if m > 2 {
                    return None;
                }
                let ratio = Expr::mk_pow(
                    Expr::mk_div(p_high.to_expr(), p_low.to_expr()),
                    Expr::int(m as i64),
                );
                if da < db {
                    Some(Expr::mk_add(Expr::mk_mul(ha, ratio), hb))
                } else {
                    Some(Expr::mk_add(ha, Expr::mk_mul(hb, ratio)))
                }
            }
        }
        Expr::Sub(a, b) => {
            let ha = homogenize_expr_with_pair(a, p_high, p_low, delta, vars, false, limits)?;
            let hb = homogenize_expr_with_pair(b, p_high, p_low, delta, vars, false, limits)?;
            let da = homog_degree(&ha, limits)?;
            let db = homog_degree(&hb, limits)?;
            if da == db {
                Some(Expr::mk_sub(ha, hb))
            } else {
                let diff = (da - db).abs();
                if diff % (delta as i32) != 0 {
                    return None;
                }
                let m = (diff / (delta as i32)) as u32;
                if m > 2 {
                    return None;
                }
                let ratio = Expr::mk_pow(
                    Expr::mk_div(p_high.to_expr(), p_low.to_expr()),
                    Expr::int(m as i64),
                );
                if da < db {
                    Some(Expr::mk_sub(Expr::mk_mul(ha, ratio), hb))
                } else {
                    Some(Expr::mk_sub(ha, Expr::mk_mul(hb, ratio)))
                }
            }
        }
        Expr::Neg(a) => Some(Expr::mk_neg(homogenize_expr_with_pair(
            a, p_high, p_low, delta, vars, is_denom, limits,
        )?)),
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            homogenize_expr_with_pair(a, p_high, p_low, delta, vars, is_denom, limits)?,
            homogenize_expr_with_pair(b, p_high, p_low, delta, vars, is_denom, limits)?,
        )),
        Expr::Div(a, b) => {
            let ha = homogenize_expr_with_pair(a, p_high, p_low, delta, vars, false, limits)?;
            let hb = homogenize_expr_with_pair(b, p_high, p_low, delta, vars, true, limits)?;
            // Flatten nested divisions `A / (B / C) -> (A * C) / B` and `(A / B) / C -> A / (B * C)`
            // so rational-sum tactics (`radon_titu`, `titu_cauchy`, `symmetry_sos`) see clean polynomial denominators.
            match (ha, hb) {
                (num, Expr::Div(d_num, d_den)) => Some(Expr::mk_div(
                    Expr::mk_mul(num, d_den.as_ref().clone()),
                    d_num.as_ref().clone(),
                )),
                (Expr::Div(n_num, n_den), den) => Some(Expr::mk_div(
                    n_num.as_ref().clone(),
                    Expr::mk_mul(n_den.as_ref().clone(), den),
                )),
                (num, den) => Some(Expr::mk_div(num, den)),
            }
        }
        Expr::Pow(base, exp) => Some(Expr::mk_pow(
            homogenize_expr_with_pair(base, p_high, p_low, delta, vars, is_denom, limits)?,
            exp.as_ref().clone(),
        )),
        _ => None,
    }
}

/// Expression-level equality-constraint homogenization:
/// Given ANY equality assumption clearing to `P_high = P_low` with both nonzero homogeneous and
/// `deg(P_high) - deg(P_low) = delta in 1..=4` (e.g. `a+b+c = 1`, `a+b+c = 3`, `ab+bc+ca = 1`,
/// `a^2+b^2+c^2 = 3`, `abc = 1`, `a^3+b^3+c^3+abc = 4`, `a+b+c = abc`, `1/a+1/b+1/c = 1`),
/// homogenizes EVERY inhomogeneous sub-expression in the goal (factoring 3-var denominators like
/// `a^2 + ab + ac + bc -> (a+b)*(a+c)`), proves the homogeneous goal without `HomogUnit`, and
/// links back in pure L0 via `PolyIdentity` + `DivPosFactor`.
pub fn prove_via_expr_eq_homog(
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
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    // Skip if BOTH sides are already homogeneous of the SAME degree (`drop_unused_constraints` handles that).
    if let (Some(dl), Some(dr)) = (
        homog_degree(&problem.goal.lhs, limits),
        homog_degree(&problem.goal.rhs, limits),
    ) && dl == dr
    {
        return None;
    }

    let mut eq_cands: Vec<(usize, Poly, Poly, u32, Poly)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok((nl, dla)), Ok((nr, dra))) = (
            Poly::rational_from_expr(&a.lhs, limits),
            Poly::rational_from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let (Ok(p1), Ok(p2)) = (nl.mul(&dra, limits), nr.mul(&dla, limits)) else {
            continue;
        };
        let Ok(eq_poly) = p1.sub(&p2, limits) else {
            continue;
        };
        if p1.is_zero() || p2.is_zero() {
            // Also detect `S - K = 0` when RHS was `0` (e.g. `a + b + c - 3 = 0`).
            let const_c = eq_poly
                .terms()
                .get(&expr::Monomial::one())
                .cloned()
                .unwrap_or_else(BigRational::zero);
            if !const_c.is_zero() {
                let (norm, k_val) = if const_c.is_negative() {
                    (eq_poly.clone(), -const_c)
                } else {
                    (eq_poly.neg(), const_c)
                };
                if let Ok(s_poly) = norm.add(&Poly::constant(k_val.clone()), limits)
                    && let Some(d) = s_poly.is_homogeneous()
                    && (1..=4).contains(&d)
                {
                    eq_cands.push((idx, s_poly, Poly::constant(k_val), d, eq_poly));
                }
            }
            continue;
        }
        if let (Some(d1), Some(d2)) = (p1.is_homogeneous(), p2.is_homogeneous())
            && d1 != d2
        {
            let (ph, pl, delta) = if d1 > d2 {
                (p1, p2, d1 - d2)
            } else {
                (p2, p1, d2 - d1)
            };
            if (1..=4).contains(&delta) {
                eq_cands.push((idx, ph, pl, delta, eq_poly));
            }
        }
    }
    if eq_cands.is_empty() {
        return None;
    }

    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let is_homog_ineq = matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && !a.lhs.has_transcendental()
            && !a.rhs.has_transcendental()
            && match (homog_degree(&a.lhs, limits), homog_degree(&a.rhs, limits)) {
                (Some(dl), Some(dr)) => dl == dr,
                (Some(_), None) => a.rhs == Expr::int(0),
                (None, Some(_)) => a.lhs == Expr::int(0),
                _ => false,
            };
        if is_simple_var_sign(a, &problem.variables) || is_homog_ineq {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }

    let (nl, dl_g) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr_g) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_den = dl_g.mul(&dr_g, limits).ok()?;
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let orig_diff = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => nl
            .mul(&dr_g, limits)
            .ok()?
            .sub(&nr.mul(&dl_g, limits).ok()?, limits)
            .ok()?,
        RelOp::Le | RelOp::Lt => nr
            .mul(&dl_g, limits)
            .ok()?
            .sub(&nl.mul(&dr_g, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };

    for (assump_idx, p_high, p_low, delta, eq_poly) in eq_cands {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let Some(mut hom_l) = homogenize_expr_with_pair(
            &problem.goal.lhs,
            &p_high,
            &p_low,
            delta,
            &problem.variables,
            false,
            limits,
        ) else {
            continue;
        };
        let Some(mut hom_r) = homogenize_expr_with_pair(
            &problem.goal.rhs,
            &p_high,
            &p_low,
            delta,
            &problem.variables,
            false,
            limits,
        ) else {
            continue;
        };
        let (Some(dl), Some(dr)) = (homog_degree(&hom_l, limits), homog_degree(&hom_r, limits))
        else {
            continue;
        };
        if dl != dr {
            let diff = (dl - dr).abs();
            if diff % (delta as i32) != 0 {
                continue;
            }
            let m = (diff / (delta as i32)) as u32;
            if m == 0 || m > 3 {
                continue;
            }
            let ratio_up = Expr::mk_pow(
                Expr::mk_div(p_high.to_expr(), p_low.to_expr()),
                Expr::int(m as i64),
            );
            if dl < dr {
                hom_l = Expr::mk_mul(hom_l, ratio_up);
            } else {
                hom_r = Expr::mk_mul(hom_r, ratio_up);
            }
        }
        if hom_l == problem.goal.lhs && hom_r == problem.goal.rhs {
            continue;
        }

        let homog_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: keep_assums.clone(),
            goal: Relation {
                lhs: hom_l.clone(),
                op: problem.goal.op,
                rhs: hom_r.clone(),
            },
        };
        if find_counterexample(&homog_prob, 256).is_some() {
            continue;
        }

        let Some((nhl, dhl)) = Poly::rational_from_expr(&hom_l, limits).ok() else {
            continue;
        };
        let Some((nhr, dhr)) = Poly::rational_from_expr(&hom_r, limits).ok() else {
            continue;
        };
        let Some(hom_den) = dhl.mul(&dhr, limits).ok() else {
            continue;
        };
        let Some(hom_diff) = (match problem.goal.op {
            RelOp::Ge | RelOp::Gt => nhl.mul(&dhr, limits).ok().and_then(|a| {
                nhr.mul(&dhl, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            }),
            RelOp::Le | RelOp::Lt => nhr.mul(&dhl, limits).ok().and_then(|a| {
                nhl.mul(&dhr, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            }),
            _ => None,
        }) else {
            continue;
        };
        let Some(target_prod) = hom_den.mul(&orig_diff, limits).ok() else {
            continue;
        };
        let Some(scaled_hom_poly) = orig_den.mul(&hom_diff, limits).ok() else {
            continue;
        };
        let Some(gap) = target_prod.sub(&scaled_hom_poly, limits).ok() else {
            continue;
        };
        let Some(h_ideal) = exact_poly_div(&gap, &eq_poly, limits) else {
            continue;
        };

        let Some(homog_cert) = ({
            let _sub_guard =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(800));
            solve_homog_no_unit(&homog_prob, strategy, config, limits)
        }) else {
            continue;
        };

        if let Some(cert) =
            lift_case_split_cert(problem, &homog_cert, limits, &|leaf_prob, leaf_cert| {
                let mut builder = CertBuilder::new(limits);
                builder.seed_assumptions(leaf_prob);
                let mut budget = 8usize;
                let mut guard_helper = |obligation: &proof::DomainObligation| {
                    prove_domain_obligation(obligation, &mut budget, limits)
                };
                if !builder.guard_all_denominators_with(
                    leaf_prob,
                    &leaf_prob.goal.lhs,
                    &mut guard_helper,
                ) || !builder.guard_all_denominators_with(
                    leaf_prob,
                    &leaf_prob.goal.rhs,
                    &mut guard_helper,
                ) {
                    return None;
                }
                let eq_step = builder.push_step(L0Rule::Assume(assump_idx));
                let orig_den_pos = builder.prove_pos(&orig_den.to_expr())?;
                let hom_den_pos = builder.prove_pos(&hom_den.to_expr()).or_else(|| {
                    let ob = proof::DomainObligation {
                        problem: Problem {
                            variables: leaf_prob.variables.clone(),
                            assumptions: leaf_prob.assumptions.clone(),
                            goal: Relation {
                                lhs: hom_den.to_expr(),
                                op: RelOp::Gt,
                                rhs: Expr::int(0),
                            },
                        },
                        required_sign: proof::Sign::Positive,
                    };
                    let c = prove_domain_obligation(&ob, &mut budget, limits)?;
                    builder.import_domain_cert(&ob, &c)
                })?;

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

                let scaled_hom = if is_strict {
                    builder.push_step(L0Rule::MulPos(orig_den_pos, hom_concl))
                } else {
                    builder.push_step(L0Rule::MulNonNeg(orig_den_pos, hom_concl))
                };
                let prod_step = builder.push_step(L0Rule::PolyIdentity {
                    target: target_prod.to_expr(),
                    base: Some(scaled_hom),
                    ideal_terms: vec![(h_ideal.to_expr(), eq_step)],
                });
                let concl = builder.push_step(L0Rule::DivPosFactor {
                    product_step: prod_step,
                    pos_factor_step: hom_den_pos,
                    quotient: orig_diff.to_expr(),
                });
                let cert = builder.finish(concl);
                if verify_proof(leaf_prob, &cert, limits).is_ok() {
                    return Some(cert);
                }
                None
            })
        {
            return Some(cert);
        }
    }
    None
}

/// Linear equality elimination for 2- and 3-variable constrained polynomial/rational inequalities
/// (e.g. `x + y = k`, `a + b + c = k` where eliminating one variable drops dimension to 1 or 2).
pub fn prove_via_linear_eq_elim(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !(2..=3).contains(&problem.variables.len()) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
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

    // Find a linear equality assumption `c_k * v_k + rest = 0` (`deg == 1`, `num_terms >= 2`).
    let mut found: Option<(usize, String, Expr, Poly)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(eq_p) = pl.sub(&pr, limits) else {
            continue;
        };
        if eq_p.degree() != 1 || eq_p.num_terms() < 2 {
            continue;
        }
        // Pick the last variable appearing in `eq_p`.
        for v in problem.variables.iter().rev() {
            if let Some(cv) = eq_p.terms().get(&expr::Monomial::var(v))
                && !cv.is_zero()
            {
                let rest = eq_p.sub(&Poly::var(v).scale(cv), limits).ok()?;
                let replacement = rest.scale(&(-cv.recip())).to_expr();
                found = Some((idx, v.clone(), replacement, eq_p));
                break;
            }
        }
        if found.is_some() {
            break;
        }
    }
    let (eq_idx, elim_var, repl_expr, eq_poly) = found?;
    let mut sub = BTreeMap::new();
    sub.insert(elim_var.clone(), repl_expr);

    let rem_vars: Vec<String> = problem
        .variables
        .iter()
        .filter(|v| *v != &elim_var)
        .cloned()
        .collect();
    if rem_vars.is_empty() {
        return None;
    }

    let mut sub_assumps: Vec<Relation> = Vec::new();
    let mut assum_orig_idx: Vec<usize> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if idx == eq_idx || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        sub_assumps.push(Relation {
            lhs: a.lhs.substitute(&sub),
            op: a.op,
            rhs: a.rhs.substitute(&sub),
        });
        assum_orig_idx.push(idx);
    }
    let sub_goal = Relation {
        lhs: problem.goal.lhs.substitute(&sub),
        op: problem.goal.op,
        rhs: problem.goal.rhs.substitute(&sub),
    };
    let sub_prob = Problem {
        variables: rem_vars,
        assumptions: sub_assumps,
        goal: sub_goal.clone(),
    };

    let sub_cert = crate::sos::prove_inequality_sos_no_homog(
        &sub_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    )?;
    if !sub_cert.radical_lifts.is_empty()
        || sub_cert.homogenization.is_some()
        || sub_cert.case_split.is_some()
    {
        return None;
    }

    // Link back in pure L0: replay every assumption of `sub_prob` modulo `eq_poly = 0`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut budget, limits)
    };
    if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut guard_helper)
    {
        return None;
    }
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Precompute replacement step for each assumption index `j` of `sub_prob`.
    let mut mapped_assump_steps: Vec<Option<usize>> =
        Vec::with_capacity(sub_prob.assumptions.len());
    for (j, sa) in sub_prob.assumptions.iter().enumerate() {
        let orig_i = assum_orig_idx[j];
        let oa = &problem.assumptions[orig_i];
        if !oa.lhs.denominators().is_empty()
            || !oa.rhs.denominators().is_empty()
            || !sa.lhs.denominators().is_empty()
            || !sa.rhs.denominators().is_empty()
        {
            mapped_assump_steps.push(None);
            continue;
        }
        let (Ok(ol), Ok(or), Ok(sl), Ok(sr)) = (
            Poly::from_expr(&oa.lhs, limits),
            Poly::from_expr(&oa.rhs, limits),
            Poly::from_expr(&sa.lhs, limits),
            Poly::from_expr(&sa.rhs, limits),
        ) else {
            mapped_assump_steps.push(None);
            continue;
        };
        let (od, sd) = match oa.op {
            RelOp::Le | RelOp::Lt => (or.sub(&ol, limits).ok()?, sr.sub(&sl, limits).ok()?),
            _ => (ol.sub(&or, limits).ok()?, sl.sub(&sr, limits).ok()?),
        };
        let diff = sd.sub(&od, limits).ok()?;
        if let Some(q) = exact_poly_div(&diff, &eq_poly, limits) {
            let base = builder.push_step(L0Rule::Assume(orig_i));
            let s = builder.push_step(L0Rule::PolyIdentity {
                target: sd.to_expr(),
                base: Some(base),
                ideal_terms: vec![(q.to_expr(), eq_step)],
            });
            mapped_assump_steps.push(Some(s));
        } else {
            mapped_assump_steps.push(None);
        }
    }

    // Splice `sub_cert`, redirecting `Assume(j)` to `mapped_assump_steps[j]`.
    let offset = builder.steps.len();
    for rule in &sub_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                let target_step = (*mapped_assump_steps.get(*j)?)?;
                let sa = &sub_prob.assumptions[*j];
                let (sl, sr) = (
                    Poly::from_expr(&sa.lhs, limits).ok()?,
                    Poly::from_expr(&sa.rhs, limits).ok()?,
                );
                let sd = match sa.op {
                    RelOp::Le | RelOp::Lt => sr.sub(&sl, limits).ok()?,
                    _ => sl.sub(&sr, limits).ok()?,
                };
                L0Rule::PolyIdentity {
                    target: sd.to_expr(),
                    base: Some(target_step),
                    ideal_terms: vec![],
                }
            }
            other => shift_rule(other, offset),
        };
        builder.push_step(mapped);
    }
    let sub_concl = sub_cert.conclusion + offset;

    // Link `sub_goal` polynomial to `problem.goal` polynomial modulo `eq_poly = 0`!
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_den = dl.mul(&dr, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le | RelOp::Lt => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let (snl, sdl) = Poly::rational_from_expr(&sub_goal.lhs, limits).ok()?;
    let (snr, sdr) = Poly::rational_from_expr(&sub_goal.rhs, limits).ok()?;
    let sub_den = sdl.mul(&sdr, limits).ok()?;
    let sub_diff = match sub_goal.op {
        RelOp::Ge | RelOp::Gt => snl
            .mul(&sdr, limits)
            .ok()?
            .sub(&snr.mul(&sdl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le | RelOp::Lt => snr
            .mul(&sdl, limits)
            .ok()?
            .sub(&snl.mul(&sdr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let target_prod = sub_den.mul(&orig_diff, limits).ok()?;
    let scaled_sub_poly = orig_den.mul(&sub_diff, limits).ok()?;
    let gap = target_prod.sub(&scaled_sub_poly, limits).ok()?;
    let h_ideal = exact_poly_div(&gap, &eq_poly, limits)?;
    let orig_den_pos = builder.prove_pos(&orig_den.to_expr())?;
    let sub_den_pos = builder.prove_pos(&sub_den.to_expr()).or_else(|| {
        let ob = proof::DomainObligation {
            problem: Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: sub_den.to_expr(),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            },
            required_sign: proof::Sign::Positive,
        };
        let c = prove_domain_obligation(&ob, &mut budget, limits)?;
        builder.import_domain_cert(&ob, &c)
    })?;
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let scaled_sub = if is_strict {
        builder.push_step(L0Rule::MulPos(orig_den_pos, sub_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(orig_den_pos, sub_concl))
    };
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: target_prod.to_expr(),
        base: Some(scaled_sub),
        ideal_terms: vec![(h_ideal.to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: sub_den_pos,
        quotient: orig_diff.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    let _ = strategy;
    None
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
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    if matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        && !problem.goal.lhs.has_radicals()
        && !problem.goal.rhs.has_radicals()
        && let Some(dl) = homog_degree(&problem.goal.lhs, limits)
        && let Some(dr) = homog_degree(&problem.goal.rhs, limits)
        && dl != dr
        && let Some(cert) = prove_via_rat_eq_homog_direct(problem, dl, dr, strategy, config, limits)
    {
        return Some(cert);
    }
    prove_via_deg2_odd_square_homog(problem, strategy, config, limits)
}

fn prove_via_rat_eq_homog_direct(
    problem: &Problem,
    dl: i32,
    dr: i32,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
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
    let mut has_nonstrict_var = false;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if is_simple_var_sign(a, &problem.variables) {
            if matches!(a.op, RelOp::Ge | RelOp::Le) {
                has_nonstrict_var = true;
            }
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }
    // When variables only have non-strict `>= 0` and `P_high = K > 0`, include `P_high > 0` in
    // `homog_prob` so denominators like `(8/5)*a^2 + b*c` stay provably positive (`567_neq_P22`)!
    let extra_ph_pos_idx: Option<usize> =
        if has_nonstrict_var && p_low.as_constant().is_some_and(|c| c.is_positive()) {
            let idx = keep_assums.len();
            keep_assums.push(Relation {
                lhs: p_high.to_expr(),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            });
            Some(idx)
        } else {
            None
        };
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
        let mut guard_budget = 8usize;
        let mut guard_helper = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut guard_budget, limits)
        };
        if !builder.guard_all_denominators_with(leaf_prob, &leaf_prob.goal.lhs, &mut guard_helper)
            || !builder.guard_all_denominators_with(
                leaf_prob,
                &leaf_prob.goal.rhs,
                &mut guard_helper,
            )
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
        if extra_ph_pos_idx.is_some() {
            // Sentinel index `usize::MAX` replaced with `ph_pos` below.
            leaf_index_map.push(usize::MAX);
        }
        for extra in problem.assumptions.len()..leaf_prob.assumptions.len() {
            leaf_index_map.push(extra);
        }
        let offset = builder.steps.len();
        for rule in &leaf_cert.steps {
            let mapped = match rule {
                L0Rule::Assume(i) => match leaf_index_map.get(*i).copied() {
                    Some(usize::MAX) => L0Rule::PolyIdentity {
                        target: p_high.to_expr(),
                        base: Some(ph_pos),
                        ideal_terms: vec![],
                    },
                    Some(orig_i) => L0Rule::Assume(orig_i),
                    None => return None,
                },
                other => shift_rule(other, offset),
            };
            builder.push_step(mapped);
        }
        for (g_expr, g_step) in &leaf_cert.denom_guards {
            builder.denom_guards.push((g_expr.clone(), g_step + offset));
        }
        let hom_concl = leaf_cert.conclusion + offset;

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

/// Pure-L0 Odd-Parity Squaring Homogenization for degree-2 positive equality constraints
/// `P_high(x) = K` (`K > 0`, e.g. `a*b + b*c + c*a = 1`, `a^2 + b^2 + c^2 = 1`, `a^2 + b^2 + c^2 = 14`).
/// Handles BOTH:
/// - Homogeneous odd-degree rational goals (`1/(a+b) + 1/(b+c) + 1/(c+a) >= 5/2`,
///   `a^5 + b^5/8 + c^5/27 >= 14`, including `Gt`/`Lt` and a constant `sqrt(d)` on one side), AND
/// - Mixed-odd-degree goals vs constant / `c*sqrt(d)` (`a + b + c - a*b*c <= 8*sqrt(3)/9`,
///   `a + b + c + 1/(a*b*c) >= 4*sqrt(3)`).
///
/// Squares both sides so every term has even degree, homogenizes every degree-`2*k` slice by
/// `(P_high / K)^(M - k)`, solves the resulting denominator-free homogeneous polynomial, and
/// links back in pure L0 via `NonNegSquareDiff` (+ `CaseSplit` when smaller side is unsigned).
fn prove_via_deg2_odd_square_homog(
    problem: &Problem,
    _strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (big_expr, small_expr) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Find a degree-2 homogeneous positive-constant equality `P_high = K` (`K > 0`).
    let mut found: Option<(usize, Poly, BigRational, Poly)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok((nl, dl)), Ok((nr, dr))) = (
            Poly::rational_from_expr(&a.lhs, limits),
            Poly::rational_from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        if dl != Poly::one() || dr != Poly::one() {
            continue;
        }
        let Ok(eq_poly) = nl.sub(&nr, limits) else {
            continue;
        };
        if nl.is_homogeneous() == Some(2)
            && let Some(k) = nr.as_constant()
            && k.is_positive()
        {
            found = Some((idx, nl, k, eq_poly));
            break;
        }
        if nr.is_homogeneous() == Some(2)
            && let Some(k) = nl.as_constant()
            && k.is_positive()
        {
            found = Some((idx, nr, k, eq_poly));
            break;
        }
    }
    let (assump_idx, p_high, k_const, eq_poly) = found?;

    // Lift at most one constant `sqrt(d)` (e.g. `8*sqrt(3)/9`, `4*sqrt(3)`, `9*sqrt(2)/4`).
    let mut probe_b = CertBuilder::new(limits);
    probe_b.seed_assumptions(problem);
    let mut g_bud = 12usize;
    let mut g_helper =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    let (mut lift_b, lifted_lhs, lifted_rhs) =
        proof::lift_roots_with(problem, limits, false, &mut g_helper)?;
    if lift_b.radical_lifts.len() > 1
        || lift_b
            .radical_lifts
            .iter()
            .any(|l| l.degree != 2 || !l.radicand.free_vars().is_empty())
        || lifted_lhs.has_radicals()
        || lifted_rhs.has_radicals()
    {
        return None;
    }
    if !lift_b.guard_all_denominators_with(problem, &lifted_lhs, &mut g_helper)
        || !lift_b.guard_all_denominators_with(problem, &lifted_rhs, &mut g_helper)
    {
        return None;
    }
    let (lifted_big, lifted_small) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&lifted_lhs, &lifted_rhs),
        RelOp::Le | RelOp::Lt => (&lifted_rhs, &lifted_lhs),
        _ => return None,
    };
    let (nb0, db0) = Poly::rational_from_expr(lifted_big, limits).ok()?;
    let (ns0, ds0) = Poly::rational_from_expr(lifted_small, limits).ok()?;
    if db0.is_zero() || ds0.is_zero() {
        return None;
    }
    // If a single constant radical `r0` is mixed with rational terms on the same side
    // (e.g. `1/(a+b)+... >= sqrt(3) + ab/(a+b)+...`), isolate `r0` onto one side so squaring
    // produces ONLY even powers of `r0`!
    let (big_prod, small_prod, orig_diff_sign_flip) = if let Some(rl) = lift_b.radical_lifts.first()
    {
        let r_var = &rl.var;
        let diff_raw = nb0
            .mul(&ds0, limits)
            .ok()?
            .sub(&ns0.mul(&db0, limits).ok()?, limits)
            .ok()?;
        let mut rat_part = Poly::zero();
        let mut rad_part = Poly::zero();
        let mut clean_linear = true;
        for (m, c) in diff_raw.terms() {
            let er = m.powers().get(r_var).copied().unwrap_or(0);
            if er > 1 {
                clean_linear = false;
                break;
            }
            let mut mp = Poly::constant(c.clone());
            for (v, &pw) in m.powers() {
                mp = mp.mul(&Poly::var(v).pow(pw, limits).ok()?, limits).ok()?;
            }
            if er == 0 {
                rat_part = rat_part.add(&mp, limits).ok()?;
            } else {
                rad_part = rad_part.add(&mp, limits).ok()?;
            }
        }
        if clean_linear && !rat_part.is_zero() && !rad_part.is_zero() {
            // `diff_raw = rat_part + rad_part >= 0`:
            // if `rad_part` has predominantly negative terms -> `rat_part >= -rad_part`,
            // else `rad_part >= -rat_part`.
            let rad_pos_cnt = rad_part
                .terms()
                .values()
                .filter(|c| c.is_positive())
                .count();
            let rad_neg_cnt = rad_part
                .terms()
                .values()
                .filter(|c| c.is_negative())
                .count();
            if rad_neg_cnt >= rad_pos_cnt {
                (rat_part, rad_part.neg(), false)
            } else {
                (rad_part, rat_part.neg(), false)
            }
        } else {
            (
                nb0.mul(&ds0, limits).ok()?,
                ns0.mul(&db0, limits).ok()?,
                false,
            )
        }
    } else {
        (
            nb0.mul(&ds0, limits).ok()?,
            ns0.mul(&db0, limits).ok()?,
            false,
        )
    };
    let _ = orig_diff_sign_flip;

    // Reduce `(big_prod)^2 - (small_prod)^2` modulo constant radical `r0^2 = c_rad` if present.
    let mut sq_diff_poly = big_prod
        .pow(2, limits)
        .ok()?
        .sub(&small_prod.pow(2, limits).ok()?, limits)
        .ok()?;
    let mut rad_ideal_info: Option<(Poly, usize, Poly)> = None;
    if let Some(rl) = lift_b.radical_lifts.first().cloned() {
        let r_val = rl.radicand.eval_rational(&BTreeMap::new()).ok()?;
        let r_var = rl.var.clone();
        // Substitute `r_var^2 -> r_val`; bail if any odd power of `r_var` survives!
        let mut red = Poly::zero();
        for (m, c) in sq_diff_poly.terms() {
            let e = m.powers().get(&r_var).copied().unwrap_or(0);
            if !e.is_multiple_of(2) {
                return None;
            }
            let mut new_m = m.powers().clone();
            new_m.remove(&r_var);
            let scale = c * r_val.pow((e / 2) as i32);
            let mut mp = Poly::one();
            for (v, &pw) in &new_m {
                mp = mp.mul(&Poly::var(v).pow(pw, limits).ok()?, limits).ok()?;
            }
            red = red.add(&mp.scale(&scale), limits).ok()?;
        }
        let r_eq_poly = Poly::var(&r_var)
            .pow(2, limits)
            .ok()?
            .sub(&Poly::constant(r_val), limits)
            .ok()?;
        let gap = sq_diff_poly.sub(&red, limits).ok()?;
        let q_r = exact_poly_div(&gap, &r_eq_poly, limits)?;
        rad_ideal_info = Some((q_r, 0usize, r_eq_poly));
        sq_diff_poly = red;
    }

    // Require every term of `sq_diff_poly` to have EVEN degree (so `P_high / K` homogenizes it!),
    // and not already homogeneous (otherwise direct SOS/homog already handles it).
    if sq_diff_poly.is_zero() || sq_diff_poly.is_homogeneous().is_some() {
        return None;
    }
    let mut max_deg = 0u32;
    for m in sq_diff_poly.terms().keys() {
        let d = m.degree();
        if !d.is_multiple_of(2) {
            return None;
        }
        if d > max_deg {
            max_deg = d;
        }
    }
    if max_deg == 0 || max_deg > 12 {
        return None;
    }

    // Homogenize `sq_diff_poly` to homogeneous degree `max_deg`:
    // `hom_poly = sum_{d=2k} K^k * P_high^{(max_deg - 2k)/2} * slice_{2k}` (equals `K^{max_deg/2} * sq_diff_poly` mod `P_high - K`)!
    let mut by_deg: BTreeMap<u32, Poly> = BTreeMap::new();
    for (m, c) in sq_diff_poly.terms() {
        let d = m.degree();
        let mut mp = Poly::one();
        for (v, &pw) in m.powers() {
            mp = mp.mul(&Poly::var(v).pow(pw, limits).ok()?, limits).ok()?;
        }
        let entry = by_deg.entry(d).or_insert_with(Poly::zero);
        *entry = entry.add(&mp.scale(c), limits).ok()?;
    }
    let half_max = max_deg / 2;
    let mut hom_poly = Poly::zero();
    for (d, slice) in by_deg {
        let k_pow = d / 2;
        let p_pow = half_max - k_pow;
        let factor = p_high
            .pow(p_pow, limits)
            .ok()?
            .scale(&k_const.pow(k_pow as i32));
        hom_poly = hom_poly
            .add(&slice.mul(&factor, limits).ok()?, limits)
            .ok()?;
    }
    if hom_poly.is_zero() || hom_poly.is_homogeneous() != Some(max_deg) {
        return None;
    }

    // Check `K^{half_max} * sq_diff_poly - hom_poly` is exactly divisible by `eq_poly`.
    let k_scale = k_const.pow(half_max as i32);
    let scaled_sq_diff = sq_diff_poly.scale(&k_scale);
    let gap_eq = scaled_sq_diff.sub(&hom_poly, limits).ok()?;
    let h_ideal = exact_poly_div(&gap_eq, &eq_poly, limits)?;

    // Build denominator-free homogeneous problem on the original simple variable-sign assumptions.
    let mut keep_assums = Vec::new();
    let mut index_map = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        let is_homog_ineq = matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            && !a.lhs.has_radicals()
            && !a.rhs.has_radicals()
            && !a.lhs.has_transcendental()
            && !a.rhs.has_transcendental()
            && match (homog_degree(&a.lhs, limits), homog_degree(&a.rhs, limits)) {
                (Some(dl), Some(dr)) => dl == dr,
                (Some(_), None) => a.rhs == Expr::int(0),
                (None, Some(_)) => a.lhs == Expr::int(0),
                _ => false,
            };
        if is_simple_var_sign(a, &problem.variables) || is_homog_ineq {
            keep_assums.push(a.clone());
            index_map.push(idx);
        }
    }
    let homog_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: keep_assums,
        goal: Relation {
            lhs: hom_poly.to_expr(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    };
    if find_counterexample(&homog_prob, 256).is_some() {
        return None;
    }

    // Solve `homog_prob` quickly (Buffalo Way -> Symmetry SOS -> Sparse Newton SOS -> SOS, <= 1200ms).
    let homog_cert = {
        let _hg =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
        crate::buffalo::prove_via_buffalo_way(&homog_prob, false, limits)
            .or_else(|| crate::sos::prove_via_sparse_newton_sos(&homog_prob, limits))
            .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&homog_prob, limits))
            .or_else(|| {
                crate::sos::prove_inequality_sos_no_homog(
                    &homog_prob,
                    config.max_multiplier_degree,
                    max_deg.max(config.max_sos_degree),
                    config.max_sos_vars.max(homog_prob.variables.len()),
                    limits,
                )
            })
            .or_else(|| crate::buffalo::prove_via_buffalo_way(&homog_prob, true, limits))
    }?;
    if !homog_cert.radical_lifts.is_empty() || homog_cert.homogenization.is_some() {
        return None;
    }

    // Register lifted constant radical `r0 >= 0` in `lift_b` before checking sign of `big_prod`/`small_prod`.
    if let Some(rl) = lift_b.radical_lifts.first().cloned() {
        let r_nn = lift_b.push_step(L0Rule::RadicalNonNeg(0));
        lift_b.nonneg_steps.insert(Poly::var(&rl.var), r_nn);
    }
    // Determine whether `big_prod >= 0` is directly provable (or provable via domain SOS modulo `eq_poly`)
    // and whether `small_prod >= 0` is directly provable or needs a `CaseSplit` on `small_prod`.
    let big_nn_ok = lift_b.prove_nonneg(&big_prod.to_expr()).is_some()
        || (lift_b.radical_lifts.is_empty()
            || !big_prod
                .to_expr()
                .free_vars()
                .contains(&lift_b.radical_lifts[0].var))
            && {
                let mut b_bud = 4usize;
                let ob = proof::DomainObligation {
                    problem: Problem {
                        variables: problem.variables.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: Relation {
                            lhs: big_prod.to_expr(),
                            op: RelOp::Ge,
                            rhs: Expr::int(0),
                        },
                    },
                    required_sign: proof::Sign::Nonnegative,
                };
                crate::sos::prove_domain_obligation(&ob, &mut b_bud, limits).is_some()
            };
    if !big_nn_ok {
        return None;
    }
    let small_nn_direct = lift_b.prove_nonneg(&small_prod.to_expr()).is_some();
    let orig_target_poly = big_prod.sub(&small_prod, limits).ok()?;
    let need_case_split = !small_nn_direct && !is_strict;
    if !small_nn_direct && is_strict {
        return None;
    }

    // Helper to replay a single leaf (`leaf_prob` has `small_prod >= 0` either directly or as split assumption).
    let build_nonneg_leaf = |leaf_prob: &Problem,
                             leaf_cert: &ProofCert,
                             split_small_idx: Option<usize>|
     -> Option<ProofCert> {
        let mut g_b = 12usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_b, limits)
        };
        let (mut b, l_lhs, l_rhs) = proof::lift_roots_with(leaf_prob, limits, false, &mut gh)?;
        if !b.guard_all_denominators_with(leaf_prob, &l_lhs, &mut gh)
            || !b.guard_all_denominators_with(leaf_prob, &l_rhs, &mut gh)
        {
            return None;
        }
        let eq_step = b.push_step(L0Rule::Assume(assump_idx));
        let rad_eq_step = if let Some(rl) = b.radical_lifts.first().cloned() {
            let r_nn = b.push_step(L0Rule::RadicalNonNeg(0));
            b.nonneg_steps.insert(Poly::var(&rl.var), r_nn);
            Some(b.push_step(L0Rule::RadicalEq(0)))
        } else {
            None
        };
        let big_nn = b.prove_nonneg(&big_prod.to_expr())?;
        let small_nn = if let Some(sidx) = split_small_idx {
            b.push_step(L0Rule::Assume(sidx))
        } else {
            b.prove_nonneg(&small_prod.to_expr())?
        };
        let mut leaf_index_map = index_map.clone();
        let base_assump_len = if split_small_idx.is_some() {
            problem.assumptions.len() + 1
        } else {
            problem.assumptions.len()
        };
        for extra in base_assump_len..leaf_prob.assumptions.len() {
            leaf_index_map.push(extra);
        }
        let remapped = remap_cert_assumptions(leaf_cert, &leaf_index_map);
        let offset = b.steps.len();
        for rule in &remapped.steps {
            b.push_step(shift_rule(rule, offset));
        }
        for (g_e, g_s) in &remapped.denom_guards {
            b.denom_guards.push((g_e.clone(), g_s + offset));
        }
        let hom_concl = remapped.conclusion + offset;
        let scaled_step = b.push_step(L0Rule::PolyIdentity {
            target: scaled_sq_diff.to_expr(),
            base: Some(hom_concl),
            ideal_terms: vec![(h_ideal.to_expr(), eq_step)],
        });
        let k_pos = b.push_step(L0Rule::ConstPos(k_scale.clone()));
        let sq_red_step = b.push_step(L0Rule::DivPosFactor {
            product_step: scaled_step,
            pos_factor_step: k_pos,
            quotient: sq_diff_poly.to_expr(),
        });
        let full_sq_diff = big_prod
            .pow(2, limits)
            .ok()?
            .sub(&small_prod.pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff_step = if let (Some((q_r, _, _)), Some(re_s)) = (&rad_ideal_info, rad_eq_step) {
            b.push_step(L0Rule::PolyIdentity {
                target: full_sq_diff.to_expr(),
                base: Some(sq_red_step),
                ideal_terms: vec![(q_r.to_expr(), re_s)],
            })
        } else {
            sq_red_step
        };
        let diff_step = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: big_nn,
            rhs_nonneg: small_nn,
            sq_diff: sq_diff_step,
        });
        let concl = b.push_step(L0Rule::PolyIdentity {
            target: orig_target_poly.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        let cert = b.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    };

    if !need_case_split {
        return lift_case_split_cert(problem, &homog_cert, limits, &|leaf_prob, leaf_cert| {
            build_nonneg_leaf(leaf_prob, leaf_cert, None)
        });
    }

    // `CaseSplit` on `small_prod` (must be radical-free so split_expr is valid on `problem`).
    if small_expr.has_radicals()
        || big_expr.has_radicals()
            && !lift_b
                .radical_lifts
                .iter()
                .all(|l| l.radicand.free_vars().is_empty())
    {
        // Check `small_prod` uses only original variables.
        if !small_prod
            .to_expr()
            .free_vars()
            .iter()
            .all(|v| problem.variables.contains(v))
        {
            return None;
        }
    }
    let split_e = small_prod.to_expr();
    let split_idx = problem.assumptions.len();
    let mut pos_prob = problem.clone();
    pos_prob.assumptions.push(Relation {
        lhs: split_e.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let pos_branch =
        lift_case_split_cert(&pos_prob, &homog_cert, limits, &|leaf_prob, leaf_cert| {
            build_nonneg_leaf(leaf_prob, leaf_cert, Some(split_idx))
        })?;

    let mut neg_prob = problem.clone();
    neg_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(split_e.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let neg_branch = {
        let mut g_b = 12usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_b, limits)
        };
        let (mut bn, l_lhs, l_rhs) = proof::lift_roots_with(&neg_prob, limits, false, &mut gh)?;
        if !bn.guard_all_denominators_with(&neg_prob, &l_lhs, &mut gh)
            || !bn.guard_all_denominators_with(&neg_prob, &l_rhs, &mut gh)
        {
            return None;
        }
        if let Some(rl) = bn.radical_lifts.first().cloned() {
            let r_nn = bn.push_step(L0Rule::RadicalNonNeg(0));
            bn.nonneg_steps.insert(Poly::var(&rl.var), r_nn);
        }
        let big_nn = bn.prove_nonneg(&big_prod.to_expr())?;
        let neg_small = bn.push_step(L0Rule::Assume(split_idx));
        let sum_nn = bn.push_step(L0Rule::AddNonNeg(big_nn, neg_small));
        let concl = bn.push_step(L0Rule::PolyIdentity {
            target: orig_target_poly.to_expr(),
            base: Some(sum_nn),
            ideal_terms: vec![],
        });
        let cert = bn.finish(concl);
        verify_proof(&neg_prob, &cert, limits).ok()?;
        cert
    };

    let full = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(verify::CaseSplitCert {
            split_expr: split_e,
            nonneg_branch: Box::new(pos_branch),
            nonpos_branch: Box::new(neg_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &full, limits).is_ok() {
        return Some(full);
    }
    None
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
    let _sub_guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_secs(4));
    if homog_prob.variables.len() == 3
        && homog_prob.assumptions.len() >= 3
        && let Some(c) =
            crate::subst::prove_via_ravi_triangle_subst(homog_prob, strategy, config, limits)
        && !cert_has_homog_or_rad(&c)
    {
        return Some(c);
    }
    if let Some(c) = crate::sparse_sos::prove_via_symmetry_sos(homog_prob, limits)
        && !cert_has_homog_or_rad(&c)
    {
        return Some(c);
    }
    if let Some(c) = crate::buffalo::prove_via_buffalo_way(homog_prob, true, limits)
        && !cert_has_homog_or_rad(&c)
    {
        return Some(c);
    }
    if let Some(c) = crate::sos::prove_inequality_sos_no_homog(
        homog_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    ) {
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
    let max_iters = limits.max_monomials.clamp(4096, 32_768);
    for _ in 0..max_iters {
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

// ===========================================================================
// Wave 3b: Separable Tangent Line Method + Concave Chord + Factor-by-Factor Product
// ===========================================================================

/// Split a sum/difference `Expr` into signed additive terms `(term_expr, is_neg)`.
fn split_signed_terms(e: &Expr, neg: bool, out: &mut Vec<(Expr, bool)>) {
    match e {
        Expr::Add(a, b) => {
            split_signed_terms(a, neg, out);
            split_signed_terms(b, neg, out);
        }
        Expr::Sub(a, b) => {
            split_signed_terms(a, neg, out);
            split_signed_terms(b, !neg, out);
        }
        Expr::Neg(a) => split_signed_terms(a, !neg, out),
        Expr::Mul(a, b) => {
            // Distribute a rational constant over a sum: `c * (t1 + t2) -> c*t1 + c*t2`.
            if let Ok(c) = a.eval_rational(&BTreeMap::new()) {
                let mut inner = Vec::new();
                split_signed_terms(b, false, &mut inner);
                if inner.len() > 1 {
                    for (t, tneg) in inner {
                        out.push((Expr::mk_mul(Expr::Num(c.clone()), t), neg ^ tneg));
                    }
                    return;
                }
            }
            if let Ok(c) = b.eval_rational(&BTreeMap::new()) {
                let mut inner = Vec::new();
                split_signed_terms(a, false, &mut inner);
                if inner.len() > 1 {
                    for (t, tneg) in inner {
                        out.push((Expr::mk_mul(t, Expr::Num(c.clone())), neg ^ tneg));
                    }
                    return;
                }
            }
            out.push((e.clone(), neg));
        }
        _ => out.push((e.clone(), neg)),
    }
}

/// Decompose a rational expression `e` into a separable sum `const_part + sum_{v in vars} f_v(v)`
/// (returning `(const_part, Vec<(var, (num_poly, den_poly))>)`) where each `f_v` depends ONLY on `v`.
#[allow(clippy::type_complexity)]
fn decompose_separable_rat(
    e: &Expr,
    vars: &[String],
    limits: PolyLimits,
) -> Option<(BigRational, Vec<(Poly, Poly)>)> {
    if e.has_radicals() || e.has_transcendental() {
        return None;
    }
    let mut raw = Vec::new();
    split_signed_terms(e, false, &mut raw);
    let n = vars.len();
    let mut const_acc = BigRational::zero();
    let mut acc: Vec<(Poly, Poly)> = vec![(Poly::zero(), Poly::one()); n];
    let mut used = vec![false; n];
    for (t, neg) in raw {
        let fv = t.free_vars();
        if fv.is_empty() {
            let c = t.eval_rational(&BTreeMap::new()).ok()?;
            const_acc = if neg { const_acc - c } else { const_acc + c };
        } else if fv.len() == 1 {
            let v = fv.into_iter().next()?;
            let idx = vars.iter().position(|pv| pv == &v)?;
            let (mut np, dp) = Poly::rational_from_expr(&t, limits).ok()?;
            if neg {
                np = np.neg();
            }
            let (cur_n, cur_d) = &acc[idx];
            let new_n = cur_n
                .mul(&dp, limits)
                .ok()?
                .add(&np.mul(cur_d, limits).ok()?, limits)
                .ok()?;
            let new_d = cur_d.mul(&dp, limits).ok()?;
            acc[idx] = (new_n, new_d);
            used[idx] = true;
        } else {
            return None;
        }
    }
    if !used.iter().all(|&u| u) {
        return None;
    }
    Some((const_acc, acc))
}

/// Evaluate univariate rational function `N(t) / D(t)` and its derivative `(N'D - ND') / D^2` at `t0`.
fn eval_univar_rat_and_deriv(
    num: &Poly,
    den: &Poly,
    var: &str,
    t0: &BigRational,
) -> Option<(BigRational, BigRational)> {
    let eval_p_and_d = |p: &Poly| -> (BigRational, BigRational) {
        let mut val = BigRational::zero();
        let mut der = BigRational::zero();
        for (m, c) in p.terms() {
            let e = m.powers().get(var).copied().unwrap_or(0);
            if e == 0 {
                val += c;
            } else {
                let tp = t0.pow(e as i32);
                val += c * &tp;
                let tpm1 = t0.pow((e - 1) as i32);
                der += c * BigRational::from_integer(BigInt::from(e)) * tpm1;
            }
        }
        (val, der)
    };
    let (nv, nd) = eval_p_and_d(num);
    let (dv, dd) = eval_p_and_d(den);
    if dv.is_zero() {
        return None;
    }
    let val = &nv / &dv;
    let deriv = (&nd * &dv - &nv * &dd) / (&dv * &dv);
    Some((val, deriv))
}

/// Pure-L0 Separable Tangent Line Method + Concave Radical Chord:
/// 1. For separable `sum_i f_i(v_i) >= C` (or `<= C`) under a separable constraint
///    `sum_i g_i(v_i) = K` (or `>= K` / `<= K`, e.g. `sum v_i = 3`, `sum v_i^2 = 14`,
///    `sum 1/(v_i^2 - 1) = 1`): finds exact rational tangent points `(t_1, ..., t_n)` and common
///    Lagrange multiplier `lambda = f_i'(t_i) / g_i'(t_i)`, certifies each 1-variable tangent
///    `f_i(v_i) - f_i(t_i) - lambda*(g_i(v_i) - g_i(t_i)) >= 0` in pure L0 (using implied
///    `v_i < K` upper bounds when `sum v_i = K`), and sums them via `AddNonNeg` + `PolyIdentity`.
/// 2. Concave radical chord on `[0, S]`: for `sum v_i = S` (`v_i > 0` or `>= 0`) and
///    `sum sqrt(p*v_i + q) >= C` (or `> C`) with `p > 0, q > 0` and `(n-1)*sqrt(q) + sqrt(p*S + q) >= C`.
pub fn prove_via_separable_tangent_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }

    // Sub-path A: Concave radical chord `sum sqrt(p*v_i + q) >= C` (or `> C`) under `sum v_i = S`!
    if (problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals())
        && let Some(c) = prove_via_concave_sqrt_chord_l0(problem, limits)
    {
        return Some(c);
    }
    if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    // Normalize goal to `F(v) = sum_i f_i(v_i) + c_f >= 0` (or `> 0`).
    let goal_diff_expr = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone()),
        RelOp::Le | RelOp::Lt => Expr::mk_sub(problem.goal.rhs.clone(), problem.goal.lhs.clone()),
        _ => return None,
    };
    let (c_f, f_terms) = decompose_separable_rat(&goal_diff_expr, &problem.variables, limits)?;

    // Find a separable constraint `sum_i g_i(v_i) + c_g = 0` (or `>= 0` / `<= 0`).
    type SepConstr = (usize, RelOp, BigRational, Vec<(Poly, Poly)>);
    let mut constrs: Vec<SepConstr> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let a_expr = Expr::mk_sub(a.lhs.clone(), a.rhs.clone());
        if let Some((c_g, g_terms)) = decompose_separable_rat(&a_expr, &problem.variables, limits) {
            constrs.push((idx, a.op, c_g, g_terms));
        }
    }
    if constrs.is_empty() {
        return None;
    }

    let small_rats: Vec<BigRational> = vec![
        BigRational::new(BigInt::from(1), BigInt::from(4)),
        BigRational::new(BigInt::from(1), BigInt::from(3)),
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::new(BigInt::from(2), BigInt::from(3)),
        BigRational::new(BigInt::from(3), BigInt::from(4)),
        BigRational::from_integer(BigInt::from(1)),
        BigRational::new(BigInt::from(3), BigInt::from(2)),
        BigRational::from_integer(BigInt::from(2)),
        BigRational::from_integer(BigInt::from(3)),
        BigRational::from_integer(BigInt::from(4)),
        BigRational::from_integer(BigInt::from(5)),
    ];

    for (c_idx, c_op, c_g, g_terms) in constrs {
        // Build candidate rational tangent points `t_pts: Vec<Vec<BigRational>>`:
        // 1. Symmetric `t_i = t0` satisfying `sum g_i(t0) + c_g == 0`
        // 2. For `n == 3` asymmetric: `(t0, t1, t2)` from small positive integers/halves where `sum g_i(t_i) + c_g == 0` & `sum f_i(t_i) + c_f == 0`.
        let mut t_cands: Vec<Vec<BigRational>> = Vec::new();
        for t0 in &small_rats {
            let mut g_sum = c_g.clone();
            let mut ok = true;
            for (i, (gn, gd)) in g_terms.iter().enumerate() {
                if let Some((gv, _)) = eval_univar_rat_and_deriv(gn, gd, &problem.variables[i], t0)
                {
                    g_sum += gv;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && g_sum.is_zero() {
                t_cands.push(vec![t0.clone(); n]);
            }
        }
        // Also check direct linear-sum symmetric point `t0 = -c_g / sum_i coeff(g_i)`!
        if g_terms
            .iter()
            .all(|(gn, gd)| gd == &Poly::one() && gn.degree() == 1 && gn.num_terms() == 1)
        {
            let coeff_sum: BigRational = g_terms
                .iter()
                .filter_map(|(gn, _)| gn.terms().values().next().cloned())
                .sum();
            if !coeff_sum.is_zero() {
                let t0 = -&c_g / coeff_sum;
                if t0.is_positive() && !t_cands.iter().any(|p| p.iter().all(|x| x == &t0)) {
                    t_cands.push(vec![t0; n]);
                }
            }
        }
        // Also check 2-equal-1-different asymmetric points `(t0, t0, t1)` (e.g. `(1/2, 1/2, 2)` in `a+b+c=3`)
        // and general 3-var asymmetric points `(t0, t1, t2)` (e.g. `(1, 2, 3)` in `a^2+b^2+c^2=14`)!
        if n == 3 {
            let asym_vals: Vec<BigRational> = vec![
                BigRational::new(BigInt::from(1), BigInt::from(3)),
                BigRational::new(BigInt::from(1), BigInt::from(2)),
                BigRational::new(BigInt::from(2), BigInt::from(3)),
                BigRational::from_integer(BigInt::from(1)),
                BigRational::new(BigInt::from(3), BigInt::from(2)),
                BigRational::from_integer(BigInt::from(2)),
                BigRational::from_integer(BigInt::from(3)),
                BigRational::from_integer(BigInt::from(4)),
            ];
            'outer_asym: for t0 in &asym_vals {
                for t1 in &asym_vals {
                    for t2 in &asym_vals {
                        if t0 == t1 && t1 == t2 {
                            continue;
                        }
                        let pt = [t0, t1, t2];
                        let mut gs = c_g.clone();
                        let mut fs = c_f.clone();
                        let mut ok = true;
                        for i in 0..3 {
                            let Some((gv, _)) = eval_univar_rat_and_deriv(
                                &g_terms[i].0,
                                &g_terms[i].1,
                                &problem.variables[i],
                                pt[i],
                            ) else {
                                ok = false;
                                break;
                            };
                            let Some((fv, _)) = eval_univar_rat_and_deriv(
                                &f_terms[i].0,
                                &f_terms[i].1,
                                &problem.variables[i],
                                pt[i],
                            ) else {
                                ok = false;
                                break;
                            };
                            gs += gv;
                            fs += fv;
                        }
                        if ok && gs.is_zero() && fs.is_zero() {
                            let cand = vec![t0.clone(), t1.clone(), t2.clone()];
                            if !t_cands.contains(&cand) {
                                t_cands.push(cand);
                            }
                            if t_cands.len() >= 4 {
                                break 'outer_asym;
                            }
                        }
                    }
                }
            }
        }

        // Check whether constraint is `v_0 + ... + v_{n-1} = S` (giving implied upper bound `S - v_i > 0`!).
        let sum_vars_const: Option<BigRational> = if c_op == RelOp::Eq
            && g_terms
                .iter()
                .enumerate()
                .all(|(i, (gn, gd))| gd == &Poly::one() && *gn == Poly::var(&problem.variables[i]))
            && c_g.is_negative()
        {
            Some(-c_g.clone())
        } else if c_op == RelOp::Eq
            && g_terms.iter().enumerate().all(|(i, (gn, gd))| {
                gd == &Poly::one() && *gn == Poly::var(&problem.variables[i]).neg()
            })
            && c_g.is_positive()
        {
            Some(c_g.clone())
        } else {
            None
        };

        for t_pt in t_cands {
            // Compute common Lagrange multiplier `lambda = f_i'(t_i) / g_i'(t_i)`.
            let mut lambda_opt: Option<BigRational> = None;
            let mut f_vals = Vec::with_capacity(n);
            let mut g_vals = Vec::with_capacity(n);
            let mut match_ok = true;
            for i in 0..n {
                let Some((fv, fd)) = eval_univar_rat_and_deriv(
                    &f_terms[i].0,
                    &f_terms[i].1,
                    &problem.variables[i],
                    &t_pt[i],
                ) else {
                    match_ok = false;
                    break;
                };
                let Some((gv, gd)) = eval_univar_rat_and_deriv(
                    &g_terms[i].0,
                    &g_terms[i].1,
                    &problem.variables[i],
                    &t_pt[i],
                ) else {
                    match_ok = false;
                    break;
                };
                if gd.is_zero() {
                    match_ok = false;
                    break;
                }
                let lam = &fd / &gd;
                if let Some(ref prev_l) = lambda_opt {
                    if prev_l != &lam {
                        match_ok = false;
                        break;
                    }
                } else {
                    lambda_opt = Some(lam);
                }
                f_vals.push(fv);
                g_vals.push(gv);
            }
            if !match_ok {
                continue;
            }
            let Some(lambda) = lambda_opt else {
                continue;
            };
            // Check sign compatibility when constraint is an inequality (`>=` requires `lambda >= 0`, `<=` requires `lambda <= 0`).
            match c_op {
                RelOp::Eq => {}
                RelOp::Ge | RelOp::Gt => {
                    if lambda.is_negative() {
                        continue;
                    }
                }
                RelOp::Le | RelOp::Lt => {
                    if lambda.is_positive() {
                        continue;
                    }
                }
                _ => continue,
            }
            // Check slack `slack_c = c_f + sum f_vals - lambda * (c_g + sum g_vals) >= 0`.
            let f_sum: BigRational = f_vals.iter().cloned().sum();
            let g_sum: BigRational = g_vals.iter().cloned().sum();
            let slack_c = &c_f + &f_sum - &lambda * (&c_g + &g_sum);
            if slack_c.is_negative() || (is_strict && !slack_c.is_positive()) {
                continue;
            }

            // Build and prove each 1-variable tangent inequality `h_i(v_i) >= 0`!
            let mut builder = CertBuilder::new(limits);
            builder.seed_assumptions(problem);
            let mut g_bud = 12usize;
            let mut gh = |ob: &proof::DomainObligation| {
                crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
            };
            if !crate::sos::guard_all_denominators_nested(
                &mut builder,
                problem,
                &problem.goal.lhs,
                &mut gh,
                limits,
            ) || !crate::sos::guard_all_denominators_nested(
                &mut builder,
                problem,
                &problem.goal.rhs,
                &mut gh,
                limits,
            ) || !crate::sos::guard_all_denominators_nested(
                &mut builder,
                problem,
                &problem.assumptions[c_idx].lhs,
                &mut gh,
                limits,
            ) || !crate::sos::guard_all_denominators_nested(
                &mut builder,
                problem,
                &problem.assumptions[c_idx].rhs,
                &mut gh,
                limits,
            ) {
                continue;
            }
            // Check if all variables are positive/nonneg for implied `S - v_i >= 0`.
            let var_nn_steps: Option<Vec<usize>> = problem
                .variables
                .iter()
                .map(|v| {
                    builder
                        .prove_pos(&Expr::Var(v.clone()))
                        .or_else(|| builder.prove_nonneg(&Expr::Var(v.clone())))
                })
                .collect();

            let mut per_var_steps: Vec<(usize, Poly, Poly, usize)> = Vec::with_capacity(n); // (step_id, num_h_i, den_h_i, den_pos_step)
            let mut all_proved = true;
            for i in 0..n {
                let v = &problem.variables[i];
                let (fn_p, fd_p) = &f_terms[i];
                let (gn_p, gd_p) = &g_terms[i];
                let shift_c = &lambda * &g_vals[i] - &f_vals[i];
                // Cancel exact polynomial divisor if `fd_p | gd_p` or `gd_p | fd_p` (e.g. `(a+1) | (a^2-1)` in `1/(a+1)` vs `1/(a^2-1)`!).
                let (den_i, f_scale, g_scale) = if fd_p == gd_p {
                    (fd_p.clone(), Poly::one(), Poly::one())
                } else if let Some(q) = exact_poly_div(gd_p, fd_p, limits) {
                    (gd_p.clone(), q, Poly::one())
                } else if let Some(q) = exact_poly_div(fd_p, gd_p, limits) {
                    (fd_p.clone(), Poly::one(), q)
                } else if let Ok(prod_d) = fd_p.mul(gd_p, limits) {
                    (prod_d, gd_p.clone(), fd_p.clone())
                } else {
                    all_proved = false;
                    break;
                };
                let Ok(num_i) = fn_p
                    .mul(&f_scale, limits)
                    .and_then(|a| gn_p.mul(&g_scale, limits).map(|b| (a, b.scale(&lambda))))
                    .and_then(|(a, b)| a.sub(&b, limits))
                    .and_then(|ab| ab.add(&den_i.scale(&shift_c), limits))
                else {
                    all_proved = false;
                    break;
                };
                let den_i_pos = if den_i == Poly::one() {
                    builder.push_step(L0Rule::ConstPos(BigRational::one()))
                } else if let Some(s) = builder.prove_pos(&den_i.to_expr()) {
                    s
                } else {
                    let ob = proof::DomainObligation {
                        problem: Problem {
                            variables: problem.variables.clone(),
                            assumptions: problem.assumptions.clone(),
                            goal: Relation {
                                lhs: den_i.to_expr(),
                                op: RelOp::Gt,
                                rhs: Expr::int(0),
                            },
                        },
                        required_sign: proof::Sign::Positive,
                    };
                    if let Some(dc) = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)
                        && let Some(st) = builder.import_domain_cert(&ob, &dc)
                    {
                        st
                    } else {
                        all_proved = false;
                        break;
                    }
                };
                // Collect 1-variable assumptions involving only `v` (plus optional `S - v >= 0`).
                let mut v_assumps: Vec<Relation> = Vec::new();
                let mut v_assump_steps: Vec<usize> = Vec::new();
                for (orig_j, a) in problem.assumptions.iter().enumerate() {
                    if a.lhs.has_radicals() || a.rhs.has_radicals() {
                        continue;
                    }
                    let mut fvs = a.lhs.free_vars();
                    fvs.extend(a.rhs.free_vars());
                    if fvs.len() == 1 && fvs.contains(v) {
                        v_assumps.push(a.clone());
                        v_assump_steps.push(builder.push_step(L0Rule::Assume(orig_j)));
                    }
                }
                if let (Some(s_const), Some(vnn)) = (&sum_vars_const, &var_nn_steps) {
                    // Derive `S - v_i >= 0` from `sum_{j != i} v_j >= 0` and `sum v_j = S`!
                    let mut other_sum: Option<usize> = None;
                    for (j, &s_j) in vnn.iter().enumerate() {
                        if j != i {
                            other_sum = Some(match other_sum {
                                None => s_j,
                                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, s_j)),
                            });
                        }
                    }
                    if let Some(os) = other_sum {
                        let c_step = builder.push_step(L0Rule::Assume(c_idx));
                        let sign_eq = if g_terms[0].0 == Poly::var(&problem.variables[0]) {
                            Expr::int(-1)
                        } else {
                            Expr::int(1)
                        };
                        let bound_expr =
                            Expr::mk_sub(Expr::Num(s_const.clone()), Expr::Var(v.clone()));
                        let bound_s = builder.push_step(L0Rule::PolyIdentity {
                            target: bound_expr.clone(),
                            base: Some(os),
                            ideal_terms: vec![(sign_eq, c_step)],
                        });
                        v_assumps.push(Relation {
                            lhs: bound_expr,
                            op: RelOp::Ge,
                            rhs: Expr::int(0),
                        });
                        v_assump_steps.push(bound_s);
                    }
                }
                let uni_prob = Problem {
                    variables: vec![v.clone()],
                    assumptions: v_assumps,
                    goal: Relation {
                        lhs: num_i.to_expr(),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                };
                if find_counterexample(&uni_prob, 128).is_some() {
                    all_proved = false;
                    break;
                }
                let Some(uni_cert) =
                    crate::sos::prove_inequality_sos_no_homog(&uni_prob, 2, 12, 2, limits)
                else {
                    all_proved = false;
                    break;
                };
                if !uni_cert.radical_lifts.is_empty()
                    || uni_cert.homogenization.is_some()
                    || uni_cert.case_split.is_some()
                {
                    all_proved = false;
                    break;
                }
                let mut remap = Vec::with_capacity(uni_cert.steps.len());
                let mut map_ok = true;
                for rule in &uni_cert.steps {
                    let m = match rule {
                        L0Rule::Assume(k) => {
                            if let Some(&s) = v_assump_steps.get(*k) {
                                s
                            } else {
                                map_ok = false;
                                break;
                            }
                        }
                        other => {
                            if let Some(r) =
                                crate::subst::map_rule_exprs_pub(other, &BTreeMap::new(), &remap)
                            {
                                builder.push_step(r)
                            } else {
                                map_ok = false;
                                break;
                            }
                        }
                    };
                    remap.push(m);
                }
                if !map_ok {
                    all_proved = false;
                    break;
                }
                let Some(&h_step) = remap.get(uni_cert.conclusion) else {
                    all_proved = false;
                    break;
                };
                per_var_steps.push((h_step, num_i, den_i, den_i_pos));
            }
            if !all_proved {
                continue;
            }

            // Combine all `n` rational inequalities `num_i / den_i >= 0` over common denominator `D_all = prod den_i > 0`!
            let den_pos_steps: Vec<usize> = per_var_steps.iter().map(|x| x.3).collect();
            let mut den_ok = true;
            let mut d_all = Poly::one();
            for (_, _, den_i, _) in &per_var_steps {
                let Ok(nd) = d_all.mul(den_i, limits) else {
                    den_ok = false;
                    break;
                };
                d_all = nd;
            }
            if !den_ok {
                continue;
            }
            let mut d_all_pos = den_pos_steps[0];
            for &ds in &den_pos_steps[1..] {
                d_all_pos = builder.push_step(L0Rule::MulPos(d_all_pos, ds));
            }

            let mut comb_step: Option<usize> = None;
            for (i, &(step_i, _, _, _)) in per_var_steps.iter().enumerate().take(n) {
                let mut t_s = step_i;
                for (j, &ds) in den_pos_steps.iter().enumerate() {
                    if j != i {
                        t_s = builder.push_step(L0Rule::MulNonNeg(t_s, ds));
                    }
                }
                comb_step = Some(match comb_step {
                    None => t_s,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_s)),
                });
            }
            let mut sum_s = comb_step?;
            if slack_c.is_positive() {
                let cs = builder.push_step(L0Rule::ConstPos(slack_c.clone()));
                let sl_s = builder.push_step(L0Rule::MulPos(cs, d_all_pos));
                sum_s = builder.push_step(L0Rule::AddNonNeg(sum_s, sl_s));
            }
            // Add `lambda * (sum g_i + c_g)` term when constraint is an inequality or via `ideal_terms` when `Eq`.
            let (Ok((gnl, gdl)), Ok((gnr, gdr))) = (
                Poly::rational_from_expr(&problem.goal.lhs, limits),
                Poly::rational_from_expr(&problem.goal.rhs, limits),
            ) else {
                continue;
            };
            let Ok(g_raw) = gnl
                .mul(&gdr, limits)
                .and_then(|a| gnr.mul(&gdl, limits).and_then(|b| a.sub(&b, limits)))
            else {
                continue;
            };
            let orig_target = match problem.goal.op {
                RelOp::Ge | RelOp::Gt => g_raw,
                RelOp::Le | RelOp::Lt => g_raw.neg(),
                _ => continue,
            };
            let Ok(orig_den) = gdl.mul(&gdr, limits) else {
                continue;
            };
            let Some(orig_den_pos) = builder.prove_pos(&orig_den.to_expr()).or_else(|| {
                let ob = proof::DomainObligation {
                    problem: Problem {
                        variables: problem.variables.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: Relation {
                            lhs: orig_den.to_expr(),
                            op: RelOp::Gt,
                            rhs: Expr::int(0),
                        },
                    },
                    required_sign: proof::Sign::Positive,
                };
                let c = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)?;
                builder.import_domain_cert(&ob, &c)
            }) else {
                continue;
            };
            let scaled_sum = if is_strict {
                builder.push_step(L0Rule::MulPos(orig_den_pos, sum_s))
            } else {
                builder.push_step(L0Rule::MulNonNeg(orig_den_pos, sum_s))
            };
            // `orig_den * (sum num_i * prod_{j!=i} den_j + slack_c * d_all) + orig_den * lambda * (g_num * d_all / g_den) == d_all * orig_target`!
            let c_rel = &problem.assumptions[c_idx];
            let (Ok((cnl, cdl)), Ok((cnr, cdr))) = (
                Poly::rational_from_expr(&c_rel.lhs, limits),
                Poly::rational_from_expr(&c_rel.rhs, limits),
            ) else {
                continue;
            };
            let Ok(c_den) = cdl.mul(&cdr, limits) else {
                continue;
            };
            let Ok(c_poly) = cnl
                .mul(&cdr, limits)
                .and_then(|a| cnr.mul(&cdl, limits).and_then(|b| a.sub(&b, limits)))
            else {
                continue;
            };
            let c_step = builder.push_step(L0Rule::Assume(c_idx));
            let (want_prod, c_all_pos_poly, c_all_pos, prod_step) = if let Some(q_dc) =
                exact_poly_div(&d_all, &c_den, limits)
            {
                // `c_den` divides `d_all`: no extra `c_den` multiplication needed!
                // `d_all * orig_target - orig_den * comb_poly == (lambda * orig_den * q_dc) * c_poly`.
                let Ok(wp) = d_all.mul(&orig_target, limits) else {
                    continue;
                };
                let ps = if c_op == RelOp::Eq {
                    let Ok(mult_eq) = orig_den.mul(&q_dc, limits).map(|p| p.scale(&lambda)) else {
                        continue;
                    };
                    let ideal = if mult_eq.is_zero() {
                        vec![]
                    } else {
                        vec![(mult_eq.to_expr(), c_step)]
                    };
                    builder.push_step(L0Rule::PolyIdentity {
                        target: wp.to_expr(),
                        base: Some(scaled_sum),
                        ideal_terms: ideal,
                    })
                } else {
                    let lam_abs = lambda.abs();
                    let final_base = if lam_abs.is_zero() {
                        scaled_sum
                    } else {
                        let Some(q_dc_pos) = (if q_dc == Poly::one() {
                            Some(builder.push_step(L0Rule::ConstPos(BigRational::one())))
                        } else {
                            builder.prove_pos(&q_dc.to_expr())
                        }) else {
                            continue;
                        };
                        let lc = builder.push_step(L0Rule::ConstPos(lam_abs));
                        let od_q = builder.push_step(L0Rule::MulPos(orig_den_pos, q_dc_pos));
                        let coef_s = builder.push_step(L0Rule::MulPos(lc, od_q));
                        let term_c = builder.push_step(L0Rule::MulNonNeg(coef_s, c_step));
                        builder.push_step(L0Rule::AddNonNeg(scaled_sum, term_c))
                    };
                    let _ = c_poly;
                    builder.push_step(L0Rule::PolyIdentity {
                        target: wp.to_expr(),
                        base: Some(final_base),
                        ideal_terms: vec![],
                    })
                };
                (wp, d_all.clone(), d_all_pos, ps)
            } else {
                let Some(c_den_pos) = builder.prove_pos(&c_den.to_expr()).or_else(|| {
                    let ob = proof::DomainObligation {
                        problem: Problem {
                            variables: problem.variables.clone(),
                            assumptions: problem.assumptions.clone(),
                            goal: Relation {
                                lhs: c_den.to_expr(),
                                op: RelOp::Gt,
                                rhs: Expr::int(0),
                            },
                        },
                        required_sign: proof::Sign::Positive,
                    };
                    let c = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)?;
                    builder.import_domain_cert(&ob, &c)
                }) else {
                    continue;
                };
                let Ok(wp) = d_all
                    .mul(&c_den, limits)
                    .and_then(|x| x.mul(&orig_target, limits))
                else {
                    continue;
                };
                let Ok(cap_poly) = d_all.mul(&c_den, limits) else {
                    continue;
                };
                let cap_step = builder.push_step(L0Rule::MulPos(d_all_pos, c_den_pos));
                let base_all = if is_strict {
                    builder.push_step(L0Rule::MulPos(c_den_pos, scaled_sum))
                } else {
                    builder.push_step(L0Rule::MulNonNeg(c_den_pos, scaled_sum))
                };
                let ps = if c_op == RelOp::Eq {
                    // `want_prod - c_den * orig_den * comb_poly == (lambda * orig_den * d_all) * c_poly`!
                    let Ok(mult_eq) = orig_den.mul(&d_all, limits).map(|p| p.scale(&lambda)) else {
                        continue;
                    };
                    let ideal = if mult_eq.is_zero() {
                        vec![]
                    } else {
                        vec![(mult_eq.to_expr(), c_step)]
                    };
                    builder.push_step(L0Rule::PolyIdentity {
                        target: wp.to_expr(),
                        base: Some(base_all),
                        ideal_terms: ideal,
                    })
                } else {
                    // Inequality constraint: `|lambda| * orig_den * d_all * (±c_poly) >= 0` added to `base_all`.
                    let lam_abs = lambda.abs();
                    let final_base = if lam_abs.is_zero() {
                        base_all
                    } else {
                        let lc = builder.push_step(L0Rule::ConstPos(lam_abs));
                        let od_da = builder.push_step(L0Rule::MulPos(orig_den_pos, d_all_pos));
                        let coef_s = builder.push_step(L0Rule::MulPos(lc, od_da));
                        let term_c = builder.push_step(L0Rule::MulNonNeg(coef_s, c_step));
                        builder.push_step(L0Rule::AddNonNeg(base_all, term_c))
                    };
                    let _ = c_poly;
                    builder.push_step(L0Rule::PolyIdentity {
                        target: wp.to_expr(),
                        base: Some(final_base),
                        ideal_terms: vec![],
                    })
                };
                (wp, cap_poly, cap_step, ps)
            };
            let _ = want_prod;
            let c_all_pos_id = builder.push_step(L0Rule::PolyIdentity {
                target: c_all_pos_poly.to_expr(),
                base: Some(c_all_pos),
                ideal_terms: vec![],
            });
            let concl = builder.push_step(L0Rule::DivPosFactor {
                product_step: prod_step,
                pos_factor_step: c_all_pos_id,
                quotient: orig_target.to_expr(),
            });
            let cert = builder.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}

/// Concave radical chord on `[0, S]`: for `sum v_i = S` (`v_i > 0` or `>= 0`) and
/// `sum sqrt(p*v_i + q) >= C` (or `> C`) with `p > 0, q > 0`, certifies each term
/// `sqrt(p*v_i + q) >= sqrt(q) + ((sqrt(p*S + q) - sqrt(q)) / S) * v_i` via `NonNegSquareDiff`
/// (`slack = ((sqrt(p*S+q) - sqrt(q))^2 / S^2) * v_i * (S - v_i) >= 0`).
fn prove_via_concave_sqrt_chord_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let n = problem.variables.len();
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, const_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if !const_side.free_vars().is_empty() {
        return None;
    }
    // Find `sum v_i = S` (`S > 0`).
    let mut sum_eq: Option<(usize, BigRational, bool)> = None;
    let mut vars_sum_p = Poly::zero();
    for v in &problem.variables {
        vars_sum_p = vars_sum_p.add(&Poly::var(v), limits).ok()?;
    }
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        if pl == vars_sum_p
            && let Some(s) = pr.as_constant()
            && s.is_positive()
        {
            sum_eq = Some((idx, s, true));
            break;
        }
        if pr == vars_sum_p
            && let Some(s) = pl.as_constant()
            && s.is_positive()
        {
            sum_eq = Some((idx, s, false));
            break;
        }
    }
    let (eq_idx, s_val, eq_pos_sign) = sum_eq?;

    // Check `sum_side` is `sum_{i=0}^{n-1} sqrt(p * v_i + q)` with identical `p > 0, q > 0`.
    let mut terms = Vec::new();
    split_signed_terms(sum_side, false, &mut terms);
    if terms.len() != n || terms.iter().any(|(_, neg)| *neg) {
        return None;
    }
    let mut p_rat: Option<BigRational> = None;
    let mut q_rat: Option<BigRational> = None;
    let mut rad_by_var: Vec<Option<Expr>> = vec![None; n];
    for (t, _) in terms {
        let rad = match &t {
            Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => args[0].clone(),
            _ => return None,
        };
        if rad.has_radicals() || !rad.denominators().is_empty() {
            return None;
        }
        let rp = Poly::from_expr(&rad, limits).ok()?;
        if rp.degree() != 1 {
            return None;
        }
        let q_c = rp
            .terms()
            .get(&expr::Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        let mut var_found: Option<(usize, BigRational)> = None;
        for (m, c) in rp.terms() {
            if m.degree() == 1 {
                let v = m.powers().keys().next()?;
                let vi = problem.variables.iter().position(|pv| pv == v)?;
                if var_found.is_some() {
                    return None;
                }
                var_found = Some((vi, c.clone()));
            }
        }
        let (vi, p_c) = var_found?;
        if !p_c.is_positive() || !q_c.is_positive() || rad_by_var[vi].is_some() {
            return None;
        }
        if let Some(ref prev_p) = p_rat
            && prev_p != &p_c
        {
            return None;
        }
        if let Some(ref prev_q) = q_rat
            && prev_q != &q_c
        {
            return None;
        }
        p_rat = Some(p_c);
        q_rat = Some(q_c);
        rad_by_var[vi] = Some(rad);
    }
    let (p_val, q_val) = (p_rat?, q_rat?);
    let rads: Vec<Expr> = rad_by_var.into_iter().collect::<Option<Vec<Expr>>>()?;

    // Check `q_val` is a rational square `rq^2` and `p_val * s_val + q_val` matches the constant radical on `const_side`!
    let ps_q = &p_val * &s_val + &q_val;
    let rq_rat = {
        use num_traits::ToPrimitive;
        let num_f = q_val.numer().to_f64()?;
        let den_f = q_val.denom().to_f64()?;
        let rn = BigInt::from(num_f.sqrt().round() as i64);
        let rd = BigInt::from(den_f.sqrt().round() as i64);
        if &(&rn * &rn) == q_val.numer() && &(&rd * &rd) == q_val.denom() && rd.is_positive() {
            Some(BigRational::new(rn, rd))
        } else {
            None
        }
    }?;
    // Check `const_side` equals `(n - 1)*rq_rat + sqrt(ps_q)` (or is strictly smaller).
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    let (mut builder, lifted_lhs, lifted_rhs) =
        proof::lift_roots_with(problem, limits, false, &mut gh)?;
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    // Locate lifted variables for each `rad_i` and for `sqrt(ps_q)` (or lift `sqrt(ps_q)` if not yet lifted).
    let mut var_r_info: Vec<(String, usize, usize)> = Vec::with_capacity(n);
    for rad in &rads {
        let lidx = builder
            .radical_lifts
            .iter()
            .position(|rl| rl.degree == 2 && rl.radicand == *rad)?;
        let rv = builder.radical_lifts[lidx].var.clone();
        let nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let eq = builder.push_step(L0Rule::RadicalEq(lidx));
        var_r_info.push((rv, nn, eq));
    }
    let ps_q_expr = Expr::Num(ps_q.clone());
    let (rs_var, rs_nn, rs_eq) = if let Some(lidx) = builder.radical_lifts.iter().position(|rl| {
        rl.degree == 2 && rl.radicand.eval_rational(&BTreeMap::new()).ok() == Some(ps_q.clone())
    }) {
        let rv = builder.radical_lifts[lidx].var.clone();
        let nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let eq = builder.push_step(L0Rule::RadicalEq(lidx));
        (rv, nn, eq)
    } else {
        let ps_pos = builder.push_step(L0Rule::ConstPos(ps_q.clone()));
        let lidx = builder.radical_lifts.len();
        let rv = format!("__r_chord_{lidx}");
        builder.radical_lifts.push(verify::RadicalLift {
            var: rv.clone(),
            radicand: ps_q_expr,
            nonneg_step: ps_pos,
            degree: 2,
        });
        let nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let eq = builder.push_step(L0Rule::RadicalEq(lidx));
        (rv, nn, eq)
    };
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));
    let mut v_steps: Vec<usize> = Vec::with_capacity(n);
    for v in &problem.variables {
        let s = if is_strict {
            builder.prove_pos(&Expr::Var(v.clone()))?
        } else {
            builder
                .prove_pos(&Expr::Var(v.clone()))
                .or_else(|| builder.prove_nonneg(&Expr::Var(v.clone())))?
        };
        v_steps.push(s);
    }

    // Prove `rs_var - rq_rat >= 0` (in fact `> 0` since `p*S > 0`):
    // `rs_var^2 - rq_rat^2 = (rs_var^2 - (p*S + q)) + p*S > 0` -> `NonNegSquareDiff`!
    let rq_pos = builder.push_step(L0Rule::ConstPos(rq_rat.clone()));
    let ps_pos = builder.push_step(L0Rule::ConstPos(&p_val * &s_val));
    let rs2_minus_rq2 = Poly::var(&rs_var)
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(&rq_rat * &rq_rat), limits)
        .ok()?;
    let rs_sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: rs2_minus_rq2.to_expr(),
        base: Some(ps_pos),
        ideal_terms: vec![(Expr::int(1), rs_eq)],
    });
    let rs_gt_rq = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: rs_nn,
        rhs_nonneg: rq_pos,
        sq_diff: rs_sq_diff,
    });
    let inv_s = builder.push_step(L0Rule::ConstPos(s_val.recip()));
    let slope_pos = builder.push_step(L0Rule::MulPos(inv_s, rs_gt_rq)); // `(rs - rq)/S > 0`!
    let slope_sq_pos = builder.push_step(L0Rule::MulPos(slope_pos, slope_pos)); // `((rs - rq)/S)^2 > 0`!

    // For each `i`, certify `r_i >= rq + ((rs - rq)/S) * v_i` (strictly `>` if `is_strict`):
    let mut sum_ineq: Option<usize> = None;
    for i in 0..n {
        let v = &problem.variables[i];
        let (ref r_var, r_nn, r_eq) = var_r_info[i];
        // `other_sum = S - v_i = sum_{j != i} v_j > 0` (or `>= 0`).
        let mut os: Option<usize> = None;
        for (j, &vs) in v_steps.iter().enumerate() {
            if j != i {
                os = Some(match os {
                    None => vs,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, vs)),
                });
            }
        }
        let s_minus_v = builder.push_step(L0Rule::PolyIdentity {
            target: Expr::mk_sub(Expr::Num(s_val.clone()), Expr::Var(v.clone())),
            base: os,
            ideal_terms: vec![(Expr::int(if eq_pos_sign { -1 } else { 1 }), eq_step)],
        });
        // `v_i * (S - v_i) > 0` (or `>= 0`).
        let v_smv = if is_strict {
            builder.push_step(L0Rule::MulPos(v_steps[i], s_minus_v))
        } else {
            builder.push_step(L0Rule::MulNonNeg(v_steps[i], s_minus_v))
        };
        let slack_s = if is_strict {
            builder.push_step(L0Rule::MulPos(slope_sq_pos, v_smv))
        } else {
            builder.push_step(L0Rule::MulNonNeg(slope_sq_pos, v_smv))
        };
        // `rhs_i = rq + ((rs - rq)/S) * v_i >= 0`.
        let slope_v = if is_strict {
            builder.push_step(L0Rule::MulPos(slope_pos, v_steps[i]))
        } else {
            builder.push_step(L0Rule::MulNonNeg(slope_pos, v_steps[i]))
        };
        let rhs_i_nn = builder.push_step(L0Rule::AddNonNeg(rq_pos, slope_v));
        // Identity: `r_i^2 - (rq + ((rs - rq)/S)*v_i)^2 == ((rs - rq)/S)^2 * v_i*(S - v_i) + (r_i^2 - (p*v_i + q)) - (v_i / S) * (rs^2 - (p*S + q))`!
        let rhs_i_p = Poly::constant(rq_rat.clone())
            .add(
                &Poly::var(&rs_var)
                    .sub(&Poly::constant(rq_rat.clone()), limits)
                    .ok()?
                    .scale(&s_val.recip())
                    .mul(&Poly::var(v), limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let sq_target = Poly::var(r_var)
            .pow(2, limits)
            .ok()?
            .sub(&rhs_i_p.pow(2, limits).ok()?, limits)
            .ok()?;
        // Note: `p*v_i + q - (rq + ((rs - rq)/S)*v_i)^2 - ((rs - rq)/S)^2 * v_i*(S - v_i)`
        // `= (v_i / S) * (p*S + q - rs^2)`!
        let rs_mult = Poly::var(v).scale(&(-s_val.recip())).to_expr();
        let sq_diff_s = builder.push_step(L0Rule::PolyIdentity {
            target: sq_target.to_expr(),
            base: Some(slack_s),
            ideal_terms: vec![(Expr::int(1), r_eq), (rs_mult, rs_eq)],
        });
        let term_ineq = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: r_nn,
            rhs_nonneg: rhs_i_nn,
            sq_diff: sq_diff_s,
        });
        sum_ineq = Some(match sum_ineq {
            None => term_ineq,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_ineq)),
        });
    }
    let total_s = sum_ineq?;
    // Link `total_s` (`sum r_i - (n*rq + ((rs - rq)/S)*sum v_i)`) to original lifted goal via `eq_step`!
    let (nl, dl) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    if dl != Poly::one() || dr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
        RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
        _ => return None,
    };
    let eq_mult_p = Poly::var(&rs_var)
        .sub(&Poly::constant(rq_rat.clone()), limits)
        .ok()?
        .scale(&if eq_pos_sign {
            s_val.recip()
        } else {
            -s_val.recip()
        });
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(total_s),
        ideal_terms: vec![(eq_mult_p.to_expr(), eq_step)],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Factor-by-Factor Product Prover:
/// Handles product inequalities `prod_i A_i >= c * prod_j B_j` (or `<=`) via:
/// 1. Common positive factor cancellation (`DivPosFactor`, e.g. `(a^5+...+1) = (a^3+1)*(a^2+a+1)`).
/// 2. Factor-by-factor monotone comparison (`0 <= B_i <= A_i`, e.g. `Usa2004P5_multiplied_bound`).
/// 3. Per-factor univariate monomial AM-GM (`A_i(v_i) >= c_i * v_i^{e_i}` under `prod v_i = K`,
///    e.g. `(a^2+1)*(b^3+2)*(c^6+5) >= 36`) & linear lower envelopes (`A_i(v_i) >= u + w*v_i`,
///    e.g. `(a^3-a+5)*(b^5-b^3+5)*(c^7-c^5+5) >= 125` under `ab+bc+ca = 3`).
pub fn prove_via_factor_product_l0(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded()
        || !matches!(
            problem.goal.op,
            RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
        )
    {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    fn split_mul_factors(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Mul(a, b) => {
                split_mul_factors(a, out);
                split_mul_factors(b, out);
            }
            _ => out.push(e.clone()),
        }
    }
    let mut ge_raw = Vec::new();
    let mut le_raw = Vec::new();
    split_mul_factors(ge_side, &mut ge_raw);
    split_mul_factors(le_side, &mut le_raw);
    if ge_raw.len() < 2 {
        return None;
    }

    let mut ge_const = BigRational::one();
    let mut ge_polys: Vec<Poly> = Vec::new();
    for f in &ge_raw {
        let p = Poly::from_expr(f, limits).ok()?;
        if let Some(c) = p.as_constant() {
            ge_const = &ge_const * &c;
        } else {
            ge_polys.push(p);
        }
    }
    let mut le_const = BigRational::one();
    let mut le_polys: Vec<Poly> = Vec::new();
    for f in &le_raw {
        let p = Poly::from_expr(f, limits).ok()?;
        if let Some(c) = p.as_constant() {
            le_const = &le_const * &c;
        } else {
            le_polys.push(p);
        }
    }
    if !ge_const.is_positive() || !le_const.is_positive() || ge_polys.len() < 2 {
        return None;
    }

    // Strategy 1: Common positive polynomial factor cancellation (`ge_i == q_i * le_i`)!
    if ge_polys.len() == le_polys.len() && !le_polys.is_empty() {
        let mut quots: Vec<Poly> = Vec::with_capacity(ge_polys.len());
        let mut all_div = true;
        for (gp, lp) in ge_polys.iter().zip(&le_polys) {
            if let Some(q) = exact_poly_div(gp, lp, limits) {
                quots.push(q);
            } else {
                all_div = false;
                break;
            }
        }
        if all_div {
            let mut builder = CertBuilder::new(limits);
            builder.seed_assumptions(problem);
            let mut g_bud = 8usize;
            let mut lp_pos: Vec<usize> = Vec::with_capacity(le_polys.len());
            for lp in &le_polys {
                let s = builder.prove_pos(&lp.to_expr()).or_else(|| {
                    let ob = proof::DomainObligation {
                        problem: Problem {
                            variables: problem.variables.clone(),
                            assumptions: problem.assumptions.clone(),
                            goal: Relation {
                                lhs: lp.to_expr(),
                                op: RelOp::Gt,
                                rhs: Expr::int(0),
                            },
                        },
                        required_sign: proof::Sign::Positive,
                    };
                    let c = crate::sos::prove_domain_obligation(&ob, &mut g_bud, limits)?;
                    builder.import_domain_cert(&ob, &c)
                });
                if let Some(st) = s {
                    lp_pos.push(st);
                } else {
                    all_div = false;
                    break;
                }
            }
            if all_div {
                let mut prod_q_expr = Expr::Num(ge_const.clone());
                for q in &quots {
                    prod_q_expr = Expr::mk_mul(prod_q_expr, q.to_expr());
                }
                let red_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: Relation {
                        lhs: prod_q_expr,
                        op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                        rhs: Expr::Num(le_const.clone()),
                    },
                };
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(1200),
                );
                if let SolveOutcome::Proved(rc) = strategy.solve(&red_prob, config)
                    && rc.case_split.is_none()
                    && rc.homogenization.is_none()
                    && rc.radical_lifts.is_empty()
                {
                    let off = builder.steps.len();
                    for r in &rc.steps {
                        builder.push_step(shift_rule(r, off));
                    }
                    let mut acc = rc.conclusion + off;
                    for &ps in &lp_pos {
                        acc = if is_strict {
                            builder.push_step(L0Rule::MulPos(acc, ps))
                        } else {
                            builder.push_step(L0Rule::MulNonNeg(acc, ps))
                        };
                    }
                    let target_p = Poly::from_expr(ge_side, limits)
                        .ok()?
                        .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
                        .ok()?;
                    let concl = builder.push_step(L0Rule::PolyIdentity {
                        target: target_p.to_expr(),
                        base: Some(acc),
                        ideal_terms: vec![],
                    });
                    let cert = builder.finish(concl);
                    if verify_proof(problem, &cert, limits).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
    }

    // Strategy 2: Factor-by-factor monotone comparison `0 <= le_i <= ge_i` (`ge_const >= le_const`)!
    if !is_strict && ge_polys.len() == le_polys.len() && ge_const >= le_const {
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let mut diff_steps = Vec::with_capacity(ge_polys.len());
        let mut le_nn_steps = Vec::with_capacity(le_polys.len());
        let mut ok = true;
        for (gp, lp) in ge_polys.iter().zip(&le_polys) {
            let Ok(dp) = gp.sub(lp, limits) else {
                ok = false;
                break;
            };
            let fvs: Vec<String> = dp.to_expr().free_vars().into_iter().collect();
            if fvs.len() > 2 {
                ok = false;
                break;
            }
            let Some(l_nn) = builder
                .prove_pos(&lp.to_expr())
                .or_else(|| builder.prove_nonneg(&lp.to_expr()))
            else {
                ok = false;
                break;
            };
            // Prove `dp >= 0` on the subset of assumptions touching `fvs`.
            let mut sub_assumps = Vec::new();
            let mut sub_map = Vec::new();
            for (j, a) in problem.assumptions.iter().enumerate() {
                if !a.lhs.has_radicals()
                    && !a.rhs.has_radicals()
                    && a.lhs.free_vars().iter().all(|v| fvs.contains(v))
                    && a.rhs.free_vars().iter().all(|v| fvs.contains(v))
                {
                    sub_assumps.push(a.clone());
                    sub_map.push(j);
                }
            }
            let sub_prob = Problem {
                variables: fvs,
                assumptions: sub_assumps,
                goal: Relation {
                    lhs: dp.to_expr(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };
            if find_counterexample(&sub_prob, 64).is_some() {
                ok = false;
                break;
            }
            let Some(sc) = crate::sos::prove_inequality_sos_no_homog(&sub_prob, 2, 12, 2, limits)
            else {
                ok = false;
                break;
            };
            if sc.case_split.is_some()
                || sc.homogenization.is_some()
                || !sc.radical_lifts.is_empty()
            {
                ok = false;
                break;
            }
            let off = builder.steps.len();
            for r in &sc.steps {
                let mapped = match r {
                    L0Rule::Assume(k) => L0Rule::Assume(*sub_map.get(*k)?),
                    other => shift_rule(other, off),
                };
                builder.push_step(mapped);
            }
            diff_steps.push(sc.conclusion + off);
            le_nn_steps.push(l_nn);
        }
        if ok {
            // `prod ge_i - prod le_i = sum_k (prod_{j<k} ge_j) * (ge_k - le_k) * (prod_{j>k} le_j) >= 0`!
            let mut ge_nn_steps = Vec::with_capacity(ge_polys.len());
            for k in 0..ge_polys.len() {
                let g_nn = builder.push_step(L0Rule::AddNonNeg(le_nn_steps[k], diff_steps[k]));
                ge_nn_steps.push(g_nn);
            }
            let mut tele_sum: Option<usize> = None;
            for k in 0..ge_polys.len() {
                let mut t = diff_steps[k];
                for &gs in &ge_nn_steps[..k] {
                    t = builder.push_step(L0Rule::MulNonNeg(t, gs));
                }
                for &ls in &le_nn_steps[(k + 1)..] {
                    t = builder.push_step(L0Rule::MulNonNeg(t, ls));
                }
                tele_sum = Some(match tele_sum {
                    None => t,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
                });
            }
            let c_le = builder.push_step(L0Rule::ConstPos(le_const.clone()));
            let mut total = builder.push_step(L0Rule::MulNonNeg(c_le, tele_sum?));
            if ge_const > le_const {
                let dc = builder.push_step(L0Rule::ConstPos(&ge_const - &le_const));
                let mut gp_all = ge_nn_steps[0];
                for &gs in &ge_nn_steps[1..] {
                    gp_all = builder.push_step(L0Rule::MulNonNeg(gp_all, gs));
                }
                let extra = builder.push_step(L0Rule::MulNonNeg(dc, gp_all));
                total = builder.push_step(L0Rule::AddNonNeg(total, extra));
            }
            let target_p = Poly::from_expr(ge_side, limits)
                .ok()?
                .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
                .ok()?;
            let concl = builder.push_step(L0Rule::PolyIdentity {
                target: target_p.to_expr(),
                base: Some(total),
                ideal_terms: vec![],
            });
            let cert = builder.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    // Strategy 3: Univariate factor product `prod_{i=0}^{n-1} P_i(v_i) >= C` (`le_polys.is_empty()`):
    // Try per-factor monomial lower bound `P_i(v_i) >= c_i * v_i` (when `prod v_i = K`)
    // OR per-factor tangent linear lower bound `P_i(v_i) >= P_i(1) + P_i'(1)*(v_i - 1)`!
    let n = problem.variables.len();
    if !is_strict && le_polys.is_empty() && ge_polys.len() == n && (2..=4).contains(&n) {
        let mut by_var: Vec<Option<Poly>> = vec![None; n];
        let mut all_univar = true;
        for gp in &ge_polys {
            let fvs = gp.to_expr().free_vars();
            if fvs.len() != 1 {
                all_univar = false;
                break;
            }
            let v = fvs.into_iter().next()?;
            let Some(vi) = problem.variables.iter().position(|pv| pv == &v) else {
                all_univar = false;
                break;
            };
            if by_var[vi].is_some() {
                all_univar = false;
                break;
            }
            by_var[vi] = Some(gp.clone());
        }
        if all_univar && let Some(uni_polys) = by_var.into_iter().collect::<Option<Vec<Poly>>>() {
            // Candidate lower bounds `low_polys[i]` for each `uni_polys[i]` tangent at `v = 1`:
            // (a) Monomial `P_i(1) * v_i` (when `P_i'(1) == P_i(1)`, e.g. `a^2+1 >= 2a`, `b^3+2 >= 3b`)
            // (b) Linear `(val1 - der1) + der1 * v_i` (e.g. `a^3-a+5 >= 2a+3`)
            // (c) Quadratic `(val1 - der1/2) + (der1/2) * v_i^2` (e.g. `a^3-a+5 >= a^2+4`, `b^5-b^3+5 >= b^2+4`, `c^7-c^5+5 >= c^2+4`)
            // (d) Quartic `(val1 - der1/4) + (der1/4) * v_i^4` (e.g. `a^6-a^2+4 >= a^4+3`)
            let one_r = BigRational::one();
            let two_r = BigRational::from_integer(2.into());
            let four_r = BigRational::from_integer(4.into());
            let mut lin_lows: Vec<Poly> = Vec::with_capacity(n);
            let mut mon_lows: Vec<Poly> = Vec::with_capacity(n);
            let mut quad_lows: Vec<Poly> = Vec::with_capacity(n);
            let mut quart_lows: Vec<Poly> = Vec::with_capacity(n);
            let mut mon_ok = true;
            let mut lin_ok = true;
            let mut quad_ok = true;
            let mut quart_ok = true;
            for i in 0..n {
                let v = &problem.variables[i];
                let Some((val1, der1)) =
                    eval_univar_rat_and_deriv(&uni_polys[i], &Poly::one(), v, &one_r)
                else {
                    mon_ok = false;
                    lin_ok = false;
                    quad_ok = false;
                    quart_ok = false;
                    break;
                };
                if !val1.is_positive() {
                    mon_ok = false;
                    lin_ok = false;
                    quad_ok = false;
                    quart_ok = false;
                    break;
                }
                if der1 == val1 {
                    mon_lows.push(Poly::var(v).scale(&val1));
                } else {
                    mon_ok = false;
                }
                let c0 = &val1 - &der1;
                if !c0.is_negative() && !der1.is_negative() {
                    let Ok(lp) = Poly::var(v).scale(&der1).add(&Poly::constant(c0), limits) else {
                        lin_ok = false;
                        break;
                    };
                    lin_lows.push(lp);
                } else {
                    lin_ok = false;
                }
                let c2 = &der1 / &two_r;
                let q0 = &val1 - &c2;
                if !q0.is_negative() && c2.is_positive() && uni_polys[i].degree() >= 3 {
                    if let Ok(v2) = Poly::var(v).pow(2, limits)
                        && let Ok(qp) = v2.scale(&c2).add(&Poly::constant(q0), limits)
                    {
                        quad_lows.push(qp);
                    } else {
                        quad_ok = false;
                    }
                } else {
                    quad_ok = false;
                }
                let c4 = &der1 / &four_r;
                let r0 = &val1 - &c4;
                if !r0.is_negative() && c4.is_positive() && uni_polys[i].degree() >= 5 {
                    if let Ok(v4) = Poly::var(v).pow(4, limits)
                        && let Ok(rp) = v4.scale(&c4).add(&Poly::constant(r0), limits)
                    {
                        quart_lows.push(rp);
                    } else {
                        quart_ok = false;
                    }
                } else {
                    quart_ok = false;
                }
            }
            for cand_lows in [
                if mon_ok { Some(mon_lows) } else { None },
                if lin_ok { Some(lin_lows) } else { None },
                if quad_ok { Some(quad_lows) } else { None },
                if quart_ok { Some(quart_lows) } else { None },
            ]
            .into_iter()
            .flatten()
            {
                let mut builder = CertBuilder::new(limits);
                builder.seed_assumptions(problem);
                let mut diff_steps = Vec::with_capacity(n);
                let mut low_nn_steps = Vec::with_capacity(n);
                let mut step_ok = true;
                for i in 0..n {
                    let v = &problem.variables[i];
                    let Ok(dp) = uni_polys[i].sub(&cand_lows[i], limits) else {
                        step_ok = false;
                        break;
                    };
                    let Some(lnn) = builder
                        .prove_pos(&cand_lows[i].to_expr())
                        .or_else(|| builder.prove_nonneg(&cand_lows[i].to_expr()))
                    else {
                        step_ok = false;
                        break;
                    };
                    let mut sub_assumps = Vec::new();
                    let mut sub_map = Vec::new();
                    for (j, a) in problem.assumptions.iter().enumerate() {
                        if !a.lhs.has_radicals()
                            && !a.rhs.has_radicals()
                            && a.lhs.free_vars().iter().all(|fv| fv == v)
                            && a.rhs.free_vars().iter().all(|fv| fv == v)
                        {
                            sub_assumps.push(a.clone());
                            sub_map.push(j);
                        }
                    }
                    let sub_prob = Problem {
                        variables: vec![v.clone()],
                        assumptions: sub_assumps,
                        goal: Relation {
                            lhs: dp.to_expr(),
                            op: RelOp::Ge,
                            rhs: Expr::int(0),
                        },
                    };
                    if find_counterexample(&sub_prob, 64).is_some() {
                        step_ok = false;
                        break;
                    }
                    let Some(sc) =
                        crate::sos::prove_inequality_sos_no_homog(&sub_prob, 2, 12, 2, limits)
                    else {
                        step_ok = false;
                        break;
                    };
                    if sc.case_split.is_some()
                        || sc.homogenization.is_some()
                        || !sc.radical_lifts.is_empty()
                    {
                        step_ok = false;
                        break;
                    }
                    let off = builder.steps.len();
                    for r in &sc.steps {
                        let mapped = match r {
                            L0Rule::Assume(k) => L0Rule::Assume(*sub_map.get(*k)?),
                            other => shift_rule(other, off),
                        };
                        builder.push_step(mapped);
                    }
                    diff_steps.push(sc.conclusion + off);
                    low_nn_steps.push(lnn);
                }
                if !step_ok {
                    continue;
                }
                // Now prove `ge_const * prod cand_lows[i] >= le_const`!
                let mut prod_low_expr = Expr::Num(ge_const.clone());
                for lp in &cand_lows {
                    prod_low_expr = Expr::mk_mul(prod_low_expr, lp.to_expr());
                }
                let red_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: Relation {
                        lhs: prod_low_expr,
                        op: RelOp::Ge,
                        rhs: Expr::Num(le_const.clone()),
                    },
                };
                let red_cert_opt = ({
                    let _g = crate::search::DeadlineGuard::enter_duration(
                        std::time::Duration::from_millis(500),
                    );
                    prove_via_expr_eq_homog(&red_prob, strategy, config, limits)
                })
                .or_else(|| {
                    let _g = crate::search::DeadlineGuard::enter_duration(
                        std::time::Duration::from_millis(400),
                    );
                    crate::sos::prove_inequality_sos_no_homog(&red_prob, 2, 6, n.max(4), limits)
                })
                .or_else(|| {
                    let _g = crate::search::DeadlineGuard::enter_duration(
                        std::time::Duration::from_millis(400),
                    );
                    match strategy.solve(&red_prob, config) {
                        SolveOutcome::Proved(c) => Some(c),
                        _ => None,
                    }
                });
                if let Some(rc) = red_cert_opt
                    && rc.homogenization.is_none()
                    && rc.radical_lifts.is_empty()
                {
                    let target_p = Poly::from_expr(ge_side, limits)
                        .ok()?
                        .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
                        .ok()?;
                    let wrap_leaf = |_leaf_prob: &Problem,
                                     leaf_rc: &ProofCert|
                     -> Option<ProofCert> {
                        if leaf_rc.homogenization.is_some() || !leaf_rc.radical_lifts.is_empty() {
                            return None;
                        }
                        let mut lb = CertBuilder::new(limits);
                        lb.steps.extend(builder.steps.iter().cloned());
                        lb.denom_guards.extend(builder.denom_guards.iter().cloned());
                        lb.radical_lifts
                            .extend(builder.radical_lifts.iter().cloned());
                        let mut ge_nn_steps = Vec::with_capacity(n);
                        for k in 0..n {
                            ge_nn_steps.push(
                                lb.push_step(L0Rule::AddNonNeg(low_nn_steps[k], diff_steps[k])),
                            );
                        }
                        let mut tele_sum: Option<usize> = None;
                        for k in 0..n {
                            let mut t = diff_steps[k];
                            for &gs in &ge_nn_steps[..k] {
                                t = lb.push_step(L0Rule::MulNonNeg(t, gs));
                            }
                            for &ls in &low_nn_steps[(k + 1)..] {
                                t = lb.push_step(L0Rule::MulNonNeg(t, ls));
                            }
                            tele_sum = Some(match tele_sum {
                                None => t,
                                Some(prev) => lb.push_step(L0Rule::AddNonNeg(prev, t)),
                            });
                        }
                        let c_ge = lb.push_step(L0Rule::ConstPos(ge_const.clone()));
                        let tele_scaled = lb.push_step(L0Rule::MulNonNeg(c_ge, tele_sum?));
                        let off = lb.steps.len();
                        for r in &leaf_rc.steps {
                            lb.push_step(shift_rule(r, off));
                        }
                        let combined =
                            lb.push_step(L0Rule::AddNonNeg(tele_scaled, leaf_rc.conclusion + off));
                        let concl = lb.push_step(L0Rule::PolyIdentity {
                            target: target_p.to_expr(),
                            base: Some(combined),
                            ideal_terms: vec![],
                        });
                        Some(lb.finish(concl))
                    };
                    let lifted = if rc.case_split.is_none() {
                        wrap_leaf(problem, &rc)
                    } else {
                        lift_case_split_cert(problem, &rc, limits, &wrap_leaf)
                    };
                    if let Some(cert) = lifted
                        && verify_proof(problem, &cert, limits).is_ok()
                    {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}

// ===========================================================================
// Wave 3c: Pure-L0 3-Factor Polynomial Hölder (`F0*F1*F2 >= (sum t_i)^3`) &
//          Degree-3 Cube Homogenization (`H(deg 3) = K` + `NonNegSquareDiff k=3`)
// ===========================================================================

/// Compute the exact rational cube root of a positive rational `q` if it is a perfect cube.
fn exact_rational_cbrt(q: &BigRational) -> Option<BigRational> {
    if !q.is_positive() {
        return None;
    }
    let nr = q.numer().cbrt();
    let dr = q.denom().cbrt();
    if &nr * &nr * &nr == *q.numer() && &dr * &dr * &dr == *q.denom() {
        Some(BigRational::new(nr, dr))
    } else {
        None
    }
}

/// Check if a polynomial `p` is an exact rational cube `c * m^3` (monomial) or `r^3` (small poly).
fn exact_poly_cbrt(p: &Poly, limits: PolyLimits) -> Option<Poly> {
    if p.is_zero() {
        return None;
    }
    if p.num_terms() == 1 {
        let (mon, coeff) = p.terms().iter().next()?;
        let cr = exact_rational_cbrt(coeff)?;
        let mut root = Poly::constant(cr);
        for (v, &e) in mon.powers() {
            if !e.is_multiple_of(3) {
                return None;
            }
            root = root
                .mul(&Poly::var(v).pow(e / 3, limits).ok()?, limits)
                .ok()?;
        }
        return Some(root);
    }
    None
}

/// Certify `A + B + C >= 3 * T` in pure L0 (zero radical lifts) given `A, B, C, T >= 0`
/// and `A * B * C == T^3` (via `(A+B+C)^3 - 27*ABC = 1/2*(A+B+C)*((A-B)^2+(B-C)^2+(C-A)^2)
/// + 3*(A*(B-C)^2 + B*(C-A)^2 + C*(A-B)^2) >= 0` and `NonNegSquareDiff { k: 3 }`).
#[allow(clippy::too_many_arguments)]
fn prove_amgm3_exact_l0(
    builder: &mut CertBuilder,
    a: &Poly,
    a_nn: usize,
    b: &Poly,
    b_nn: usize,
    c: &Poly,
    c_nn: usize,
    t: &Poly,
    t_nn: usize,
    limits: PolyLimits,
) -> Option<usize> {
    // Fast low-degree path: if `a = u^3, b = v^3, c = w^3` are already exact polynomial cubes
    // (so `u*v*w == t`), certify `u^3 + v^3 + w^3 - 3*u*v*w = 1/2*(u+v+w)*((u-v)^2+(v-w)^2+(w-u)^2) >= 0`
    // directly at 1/3 the polynomial degree (avoids `deg > 24` on `(a^3+2)(b^3+2)(c^3+2)`!).
    if let (Some(u), Some(v), Some(w)) = (
        exact_poly_cbrt(a, limits),
        exact_poly_cbrt(b, limits),
        exact_poly_cbrt(c, limits),
    ) && let Ok(uvw) = u.mul(&v, limits).and_then(|p| p.mul(&w, limits))
        && uvw == *t
        && let (Some(u_nn), Some(v_nn), Some(w_nn)) = (
            builder.prove_nonneg(&u.to_expr()),
            builder.prove_nonneg(&v.to_expr()),
            builder.prove_nonneg(&w.to_expr()),
        )
    {
        let uv = u.sub(&v, limits).ok()?;
        let vw = v.sub(&w, limits).ok()?;
        let wu = w.sub(&u, limits).ok()?;
        let sq_uv = builder.push_step(L0Rule::SquareNonNeg(uv.to_expr()));
        let sq_vw = builder.push_step(L0Rule::SquareNonNeg(vw.to_expr()));
        let sq_wu = builder.push_step(L0Rule::SquareNonNeg(wu.to_expr()));
        let ss1 = builder.push_step(L0Rule::AddNonNeg(sq_uv, sq_vw));
        let ss = builder.push_step(L0Rule::AddNonNeg(ss1, sq_wu));
        let s1 = builder.push_step(L0Rule::AddNonNeg(u_nn, v_nn));
        let s = builder.push_step(L0Rule::AddNonNeg(s1, w_nn));
        let prod = builder.push_step(L0Rule::MulNonNeg(s, ss));
        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 2.into())));
        let total = builder.push_step(L0Rule::MulNonNeg(half, prod));
        let target = a
            .add(b, limits)
            .ok()?
            .add(c, limits)
            .ok()?
            .sub(&t.scale(&BigRational::from_integer(3.into())), limits)
            .ok()?;
        return Some(builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        }));
    }

    let ab = a.sub(b, limits).ok()?;
    let bc = b.sub(c, limits).ok()?;
    let ca = c.sub(a, limits).ok()?;
    let sq_ab = builder.push_step(L0Rule::SquareNonNeg(ab.to_expr()));
    let sq_bc = builder.push_step(L0Rule::SquareNonNeg(bc.to_expr()));
    let sq_ca = builder.push_step(L0Rule::SquareNonNeg(ca.to_expr()));

    let sum_sq1 = builder.push_step(L0Rule::AddNonNeg(sq_ab, sq_bc));
    let sum_sq = builder.push_step(L0Rule::AddNonNeg(sum_sq1, sq_ca));
    let s1 = builder.push_step(L0Rule::AddNonNeg(a_nn, b_nn));
    let s_nn = builder.push_step(L0Rule::AddNonNeg(s1, c_nn));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 2.into())));
    let term1a = builder.push_step(L0Rule::MulNonNeg(s_nn, sum_sq));
    let term1 = builder.push_step(L0Rule::MulNonNeg(half, term1a));

    let t_a = builder.push_step(L0Rule::MulNonNeg(a_nn, sq_bc));
    let t_b = builder.push_step(L0Rule::MulNonNeg(b_nn, sq_ca));
    let t_c = builder.push_step(L0Rule::MulNonNeg(c_nn, sq_ab));
    let w1 = builder.push_step(L0Rule::AddNonNeg(t_a, t_b));
    let w2 = builder.push_step(L0Rule::AddNonNeg(w1, t_c));
    let three_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(3.into())));
    let term2 = builder.push_step(L0Rule::MulNonNeg(three_c, w2));
    let total = builder.push_step(L0Rule::AddNonNeg(term1, term2));

    let sum_p = a.add(b, limits).ok()?.add(c, limits).ok()?;
    let three_t = t.scale(&BigRational::from_integer(3.into()));
    let lhs_cube = sum_p.pow(3, limits).ok()?;
    let rhs_cube = three_t.pow(3, limits).ok()?;
    let diff_cube = lhs_cube.sub(&rhs_cube, limits).ok()?;
    let cube_ge = builder.push_step(L0Rule::PolyIdentity {
        target: diff_cube.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let sum_nn_aligned = builder.push_step(L0Rule::PolyIdentity {
        target: sum_p.to_expr(),
        base: Some(s_nn),
        ideal_terms: vec![],
    });
    let three_t_nn = builder.push_step(L0Rule::MulNonNeg(three_c, t_nn));
    let three_t_nn = builder.push_step(L0Rule::PolyIdentity {
        target: three_t.to_expr(),
        base: Some(three_t_nn),
        ideal_terms: vec![],
    });
    let step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: sum_nn_aligned,
        rhs_nonneg: three_t_nn,
        sq_diff: cube_ge,
    });
    Some(step)
}

fn poly_homog_deg(p: &Poly) -> Option<u32> {
    if p.is_zero() {
        return None;
    }
    let mut deg: Option<u32> = None;
    for m in p.terms().keys() {
        let d = m.degree();
        if let Some(prev) = deg {
            if prev != d {
                return None;
            }
        } else {
            deg = Some(d);
        }
    }
    deg
}

fn poly_const_term(p: &Poly) -> BigRational {
    p.terms()
        .iter()
        .find(|(m, _)| m.degree() == 0)
        .map(|(_, c)| c.clone())
        .unwrap_or_else(BigRational::zero)
}

/// Pure-L0 3-factor polynomial Hölder inequality:
/// `F_0 * F_1 * F_2 >= (t_1 + ... + t_m)^3` (or `>= RHS` where `(sum t_i)^3 >= RHS` by SOS),
/// where each `F_k` is a sum of `m` (`2 <= m <= 5`) nonnegative monomials `x_{k,i}` and there exist
/// permutations so `x_{0,i} * x_{1,i} * x_{2,i} = t_i^3` identically for every `i`.
/// Certifies via exact pairwise/triple AM-GM3 (`NonNegSquareDiff k = 3`) with ZERO radical lifts.
pub fn prove_via_3factor_holder_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.variables.len() > 12
    {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let mut raw_factors: Vec<Expr> = Vec::new();
    fn collect_mul_exprs(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Mul(a, b) => {
                collect_mul_exprs(a, out);
                collect_mul_exprs(b, out);
            }
            Expr::Pow(base, exp) => {
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && r.denom().is_one()
                    && let Ok(k) = usize::try_from(r.numer())
                    && (1..=3).contains(&k)
                {
                    for _ in 0..k {
                        out.push((**base).clone());
                    }
                    return;
                }
                out.push(e.clone());
            }
            _ => out.push(e.clone()),
        }
    }
    collect_mul_exprs(ge_side, &mut raw_factors);

    let mut const_scale = BigRational::one();
    let mut nonconst_polys: Vec<Poly> = Vec::new();
    for f in &raw_factors {
        if let Ok(c) = f.eval_rational(&BTreeMap::new()) {
            if !c.is_positive() {
                return None;
            }
            const_scale *= c;
            continue;
        }
        let p = Poly::from_expr(f, limits).ok()?;
        nonconst_polys.push(p);
    }
    if nonconst_polys.len() != 3 || !const_scale.is_one() {
        return None;
    }
    let rhs_poly = Poly::from_expr(le_side, limits).ok()?;

    // Extract monomial terms of each factor; optionally split positive constant `k` into `1 + ... + 1`
    // if needed to align term counts (e.g. `(a^3 + 2)(b^3 + 2)(c^3 + 2) >= (a + b + c)^3`).
    let extract_monomials = |p: &Poly, split_const_to: Option<usize>| -> Option<Vec<Poly>> {
        let mut out = Vec::new();
        for (m, c) in p.terms() {
            if !c.is_positive() {
                return None;
            }
            if m.degree() == 0
                && let Some(cnt) = split_const_to
                && cnt >= 2
            {
                let part = c / BigRational::from_integer((cnt as i64).into());
                for _ in 0..cnt {
                    out.push(Poly::constant(part.clone()));
                }
            } else {
                let mut term = Poly::constant(c.clone());
                for (v, &e) in m.powers() {
                    term = term.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                }
                out.push(term);
            }
        }
        Some(out)
    };

    let split_modes: [Option<usize>; 3] = [None, Some(2), Some(3)];
    for split_mode in split_modes {
        let Some(f0) = extract_monomials(&nonconst_polys[0], split_mode) else {
            continue;
        };
        let Some(f1) = extract_monomials(&nonconst_polys[1], split_mode) else {
            continue;
        };
        let Some(f2) = extract_monomials(&nonconst_polys[2], split_mode) else {
            continue;
        };
        let m = f0.len();
        if !(2..=4).contains(&m) || f1.len() != m || f2.len() != m {
            continue;
        }
        // Generate all permutations of 0..m (m <= 4 => at most 24).
        let mut perms: Vec<Vec<usize>> = Vec::new();
        fn gen_perms(cur: &mut Vec<usize>, used: &mut [bool], out: &mut Vec<Vec<usize>>) {
            if cur.len() == used.len() {
                out.push(cur.clone());
                return;
            }
            for i in 0..used.len() {
                if !used[i] {
                    used[i] = true;
                    cur.push(i);
                    gen_perms(cur, used, out);
                    cur.pop();
                    used[i] = false;
                }
            }
        }
        gen_perms(&mut Vec::new(), &mut vec![false; m], &mut perms);

        #[allow(clippy::type_complexity)]
        let mut matched: Option<(Vec<Poly>, Vec<Poly>, Vec<Poly>, Vec<Poly>)> = None;
        'search: for p1 in &perms {
            for p2 in &perms {
                let mut t_vec = Vec::with_capacity(m);
                let mut ok = true;
                for i in 0..m {
                    let Ok(prod) = f0[i]
                        .mul(&f1[p1[i]], limits)
                        .and_then(|x| x.mul(&f2[p2[i]], limits))
                    else {
                        ok = false;
                        break;
                    };
                    if let Some(root) = exact_poly_cbrt(&prod, limits) {
                        t_vec.push(root);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let mut sum_t = Poly::zero();
                    for tp in &t_vec {
                        let Ok(s) = sum_t.add(tp, limits) else {
                            ok = false;
                            break;
                        };
                        sum_t = s;
                    }
                    if !ok {
                        continue;
                    }
                    let Ok(sum_t3) = sum_t.pow(3, limits) else {
                        continue;
                    };
                    if sum_t3 == rhs_poly {
                        let a_vec = f0.clone();
                        let b_vec: Vec<Poly> = p1.iter().map(|&idx| f1[idx].clone()).collect();
                        let c_vec: Vec<Poly> = p2.iter().map(|&idx| f2[idx].clone()).collect();
                        matched = Some((a_vec, b_vec, c_vec, t_vec));
                        break 'search;
                    }
                }
            }
        }

        let Some((xs, ys, zs, ts)) = matched else {
            continue;
        };

        // Certify `xs[i], ys[i], zs[i], ts[i] >= 0` and assemble pure-L0 Holder proof!
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let mut x_nn = Vec::with_capacity(m);
        let mut y_nn = Vec::with_capacity(m);
        let mut z_nn = Vec::with_capacity(m);
        let mut t_nn = Vec::with_capacity(m);
        let mut all_nn = true;
        for i in 0..m {
            let Some(xn) = builder.prove_nonneg(&xs[i].to_expr()) else {
                all_nn = false;
                break;
            };
            let Some(yn) = builder.prove_nonneg(&ys[i].to_expr()) else {
                all_nn = false;
                break;
            };
            let Some(zn) = builder.prove_nonneg(&zs[i].to_expr()) else {
                all_nn = false;
                break;
            };
            let Some(tn) = builder.prove_nonneg(&ts[i].to_expr()) else {
                all_nn = false;
                break;
            };
            x_nn.push(xn);
            y_nn.push(yn);
            z_nn.push(zn);
            t_nn.push(tn);
        }
        if !all_nn {
            continue;
        }

        let mut acc: Option<usize> = None;
        let mut push_acc = |builder: &mut CertBuilder, step: usize| {
            acc = Some(match acc {
                None => step,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, step)),
            });
        };

        let mut ok_steps = true;
        // 1. Pairs `i != j`: `x_i*y_i*z_j + x_i*y_j*z_i + x_j*y_i*z_i >= 3 * t_i^2 * t_j`.
        for i in 0..m {
            for j in 0..m {
                if i == j {
                    continue;
                }
                let Ok(a) = xs[i]
                    .mul(&ys[i], limits)
                    .and_then(|p| p.mul(&zs[j], limits))
                else {
                    ok_steps = false;
                    break;
                };
                let Ok(b) = xs[i]
                    .mul(&ys[j], limits)
                    .and_then(|p| p.mul(&zs[i], limits))
                else {
                    ok_steps = false;
                    break;
                };
                let Ok(c) = xs[j]
                    .mul(&ys[i], limits)
                    .and_then(|p| p.mul(&zs[i], limits))
                else {
                    ok_steps = false;
                    break;
                };
                let Ok(t) = ts[i].pow(2, limits).and_then(|p| p.mul(&ts[j], limits)) else {
                    ok_steps = false;
                    break;
                };
                let a1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i], y_nn[i]));
                let a_nn = builder.push_step(L0Rule::MulNonNeg(a1, z_nn[j]));
                let b1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i], y_nn[j]));
                let b_nn = builder.push_step(L0Rule::MulNonNeg(b1, z_nn[i]));
                let c1 = builder.push_step(L0Rule::MulNonNeg(x_nn[j], y_nn[i]));
                let c_nn = builder.push_step(L0Rule::MulNonNeg(c1, z_nn[i]));
                let t1 = builder.push_step(L0Rule::MulNonNeg(t_nn[i], t_nn[i]));
                let tn = builder.push_step(L0Rule::MulNonNeg(t1, t_nn[j]));
                if let Some(s) =
                    prove_amgm3_exact_l0(&mut builder, &a, a_nn, &b, b_nn, &c, c_nn, &t, tn, limits)
                {
                    push_acc(&mut builder, s);
                } else {
                    ok_steps = false;
                    break;
                }
            }
            if !ok_steps {
                break;
            }
        }
        if !ok_steps {
            continue;
        }
        // 2. Triples `i < j < k`: two cyclic AM-GM3 groups summing to `>= 6 * t_i*t_j*t_k`.
        for i in 0..m {
            for j in (i + 1)..m {
                for k in (j + 1)..m {
                    let Ok(t) = ts[i]
                        .mul(&ts[j], limits)
                        .and_then(|p| p.mul(&ts[k], limits))
                    else {
                        ok_steps = false;
                        break;
                    };
                    let t1 = builder.push_step(L0Rule::MulNonNeg(t_nn[i], t_nn[j]));
                    let tn = builder.push_step(L0Rule::MulNonNeg(t1, t_nn[k]));
                    for [(i1, j1, k1), (i2, j2, k2), (i3, j3, k3)] in [
                        [(i, j, k), (j, k, i), (k, i, j)],
                        [(i, k, j), (j, i, k), (k, j, i)],
                    ] {
                        let Ok(a) = xs[i1]
                            .mul(&ys[j1], limits)
                            .and_then(|p| p.mul(&zs[k1], limits))
                        else {
                            ok_steps = false;
                            break;
                        };
                        let Ok(b) = xs[i2]
                            .mul(&ys[j2], limits)
                            .and_then(|p| p.mul(&zs[k2], limits))
                        else {
                            ok_steps = false;
                            break;
                        };
                        let Ok(c) = xs[i3]
                            .mul(&ys[j3], limits)
                            .and_then(|p| p.mul(&zs[k3], limits))
                        else {
                            ok_steps = false;
                            break;
                        };
                        let a1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i1], y_nn[j1]));
                        let a_nn = builder.push_step(L0Rule::MulNonNeg(a1, z_nn[k1]));
                        let b1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i2], y_nn[j2]));
                        let b_nn = builder.push_step(L0Rule::MulNonNeg(b1, z_nn[k2]));
                        let c1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i3], y_nn[j3]));
                        let c_nn = builder.push_step(L0Rule::MulNonNeg(c1, z_nn[k3]));
                        if let Some(s) = prove_amgm3_exact_l0(
                            &mut builder,
                            &a,
                            a_nn,
                            &b,
                            b_nn,
                            &c,
                            c_nn,
                            &t,
                            tn,
                            limits,
                        ) {
                            push_acc(&mut builder, s);
                        } else {
                            ok_steps = false;
                            break;
                        }
                    }
                    if !ok_steps {
                        break;
                    }
                }
                if !ok_steps {
                    break;
                }
            }
            if !ok_steps {
                break;
            }
        }
        if !ok_steps {
            continue;
        }
        let Some(sum_step) = acc else {
            continue;
        };
        let target_p = Poly::from_expr(ge_side, limits)
            .ok()?
            .sub(&rhs_poly, limits)
            .ok()?;
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target_p.to_expr(),
            base: Some(sum_step),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 degree-3 constraint cube homogenization:
/// Given a homogeneous degree-3 equality `H(x) = K > 0` (e.g. `a^3 + b^3 + c^3 = 3`, `a*b*c = 1`)
/// and a rational/polynomial goal `A >= B` (or `>`, `<=`, `<`) whose cleared sides `A, B >= 0`
/// are homogeneous of different degrees `d_a != d_b` with `1 <= |d_a - d_b| <= 3`:
/// cubes both sides (`A^3 >= B^3` via `NonNegSquareDiff { k: 3 }`), homogenizes by `(H/K)^|d_a-d_b|`
/// to degree `3 * max(d_a, d_b) <= 12`, and certifies with `solve_homog_no_unit`.
pub fn prove_via_deg3_cube_homog(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
    ) || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return None;
    }
    let (ge_side, le_side, is_strict) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs, false),
        RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs, false),
        RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, true),
        _ => return None,
    };

    let (nl, dl) = Poly::rational_from_expr(ge_side, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(le_side, limits).ok()?;
    let a_poly = nl.mul(&dr, limits).ok()?;
    let b_poly = nr.mul(&dl, limits).ok()?;
    let deg_a = poly_homog_deg(&a_poly)?;
    let deg_b = poly_homog_deg(&b_poly)?;
    if deg_a == deg_b {
        return None;
    }
    let diff = deg_a.abs_diff(deg_b);
    let max_d = deg_a.max(deg_b);
    if diff == 0 || diff > 3 || 3 * max_d > 12 {
        return None;
    }

    // Find a homogeneous degree-3 equality assumption `H(x) = K` with `K > 0`.
    let mut eq_cands: Vec<(usize, Poly, BigRational, bool)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok((anl, adl)) = Poly::rational_from_expr(&a.lhs, limits) else {
            continue;
        };
        let Ok((anr, adr)) = Poly::rational_from_expr(&a.rhs, limits) else {
            continue;
        };
        if adl != Poly::one() || adr != Poly::one() {
            continue;
        }
        let Ok(p) = anl.sub(&anr, limits) else {
            continue;
        };
        let c = poly_const_term(&p);
        let nonconst = p.sub(&Poly::constant(c.clone()), limits).ok()?;
        if poly_homog_deg(&nonconst) != Some(3) {
            continue;
        }
        if c.is_negative() {
            // `nonconst - (-c) = 0`, so `H = nonconst`, `K = -c > 0`, `assume_is_h_minus_k = true`.
            eq_cands.push((idx, nonconst, -c, true));
        } else if c.is_positive() {
            // `-nonconst - c = 0` -> `(-nonconst) = c > 0`, `assume_is_h_minus_k = false`.
            eq_cands.push((idx, nonconst.neg(), c, false));
        }
    }
    if eq_cands.is_empty() {
        return None;
    }

    let mut base_b = CertBuilder::new(limits);
    base_b.seed_assumptions(problem);
    let mut g_budget = 8usize;
    let mut g_helper = |ob: &proof::DomainObligation| {
        crate::sos::prove_domain_obligation(ob, &mut g_budget, limits)
    };
    if !base_b.guard_all_denominators_with(problem, ge_side, &mut g_helper)
        || !base_b.guard_all_denominators_with(problem, le_side, &mut g_helper)
    {
        return None;
    }
    let a_nn = base_b.prove_nonneg(&a_poly.to_expr())?;
    let b_nn = base_b.prove_nonneg(&b_poly.to_expr())?;

    let a3 = a_poly.pow(3, limits).ok()?;
    let b3 = b_poly.pow(3, limits).ok()?;

    for (eq_idx, h_poly, k_val, assume_is_h_minus_k) in eq_cands {
        let h_pow = h_poly.pow(diff, limits).ok()?;
        let k_pow = k_val.pow(diff as i32);
        let homog_poly = if deg_a > deg_b {
            // `A^3 * K^diff - B^3 * H^diff >= 0`
            a3.scale(&k_pow)
                .sub(&b3.mul(&h_pow, limits).ok()?, limits)
                .ok()?
        } else {
            // `A^3 * H^diff - B^3 * K^diff >= 0`
            a3.mul(&h_pow, limits)
                .ok()?
                .sub(&b3.scale(&k_pow), limits)
                .ok()?
        };
        if poly_homog_deg(&homog_poly) != Some(3 * max_d) {
            continue;
        }
        let non_unit_assumps: Vec<Relation> = problem
            .assumptions
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != eq_idx)
            .map(|(_, r)| r.clone())
            .collect();
        let homog_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: non_unit_assumps,
            goal: Relation {
                lhs: homog_poly.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::int(0),
            },
        };
        let Some(homog_cert) = solve_homog_no_unit(&homog_prob, strategy, config, limits) else {
            continue;
        };
        let orig_indices: Vec<usize> = (0..problem.assumptions.len())
            .filter(|&i| i != eq_idx)
            .collect();
        let wrap_leaf = |_leaf_prob: &Problem, leaf_cert: &ProofCert| -> Option<ProofCert> {
            if leaf_cert.homogenization.is_some() || !leaf_cert.radical_lifts.is_empty() {
                return None;
            }
            let mut b = CertBuilder::new(limits);
            b.steps.extend(base_b.steps.iter().cloned());
            b.denom_guards.extend(base_b.denom_guards.iter().cloned());
            b.radical_lifts.extend(base_b.radical_lifts.iter().cloned());
            let off = b.steps.len();
            for r in &leaf_cert.steps {
                let mapped = match r {
                    L0Rule::Assume(i) => {
                        if let Some(&orig_i) = orig_indices.get(*i) {
                            L0Rule::Assume(orig_i)
                        } else {
                            L0Rule::Assume(problem.assumptions.len() + (*i - orig_indices.len()))
                        }
                    }
                    other => shift_rule(other, off),
                };
                b.push_step(mapped);
            }
            let h_concl = leaf_cert.conclusion + off;
            let eq_step = b.push_step(L0Rule::Assume(eq_idx));
            // `H^diff - K^diff = (H - K) * sum_{j=0..diff-1} H^j * K^{diff-1-j}`.
            let mut geom = Poly::zero();
            for j in 0..diff {
                let hj = h_poly.pow(j, limits).ok()?;
                let kj = k_val.pow((diff - 1 - j) as i32);
                geom = geom.add(&hj.scale(&kj), limits).ok()?;
            }
            let mult_base = if deg_a > deg_b {
                b3.mul(&geom, limits).ok()?
            } else {
                a3.mul(&geom, limits).ok()?.neg()
            };
            let ideal_coeff = if assume_is_h_minus_k {
                mult_base
            } else {
                mult_base.neg()
            };
            let diff3 = a3.sub(&b3, limits).ok()?;
            let scaled_diff3 = diff3.scale(&k_pow);
            let scaled_step = b.push_step(L0Rule::PolyIdentity {
                target: scaled_diff3.to_expr(),
                base: Some(h_concl),
                ideal_terms: vec![(ideal_coeff.to_expr(), eq_step)],
            });
            let k_pow_pos = b.push_step(L0Rule::ConstPos(k_pow.clone()));
            let diff3_step = b.push_step(L0Rule::DivPosFactor {
                product_step: scaled_step,
                pos_factor_step: k_pow_pos,
                quotient: diff3.to_expr(),
            });
            let ab_step = b.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: a_nn,
                rhs_nonneg: b_nn,
                sq_diff: diff3_step,
            });
            let concl = b.push_step(L0Rule::PolyIdentity {
                target: a_poly.sub(&b_poly, limits).ok()?.to_expr(),
                base: Some(ab_step),
                ideal_terms: vec![],
            });
            Some(b.finish(concl))
        };
        let lifted = if homog_cert.case_split.is_none() {
            wrap_leaf(problem, &homog_cert)
        } else {
            lift_case_split_cert(problem, &homog_cert, limits, &wrap_leaf)
        };
        if let Some(cert) = lifted
            && verify_proof(problem, &cert, limits).is_ok()
        {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Real Even-Power Sum Bound (`sum v_i^(2m) = R^(2m) |- sum v_i^(2m+1) <= R^(2m+1)`):
/// Works over ALL real variables (ZERO sign assumptions needed!) using:
/// 1. `R^(2m) - v_i^(2m) = sum_{j != i} v_j^(2m) >= 0` -> repeatedly divide by positive
///    `R^(2^t) + v_i^(2^t) > 0` (`DivPosFactor`) down to `R^2 - v_i^2 >= 0`,
/// 2. `2*R*(R - v_i) = (R^2 - v_i^2) + (R - v_i)^2 >= 0` -> `DivPosFactor` by `2*R > 0` -> `R - v_i >= 0`,
/// 3. `sum_i v_i^(2m) * (R - v_i) = R * sum v_i^(2m) - sum v_i^(2m+1) = R^(2m+1) - sum v_i^(2m+1) >= 0`!
pub fn prove_via_even_power_sum_bound_l0(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Le | RelOp::Ge)
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=8).contains(&n) {
        return None;
    }
    let (le_side, ge_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let goal_num = Poly::from_expr(ge_side, limits)
        .ok()?
        .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
        .ok()?;
    let g_const = poly_const_term(&goal_num);
    if !g_const.is_positive() {
        return None;
    }
    // Check if `goal_num == C_goal - sum_i v_i^p` for some odd `p in {3, 5, 7, 9}` (with `p - 1` a power of 2 or 2).
    let mut odd_p: Option<u32> = None;
    for p in [3u32, 5, 7, 9] {
        let mut s = Poly::zero();
        for v in &problem.variables {
            s = s.add(&Poly::var(v).pow(p, limits).ok()?, limits).ok()?;
        }
        if goal_num == Poly::constant(g_const.clone()).sub(&s, limits).ok()? {
            odd_p = Some(p);
            break;
        }
    }
    let p = odd_p?;
    let even_d = p - 1; // 2, 4, 6, 8
    if !matches!(even_d, 2 | 4 | 8) {
        return None;
    }

    // Find equality assumption `sum_i v_i^even_d = K` where `K = R^even_d` and `C_goal >= R^p`!
    for (eq_idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok(ep) = Poly::from_expr(&a.lhs, limits)
            .and_then(|l| Poly::from_expr(&a.rhs, limits).and_then(|r| l.sub(&r, limits)))
        else {
            continue;
        };
        let mut sum_even = Poly::zero();
        for v in &problem.variables {
            sum_even = sum_even
                .add(&Poly::var(v).pow(even_d, limits).ok()?, limits)
                .ok()?;
        }
        let c = poly_const_term(&ep);
        let (k_val, assume_is_sum_minus_k) = if ep
            == sum_even.sub(&Poly::constant(-&c), limits).ok()?
            && c.is_negative()
        {
            (-c, true)
        } else if ep == Poly::constant(c.clone()).sub(&sum_even, limits).ok()? && c.is_positive() {
            (c, false)
        } else {
            continue;
        };
        // Check `k_val = r^even_d` for exact positive rational `r`!
        let r_opt = match even_d {
            2 => {
                let ns = k_val.numer().sqrt();
                let ds = k_val.denom().sqrt();
                if &ns * &ns == *k_val.numer() && &ds * &ds == *k_val.denom() {
                    Some(BigRational::new(ns, ds))
                } else {
                    None
                }
            }
            4 => {
                let n1 = k_val.numer().sqrt();
                let d1 = k_val.denom().sqrt();
                let n2 = n1.sqrt();
                let d2 = d1.sqrt();
                if &n1 * &n1 == *k_val.numer()
                    && &d1 * &d1 == *k_val.denom()
                    && &n2 * &n2 == n1
                    && &d2 * &d2 == d1
                {
                    Some(BigRational::new(n2, d2))
                } else {
                    None
                }
            }
            8 => {
                let n1 = k_val.numer().sqrt();
                let d1 = k_val.denom().sqrt();
                let n2 = n1.sqrt();
                let d2 = d1.sqrt();
                let n3 = n2.sqrt();
                let d3 = d2.sqrt();
                if &n1 * &n1 == *k_val.numer()
                    && &d1 * &d1 == *k_val.denom()
                    && &n2 * &n2 == n1
                    && &d2 * &d2 == d1
                    && &n3 * &n3 == n2
                    && &d3 * &d3 == d2
                {
                    Some(BigRational::new(n3, d3))
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(r_val) = r_opt else {
            continue;
        };
        let r_pow_p = r_val.pow(p as i32);
        if g_const < r_pow_p {
            continue;
        }

        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(problem);
        let eq_step = b.push_step(L0Rule::Assume(eq_idx));
        let mut total_acc: Option<usize> = None;
        let r2 = &r_val * &r_val;
        let two_r = BigRational::from_integer(2.into()) * &r_val;
        let two_r_pos = b.push_step(L0Rule::ConstPos(two_r));
        let eq_sign = if assume_is_sum_minus_k {
            Expr::int(-1)
        } else {
            Expr::int(1)
        };

        let mut ok = true;
        for i in 0..n {
            let vi = &problem.variables[i];
            // 1. Prove `K - v_i^even_d = sum_{j != i} (v_j^(even_d/2))^2 >= 0`!
            let mut sum_sq: Option<usize> = None;
            for (j, vj) in problem.variables.iter().enumerate() {
                if j == i {
                    continue;
                }
                let Ok(half_p) = Poly::var(vj).pow(even_d / 2, limits) else {
                    ok = false;
                    break;
                };
                let sq = b.push_step(L0Rule::SquareNonNeg(half_p.to_expr()));
                sum_sq = Some(match sum_sq {
                    None => sq,
                    Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, sq)),
                });
            }
            let Some(sum_sq_s) = sum_sq else {
                ok = false;
                break;
            };
            let Ok(vi_even) = Poly::var(vi).pow(even_d, limits) else {
                ok = false;
                break;
            };
            let Ok(k_minus_vi_even) = Poly::constant(k_val.clone()).sub(&vi_even, limits) else {
                ok = false;
                break;
            };
            let mut cur_step = b.push_step(L0Rule::PolyIdentity {
                target: k_minus_vi_even.to_expr(),
                base: Some(sum_sq_s),
                ideal_terms: vec![(eq_sign.clone(), eq_step)],
            });
            // 2. Repeatedly halve `even_d -> even_d/2 -> ... -> 2` via `DivPosFactor` on `R^t + v_i^t > 0`!
            let mut cur_d = even_d;
            while cur_d > 2 {
                let half_d = cur_d / 2;
                let r_half = r_val.pow(half_d as i32);
                let Ok(v_half) = Poly::var(vi).pow(half_d, limits) else {
                    ok = false;
                    break;
                };
                let Ok(v_q) = Poly::var(vi).pow(half_d / 2, limits) else {
                    ok = false;
                    break;
                };
                let r_half_pos = b.push_step(L0Rule::ConstPos(r_half.clone()));
                let v_half_nn = b.push_step(L0Rule::SquareNonNeg(v_q.to_expr()));
                let pos_fac = b.push_step(L0Rule::AddNonNeg(r_half_pos, v_half_nn));
                let Ok(pos_fac_p) = Poly::constant(r_half.clone()).add(&v_half, limits) else {
                    ok = false;
                    break;
                };
                let pos_fac = b.push_step(L0Rule::PolyIdentity {
                    target: pos_fac_p.to_expr(),
                    base: Some(pos_fac),
                    ideal_terms: vec![],
                });
                let Ok(next_diff) = Poly::constant(r_half).sub(&v_half, limits) else {
                    ok = false;
                    break;
                };
                cur_step = b.push_step(L0Rule::DivPosFactor {
                    product_step: cur_step,
                    pos_factor_step: pos_fac,
                    quotient: next_diff.to_expr(),
                });
                cur_d = half_d;
            }
            if !ok {
                break;
            }
            // 3. `cur_step` proves `R^2 - v_i^2 >= 0` -> `2*R*(R - v_i) = (R^2 - v_i^2) + (R - v_i)^2 >= 0`!
            let Ok(r_minus_v) = Poly::constant(r_val.clone()).sub(&Poly::var(vi), limits) else {
                ok = false;
                break;
            };
            let sq_rmv = b.push_step(L0Rule::SquareNonNeg(r_minus_v.to_expr()));
            let sum_rmv = b.push_step(L0Rule::AddNonNeg(cur_step, sq_rmv));
            let scaled_rmv = b.push_step(L0Rule::PolyIdentity {
                target: r_minus_v
                    .scale(&(BigRational::from_integer(2.into()) * &r_val))
                    .to_expr(),
                base: Some(sum_rmv),
                ideal_terms: vec![],
            });
            let r_minus_v_nn = b.push_step(L0Rule::DivPosFactor {
                product_step: scaled_rmv,
                pos_factor_step: two_r_pos,
                quotient: r_minus_v.to_expr(),
            });
            let Ok(v_half_all) = Poly::var(vi).pow(even_d / 2, limits) else {
                ok = false;
                break;
            };
            let vi_even_nn = b.push_step(L0Rule::SquareNonNeg(v_half_all.to_expr()));
            let term = b.push_step(L0Rule::MulNonNeg(vi_even_nn, r_minus_v_nn));
            total_acc = Some(match total_acc {
                None => term,
                Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
        if !ok {
            continue;
        }
        let Some(mut acc_s) = total_acc else {
            continue;
        };
        if g_const > r_pow_p {
            let extra = b.push_step(L0Rule::ConstPos(&g_const - &r_pow_p));
            acc_s = b.push_step(L0Rule::AddNonNeg(acc_s, extra));
        }
        let _ = r2;
        let eq_scale = if assume_is_sum_minus_k {
            Expr::Num(-r_val.clone())
        } else {
            Expr::Num(r_val.clone())
        };
        let concl = b.push_step(L0Rule::PolyIdentity {
            target: goal_num.to_expr(),
            base: Some(acc_s),
            ideal_terms: vec![(eq_scale, eq_step)],
        });
        let cert = b.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 4-factor Cauchy-Hölder prover for `c * F_0(v_0)*F_1(v_1)*F_2(v_2)*F_3(v_3) >= c_le * (v_0+v_1+v_2+v_3)^4`:
/// Certifies each univariate `F_k(v_k) >= v_k^4 + 3` via SOS, then proves
/// `(v_0^4+3)*(v_1^4+3) >= (v_0^2+v_1^2+2)^2`, `(v_2^4+3)*(v_3^4+3) >= (v_2^2+v_3^2+2)^2`,
/// and `(v_0^2+v_1^2+2)*(v_2^2+v_3^2+2) >= (v_0+v_1+v_2+v_3)^2` by exact SOS identities.
pub fn prove_via_4factor_holder_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        || problem.variables.len() != 4
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    fn collect_mul(e: &Expr, c: &mut BigRational, out: &mut Vec<Expr>) {
        if let Ok(r) = e.eval_rational(&BTreeMap::new()) {
            *c *= r;
            return;
        }
        if let Expr::Mul(a, b) = e {
            collect_mul(a, c, out);
            collect_mul(b, c, out);
        } else {
            out.push(e.clone());
        }
    }
    let mut ge_c = BigRational::one();
    let mut ge_facs: Vec<Expr> = Vec::new();
    collect_mul(ge_side, &mut ge_c, &mut ge_facs);
    if ge_facs.len() != 4 || !ge_c.is_positive() {
        return None;
    }

    let mut s_poly = Poly::zero();
    for v in &problem.variables {
        s_poly = s_poly.add(&Poly::var(v), limits).ok()?;
    }
    let s4 = s_poly.pow(4, limits).ok()?;
    let le_poly = Poly::from_expr(le_side, limits).ok()?;
    let q_le = exact_poly_div(&le_poly, &s4, limits)?;
    let c_le = q_le.as_constant()?;
    if !c_le.is_positive() || c_le > ge_c {
        return None;
    }

    // Match each factor `F_k` to a distinct variable `v_k`.
    let mut matched: Vec<(String, Poly)> = Vec::with_capacity(4);
    let mut used = std::collections::BTreeSet::new();
    for fe in &ge_facs {
        let fvs = fe.free_vars();
        if fvs.len() != 1 {
            return None;
        }
        let v = fvs.into_iter().next()?;
        if !problem.variables.contains(&v) || !used.insert(v.clone()) {
            return None;
        }
        let fp = Poly::from_expr(fe, limits).ok()?;
        if fp.degree() > 10 {
            return None;
        }
        matched.push((v, fp));
    }
    if matched.len() != 4 {
        return None;
    }

    let three_p = Poly::constant(BigRational::from_integer(BigInt::from(3)));
    let mut diff_certs: Vec<(Poly, ProofCert)> = Vec::with_capacity(4);
    for (v, fp) in &matched {
        let low = Poly::var(v)
            .pow(4, limits)
            .ok()?
            .add(&three_p, limits)
            .ok()?;
        let diff = fp.sub(&low, limits).ok()?;
        let dp = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: diff.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let dc = crate::sos::prove_inequality_sos_no_homog(&dp, 2, 10, 4, limits)?;
        if dc.homogenization.is_some() || dc.case_split.is_some() || !dc.radical_lifts.is_empty() {
            return None;
        }
        diff_certs.push((low, dc));
    }

    let mut b = CertBuilder::new(limits);
    b.seed_assumptions(problem);
    let mut low_nn: Vec<usize> = Vec::with_capacity(4);
    let mut diff_nn: Vec<usize> = Vec::with_capacity(4);
    let mut fac_nn: Vec<usize> = Vec::with_capacity(4);
    for (k, (v, _)) in matched.iter().enumerate() {
        let v2 = Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2));
        let sq_v2 = b.push_step(L0Rule::SquareNonNeg(v2));
        let c3 = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
        let l_sum = b.push_step(L0Rule::AddNonNeg(sq_v2, c3));
        let l_id = b.push_step(L0Rule::PolyIdentity {
            target: diff_certs[k].0.to_expr(),
            base: Some(l_sum),
            ideal_terms: vec![],
        });
        let off = b.steps.len();
        for r in &diff_certs[k].1.steps {
            b.push_step(shift_rule(r, off));
        }
        let ds = diff_certs[k].1.conclusion + off;
        let fs = b.push_step(L0Rule::AddNonNeg(l_id, ds));
        low_nn.push(l_id);
        diff_nn.push(ds);
        fac_nn.push(fs);
    }

    // Helper: emit `(v_a^4 + 3)*(v_b^4 + 3) - (v_a^2 + v_b^2 + 2)^2 >= 0` and lift to `F_a*F_b - P^2 >= 0`.
    let mut pair_sq_diff = |ia: usize, ib: usize| -> Option<(usize, usize)> {
        let va = Expr::Var(matched[ia].0.clone());
        let vb = Expr::Var(matched[ib].0.clone());
        let va2 = Expr::mk_pow(va.clone(), Expr::int(2));
        let vb2 = Expr::mk_pow(vb.clone(), Expr::int(2));
        let t1 = b.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::mk_mul(va2.clone(), vb2.clone()),
            Expr::int(1),
        )));
        let s2 = b.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            va2.clone(),
            Expr::int(1),
        )));
        let s3 = b.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            vb2.clone(),
            Expr::int(1),
        )));
        let c2a = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
        let t2 = b.push_step(L0Rule::MulNonNeg(c2a, s2));
        let c2b = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
        let t3 = b.push_step(L0Rule::MulNonNeg(c2b, s3));
        let s12 = b.push_step(L0Rule::AddNonNeg(t1, t2));
        let low_pair_diff = b.push_step(L0Rule::AddNonNeg(s12, t3));

        // `F_a * F_b - low_a * low_b = diff_a * F_b + low_a * diff_b >= 0`.
        let lift1 = b.push_step(L0Rule::MulNonNeg(diff_nn[ia], fac_nn[ib]));
        let lift2 = b.push_step(L0Rule::MulNonNeg(low_nn[ia], diff_nn[ib]));
        let lift_sum = b.push_step(L0Rule::AddNonNeg(lift1, lift2));
        let full_diff = b.push_step(L0Rule::AddNonNeg(lift_sum, low_pair_diff));

        let p_expr = Expr::mk_add(Expr::mk_add(va2, vb2), Expr::int(2));
        let p_sq = b.push_step(L0Rule::SquareNonNeg(p_expr));
        let fa_fb_nn = b.push_step(L0Rule::MulNonNeg(fac_nn[ia], fac_nn[ib]));
        let _ = fa_fb_nn;
        Some((full_diff, p_sq))
    };

    let (d01, p_sq) = pair_sq_diff(0, 1)?;
    let (d23, q_sq) = pair_sq_diff(2, 3)?;
    let f23_nn = b.push_step(L0Rule::MulNonNeg(fac_nn[2], fac_nn[3]));
    // `F0*F1*F2*F3 - P^2*Q^2 = (F0*F1 - P^2)*(F2*F3) + P^2*(F2*F3 - Q^2) >= 0`.
    let m1 = b.push_step(L0Rule::MulNonNeg(d01, f23_nn));
    let m2 = b.push_step(L0Rule::MulNonNeg(p_sq, d23));
    let prod_minus_pq2 = b.push_step(L0Rule::AddNonNeg(m1, m2));

    // `P*Q - S^2 = (v0-v1)^2 + (v2-v3)^2 + (v0*v2-1)^2 + (v0*v3-1)^2 + (v1*v2-1)^2 + (v1*v3-1)^2 >= 0`.
    let v0 = Expr::Var(matched[0].0.clone());
    let v1 = Expr::Var(matched[1].0.clone());
    let v2 = Expr::Var(matched[2].0.clone());
    let v3 = Expr::Var(matched[3].0.clone());
    let sq_terms = [
        Expr::mk_sub(v0.clone(), v1.clone()),
        Expr::mk_sub(v2.clone(), v3.clone()),
        Expr::mk_sub(Expr::mk_mul(v0.clone(), v2.clone()), Expr::int(1)),
        Expr::mk_sub(Expr::mk_mul(v0.clone(), v3.clone()), Expr::int(1)),
        Expr::mk_sub(Expr::mk_mul(v1.clone(), v2.clone()), Expr::int(1)),
        Expr::mk_sub(Expr::mk_mul(v1.clone(), v3.clone()), Expr::int(1)),
    ];
    let mut pq_minus_s2 = b.push_step(L0Rule::SquareNonNeg(sq_terms[0].clone()));
    for st in &sq_terms[1..] {
        let s = b.push_step(L0Rule::SquareNonNeg(st.clone()));
        pq_minus_s2 = b.push_step(L0Rule::AddNonNeg(pq_minus_s2, s));
    }
    let p_nn = {
        let a2 = b.push_step(L0Rule::SquareNonNeg(v0.clone()));
        let b2 = b.push_step(L0Rule::SquareNonNeg(v1.clone()));
        let ab = b.push_step(L0Rule::AddNonNeg(a2, b2));
        let c2 = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
        b.push_step(L0Rule::AddNonNeg(ab, c2))
    };
    let q_nn = {
        let c2 = b.push_step(L0Rule::SquareNonNeg(v2.clone()));
        let d2 = b.push_step(L0Rule::SquareNonNeg(v3.clone()));
        let cd = b.push_step(L0Rule::AddNonNeg(c2, d2));
        let k2 = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
        b.push_step(L0Rule::AddNonNeg(cd, k2))
    };
    let pq_nn = b.push_step(L0Rule::MulNonNeg(p_nn, q_nn));
    let s2_nn = b.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
    let pq_plus_s2 = b.push_step(L0Rule::AddNonNeg(pq_nn, s2_nn));
    let pq2_minus_s4 = b.push_step(L0Rule::MulNonNeg(pq_minus_s2, pq_plus_s2));
    let _ = q_sq;

    let raw_diff = b.push_step(L0Rule::AddNonNeg(prod_minus_pq2, pq2_minus_s4));
    let c_step = b.push_step(L0Rule::ConstPos(ge_c.clone()));
    let mut final_base = b.push_step(L0Rule::MulNonNeg(c_step, raw_diff));
    if ge_c > c_le {
        let slack_c = b.push_step(L0Rule::ConstPos(&ge_c - &c_le));
        let s4_nn = b.push_step(L0Rule::SquareNonNeg(s_poly.pow(2, limits).ok()?.to_expr()));
        let slack = b.push_step(L0Rule::MulNonNeg(slack_c, s4_nn));
        final_base = b.push_step(L0Rule::AddNonNeg(final_base, slack));
    }

    let ge_poly = Poly::from_expr(ge_side, limits).ok()?;
    let target_p = ge_poly.sub(&le_poly, limits).ok()?;
    let concl = b.push_step(L0Rule::PolyIdentity {
        target: target_p.to_expr(),
        base: Some(final_base),
        ideal_terms: vec![],
    });
    let cert = b.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Fast pre-SOS dispatcher for high-degree 3-var equality-constrained problems:
/// (a) `>= 2` polynomial equalities including a degree-1 equality -> `prove_via_linear_eq_elim`
///     before non-homogeneous SOS spends 15s (e.g. `a+b+c=2, a^2+b^2+c^2=2 |- abc <= 4/27`).
/// (b) Single linear sum equality (`sum c_i v_i = K`) with cleared goal degree `>= 5` ->
///     `prove_via_expr_eq_homog` first (e.g. `a+b+c=3 |- prod(a^2-ab+b^2) <= 12`).
/// (c) Even-square equality elimination (`v^2 = R(other)` with `deg R <= 2`, `v` occurring only
///     in even powers in the goal) -> 2-var SOS with `R(other) >= 0` (`a^2+bc=1 |- sum 1/(a^2+1) <= 5/2`).
pub fn prove_via_fast_highdeg_homog_or_elim(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || problem.variables.len() != 3
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || problem.assumptions.iter().any(|a| {
            a.lhs.has_radicals() || a.rhs.has_radicals() || a.lhs.has_abs() || a.rhs.has_abs()
        })
    {
        return None;
    }

    let mut eq_polys: Vec<(usize, Poly)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || !a.lhs.denominators().is_empty() || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        if let (Ok(lp), Ok(rp)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) && let Ok(diff) = lp.sub(&rp, limits)
            && !diff.is_zero()
        {
            eq_polys.push((idx, diff));
        }
    }
    if eq_polys.is_empty() {
        return None;
    }

    // Even-square equality elimination: `c * v^2 + rem(other) = 0` (`deg rem <= 2`),
    // where `v` appears only in even powers in the cleared goal numerator.
    let _ = (strategy, config);
    if eq_polys.len() == 1 && eq_polys[0].1.degree() == 2 {
        let (eq_idx, ref eq_p) = eq_polys[0];
        let (Ok((gnl, gdl)), Ok((gnr, gdr))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        ) else {
            return None;
        };
        let g_raw = gnl
            .mul(&gdr, limits)
            .ok()?
            .sub(&gnr.mul(&gdl, limits).ok()?, limits)
            .ok()?;
        let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
        let goal_num = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => g_raw,
            RelOp::Le | RelOp::Lt => g_raw.neg(),
            _ => return None,
        };
        if goal_num.degree() > 8 {
            return None;
        }
        for elim_v in &problem.variables {
            // Check `eq_p = c * elim_v^2 + rem(other)` with `c != 0`, no odd `elim_v`, no cross `elim_v`.
            let mut c_v2 = BigRational::zero();
            let mut rem = Poly::zero();
            let mut valid_eq = true;
            for (m, c) in eq_p.terms() {
                let e = m.powers().get(elim_v).copied().unwrap_or(0);
                if e == 2 && m.degree() == 2 {
                    c_v2 += c;
                } else if e == 0 {
                    let t_poly = Poly::from_terms(BTreeMap::from([(m.clone(), c.clone())]));
                    rem = rem.add(&t_poly, limits).ok()?;
                } else {
                    valid_eq = false;
                    break;
                }
            }
            if !valid_eq || c_v2.is_zero() || rem.degree() > 2 {
                continue;
            }
            // Check `goal_num` has only even powers of `elim_v`, and other assumptions don't mention `elim_v`.
            if !goal_num
                .terms()
                .keys()
                .all(|m| m.powers().get(elim_v).copied().unwrap_or(0) % 2 == 0)
            {
                continue;
            }
            let mut other_assump_map: Vec<(usize, Relation)> = Vec::new();
            let mut ok_assumps = true;
            for (i, a) in problem.assumptions.iter().enumerate() {
                if i == eq_idx {
                    continue;
                }
                if a.lhs.free_vars().contains(elim_v) || a.rhs.free_vars().contains(elim_v) {
                    ok_assumps = false;
                    break;
                }
                other_assump_map.push((i, a.clone()));
            }
            if !ok_assumps {
                continue;
            }
            let neg_inv_c = -BigRational::one() / &c_v2;
            let r_poly = rem.scale(&neg_inv_c);
            // Substitute `elim_v^{2k} -> r_poly^k` into `goal_num`.
            let mut child_num = Poly::zero();
            let mut sub_ok = true;
            for (m, c) in goal_num.terms() {
                let e = m.powers().get(elim_v).copied().unwrap_or(0);
                let mut new_pows = m.powers().clone();
                new_pows.remove(elim_v);
                let mut term = Poly::from_terms(BTreeMap::from([(
                    expr::Monomial::from_powers(new_pows),
                    c.clone(),
                )]));
                if e > 0 {
                    let Ok(rk) = r_poly.pow(e / 2, limits) else {
                        sub_ok = false;
                        break;
                    };
                    let Ok(prod) = term.mul(&rk, limits) else {
                        sub_ok = false;
                        break;
                    };
                    term = prod;
                }
                let Ok(ns) = child_num.add(&term, limits) else {
                    sub_ok = false;
                    break;
                };
                child_num = ns;
            }
            if !sub_ok || child_num.degree() > 8 {
                continue;
            }
            let diff_p = goal_num.sub(&child_num, limits).ok()?;
            let Some(q_ideal) = exact_poly_div(&diff_p, eq_p, limits) else {
                continue;
            };
            let other_vars: Vec<String> = problem
                .variables
                .iter()
                .filter(|v| *v != elim_v)
                .cloned()
                .collect();
            let mut child_assumps = vec![Relation {
                lhs: r_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            }];
            for (_, rel) in &other_assump_map {
                child_assumps.push(rel.clone());
            }
            let child_prob = Problem {
                variables: other_vars,
                assumptions: child_assumps,
                goal: Relation {
                    lhs: child_num.to_expr(),
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            };
            let _g =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(500));
            let Some(cc) = crate::sos::prove_inequality_sos_no_homog(&child_prob, 2, 6, 3, limits)
            else {
                continue;
            };
            if cc.homogenization.is_some()
                || cc.case_split.is_some()
                || !cc.radical_lifts.is_empty()
            {
                continue;
            }

            let mut b = CertBuilder::new(limits);
            b.seed_assumptions(problem);
            let mut g_bud = 8usize;
            let mut gh = |ob: &proof::DomainObligation| {
                crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
            };
            if !crate::sos::guard_all_denominators_nested(
                &mut b,
                problem,
                &problem.goal.lhs,
                &mut gh,
                limits,
            ) || !crate::sos::guard_all_denominators_nested(
                &mut b,
                problem,
                &problem.goal.rhs,
                &mut gh,
                limits,
            ) {
                continue;
            }
            let eq_step = b.push_step(L0Rule::Assume(eq_idx));
            let sq_v = b.push_step(L0Rule::SquareNonNeg(Expr::Var(elim_v.clone())));
            // `r_poly - v^2 = (-1/c_v2) * eq_p`
            let r_nn = b.push_step(L0Rule::PolyIdentity {
                target: r_poly.to_expr(),
                base: Some(sq_v),
                ideal_terms: vec![(Expr::Num(neg_inv_c), eq_step)],
            });
            let mut step_map: Vec<usize> = Vec::with_capacity(cc.steps.len());
            for rule in &cc.steps {
                let mapped = match rule {
                    L0Rule::Assume(0) => {
                        step_map.push(r_nn);
                        continue;
                    }
                    L0Rule::Assume(k) => {
                        let Some(&(orig_i, _)) = other_assump_map.get(k - 1) else {
                            sub_ok = false;
                            break;
                        };
                        L0Rule::Assume(orig_i)
                    }
                    L0Rule::ConstPos(r) => L0Rule::ConstPos(r.clone()),
                    L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
                    L0Rule::AddNonNeg(x, y) => L0Rule::AddNonNeg(step_map[*x], step_map[*y]),
                    L0Rule::MulNonNeg(x, y) => L0Rule::MulNonNeg(step_map[*x], step_map[*y]),
                    L0Rule::MulPos(x, y) => L0Rule::MulPos(step_map[*x], step_map[*y]),
                    L0Rule::InvertPos(x) => L0Rule::InvertPos(step_map[*x]),
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => L0Rule::PolyIdentity {
                        target: target.clone(),
                        base: base.map(|i| step_map[i]),
                        ideal_terms: ideal_terms
                            .iter()
                            .map(|(m, i)| (m.clone(), step_map[*i]))
                            .collect(),
                    },
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => L0Rule::DivPosFactor {
                        product_step: step_map[*product_step],
                        pos_factor_step: step_map[*pos_factor_step],
                        quotient: quotient.clone(),
                    },
                    _ => {
                        sub_ok = false;
                        break;
                    }
                };
                let idx = b.push_step(mapped);
                step_map.push(idx);
            }
            if !sub_ok {
                continue;
            }
            let child_concl = step_map[cc.conclusion];
            let ideal = if q_ideal.is_zero() {
                vec![]
            } else {
                vec![(q_ideal.to_expr(), eq_step)]
            };
            let concl = b.push_step(L0Rule::PolyIdentity {
                target: goal_num.to_expr(),
                base: Some(child_concl),
                ideal_terms: ideal,
            });
            let cert = b.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}

/// Pure-L0 Cauchy-Schwarz prover for 3-var equations linear in two parameters `(a, b)`:
/// Given `eq: a*P(x) + b*Q(x) + R(x) = 0` and goal `a^2 + b^2 >= C` (or `>`):
/// `(P^2 + Q^2)*(a^2 + b^2 - C) = (a*Q - b*P)^2 + (R^2 - C*(P^2 + Q^2)) + (a*P + b*Q - R)*eq`.
/// Proves univariate `R^2 - C*(P^2 + Q^2) >= 0` via SOS and `P^2 + Q^2 > 0` (including
/// `x^2 > 0` from `x*S + c_0 = 0` via `DivPosFactor(c_0^2 + x^2 > 0, S^2 + 1 > 0)`).
pub fn prove_via_linear_param_cauchy_l0(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || problem.variables.len() != 3
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let g_raw = Poly::from_expr(&problem.goal.lhs, limits)
        .ok()?
        .sub(&Poly::from_expr(&problem.goal.rhs, limits).ok()?, limits)
        .ok()?;
    let goal_num = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => g_raw,
        RelOp::Le | RelOp::Lt => g_raw.neg(),
        _ => return None,
    };
    if goal_num.degree() != 2 {
        return None;
    }
    // Check `goal_num = c_q * (va^2 + vb^2) - c_0` for two distinct vars `va, vb` with `c_q, c_0 > 0`.
    let mut sq_vars: Vec<(String, BigRational)> = Vec::new();
    let mut const_term = BigRational::zero();
    for (m, c) in goal_num.terms() {
        if m.degree() == 0 {
            const_term += c;
        } else if m.degree() == 2 && m.powers().len() == 1 {
            let (v, &e) = m.powers().iter().next()?;
            if e != 2 {
                return None;
            }
            sq_vars.push((v.clone(), c.clone()));
        } else {
            return None;
        }
    }
    if sq_vars.len() != 2 || sq_vars[0].1 != sq_vars[1].1 || !sq_vars[0].1.is_positive() {
        return None;
    }
    let c_q = sq_vars[0].1.clone();
    let c_0 = -const_term;
    if !c_0.is_positive() {
        return None;
    }
    let cap_c = &c_0 / &c_q;
    let va = sq_vars[0].0.clone();
    let vb = sq_vars[1].0.clone();
    let vx = problem
        .variables
        .iter()
        .find(|v| *v != &va && *v != &vb)?
        .clone();

    for (eq_idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        let Ok(eq_p) = Poly::from_expr(&a.lhs, limits)
            .and_then(|l| Poly::from_expr(&a.rhs, limits).and_then(|r| l.sub(&r, limits)))
        else {
            continue;
        };
        if eq_p.is_zero() || eq_p.degree() > 8 {
            continue;
        }
        // Decompose `eq_p = va * P(vx) + vb * Q(vx) + R(vx)`.
        let mut p_x = Poly::zero();
        let mut q_x = Poly::zero();
        let mut r_x = Poly::zero();
        let mut lin_ok = true;
        for (m, c) in eq_p.terms() {
            let ea = m.powers().get(&va).copied().unwrap_or(0);
            let eb = m.powers().get(&vb).copied().unwrap_or(0);
            if ea + eb > 1 {
                lin_ok = false;
                break;
            }
            let mut x_pows = m.powers().clone();
            x_pows.remove(&va);
            x_pows.remove(&vb);
            let term = Poly::from_terms(BTreeMap::from([(
                expr::Monomial::from_powers(x_pows),
                c.clone(),
            )]));
            if ea == 1 {
                p_x = p_x.add(&term, limits).ok()?;
            } else if eb == 1 {
                q_x = q_x.add(&term, limits).ok()?;
            } else {
                r_x = r_x.add(&term, limits).ok()?;
            }
        }
        if !lin_ok || (p_x.is_zero() && q_x.is_zero()) {
            continue;
        }
        let p2 = p_x.pow(2, limits).ok()?;
        let q2 = q_x.pow(2, limits).ok()?;
        let m_poly = p2.add(&q2, limits).ok()?;
        let r2 = r_x.pow(2, limits).ok()?;
        let u_poly = r2.sub(&m_poly.scale(&cap_c), limits).ok()?;
        if u_poly.degree() > 12 {
            continue;
        }
        let u_prob = Problem {
            variables: vec![vx.clone()],
            assumptions: vec![],
            goal: Relation {
                lhs: u_poly.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::int(0),
            },
        };
        let Some(u_cert) = crate::sos::prove_inequality_sos_no_homog(&u_prob, 2, 12, 2, limits)
        else {
            continue;
        };
        if u_cert.homogenization.is_some()
            || u_cert.case_split.is_some()
            || !u_cert.radical_lifts.is_empty()
        {
            continue;
        }

        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(problem);
        let eq_step = b.push_step(L0Rule::Assume(eq_idx));

        // Prove `m_poly = P(x)^2 + Q(x)^2 > 0`:
        let m_prob = Problem {
            variables: vec![vx.clone()],
            assumptions: vec![],
            goal: Relation {
                lhs: m_poly.to_expr(),
                op: RelOp::Gt,
                rhs: Expr::int(0),
            },
        };
        let m_pos_step = if let Some(mc) =
            crate::sos::prove_inequality_sos_no_homog(&m_prob, 2, 10, 2, limits)
            && mc.homogenization.is_none()
            && mc.case_split.is_none()
            && mc.radical_lifts.is_empty()
        {
            let off = b.steps.len();
            for r in &mc.steps {
                b.push_step(shift_rule(r, off));
            }
            mc.conclusion + off
        } else {
            // Factor common `x^k` out of `P(x), Q(x)` and prove `x^2 > 0` from `eq = x*S + c_eq0 = 0`.
            let min_ex = p_x
                .terms()
                .keys()
                .chain(q_x.terms().keys())
                .map(|m| m.powers().get(&vx).copied().unwrap_or(0))
                .min()
                .unwrap_or(0);
            if min_ex == 0 {
                continue;
            }
            let xk = Poly::var(&vx).pow(min_ex, limits).ok()?;
            let Some(p1) = exact_poly_div(&p_x, &xk, limits) else {
                continue;
            };
            let Some(q1) = exact_poly_div(&q_x, &xk, limits) else {
                continue;
            };
            let m1 = p1
                .pow(2, limits)
                .ok()?
                .add(&q1.pow(2, limits).ok()?, limits)
                .ok()?;
            let m1_prob = Problem {
                variables: vec![vx.clone()],
                assumptions: vec![],
                goal: Relation {
                    lhs: m1.to_expr(),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            };
            let Some(m1c) = crate::sos::prove_inequality_sos_no_homog(&m1_prob, 2, 10, 2, limits)
            else {
                continue;
            };
            if m1c.homogenization.is_some()
                || m1c.case_split.is_some()
                || !m1c.radical_lifts.is_empty()
            {
                continue;
            }
            let Some(c_eq0) = eq_p.terms().get(&expr::Monomial::one()).cloned() else {
                continue;
            };
            if c_eq0.is_zero() {
                continue;
            }
            let eq_no_c0 = eq_p.sub(&Poly::constant(c_eq0.clone()), limits).ok()?;
            let Some(s_poly) = exact_poly_div(&eq_no_c0, &Poly::var(&vx), limits) else {
                continue;
            };
            // Prove `x^2 > 0` via `x^2*(S^2+1) = c_eq0^2 + x^2 + (x*S - c_eq0)*eq > 0` and `S^2 + 1 > 0`.
            let s2_nn = b.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
            let one_p = b.push_step(L0Rule::ConstPos(BigRational::one()));
            let s2_p1_sum = b.push_step(L0Rule::AddNonNeg(s2_nn, one_p));
            let s2_p1_poly = s_poly.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
            let s2_p1_pos = b.push_step(L0Rule::PolyIdentity {
                target: s2_p1_poly.to_expr(),
                base: Some(s2_p1_sum),
                ideal_terms: vec![],
            });
            let c02_pos = b.push_step(L0Rule::ConstPos(&c_eq0 * &c_eq0));
            let x2_nn = b.push_step(L0Rule::SquareNonNeg(Expr::Var(vx.clone())));
            let c02_px2 = b.push_step(L0Rule::AddNonNeg(c02_pos, x2_nn));
            let xs_minus_c0 = Poly::var(&vx)
                .mul(&s_poly, limits)
                .ok()?
                .sub(&Poly::constant(c_eq0), limits)
                .ok()?;
            let x2_poly = Poly::var(&vx).pow(2, limits).ok()?;
            let x2_s2p1_poly = x2_poly.mul(&s2_p1_poly, limits).ok()?;
            let x2_s2p1_pos = b.push_step(L0Rule::PolyIdentity {
                target: x2_s2p1_poly.to_expr(),
                base: Some(c02_px2),
                ideal_terms: vec![(xs_minus_c0.to_expr(), eq_step)],
            });
            let x2_pos = b.push_step(L0Rule::DivPosFactor {
                product_step: x2_s2p1_pos,
                pos_factor_step: s2_p1_pos,
                quotient: x2_poly.to_expr(),
            });
            let mut x2k_pos = x2_pos;
            for _ in 1..min_ex {
                x2k_pos = b.push_step(L0Rule::MulPos(x2k_pos, x2_pos));
            }
            let off1 = b.steps.len();
            for r in &m1c.steps {
                b.push_step(shift_rule(r, off1));
            }
            let m1_pos = m1c.conclusion + off1;
            let prod_pos = b.push_step(L0Rule::MulPos(x2k_pos, m1_pos));
            b.push_step(L0Rule::PolyIdentity {
                target: m_poly.to_expr(),
                base: Some(prod_pos),
                ideal_terms: vec![],
            })
        };

        let off_u = b.steps.len();
        for r in &u_cert.steps {
            b.push_step(shift_rule(r, off_u));
        }
        let u_s = u_cert.conclusion + off_u;
        let aq_minus_bp = Poly::var(&va)
            .mul(&q_x, limits)
            .ok()?
            .sub(&Poly::var(&vb).mul(&p_x, limits).ok()?, limits)
            .ok()?;
        let cs_sq = b.push_step(L0Rule::SquareNonNeg(aq_minus_bp.to_expr()));
        let base_s = b.push_step(L0Rule::AddNonNeg(cs_sq, u_s));
        let cq_pos = b.push_step(L0Rule::ConstPos(c_q.clone()));
        let scaled_base = if is_strict {
            b.push_step(L0Rule::MulPos(cq_pos, base_s))
        } else {
            b.push_step(L0Rule::MulNonNeg(cq_pos, base_s))
        };
        let ideal_mult = Poly::var(&va)
            .mul(&p_x, limits)
            .ok()?
            .add(&Poly::var(&vb).mul(&q_x, limits).ok()?, limits)
            .ok()?
            .sub(&r_x, limits)
            .ok()?
            .scale(&c_q);
        let prod_target = m_poly.mul(&goal_num, limits).ok()?;
        let prod_step = b.push_step(L0Rule::PolyIdentity {
            target: prod_target.to_expr(),
            base: Some(scaled_base),
            ideal_terms: vec![(ideal_mult.to_expr(), eq_step)],
        });
        let concl = b.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: m_pos_step,
            quotient: goal_num.to_expr(),
        });
        let cert = b.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
