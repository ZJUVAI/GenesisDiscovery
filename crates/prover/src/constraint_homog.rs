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
        if is_simple_var_sign(a, &problem.variables) {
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
        Expr::Div(a, b) => Some(Expr::mk_div(
            homogenize_expr_with_pair(a, p_high, p_low, delta, vars, false, limits)?,
            homogenize_expr_with_pair(b, p_high, p_low, delta, vars, true, limits)?,
        )),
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
        if is_simple_var_sign(a, &problem.variables) {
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

        let Some(homog_cert) = solve_homog_no_unit(&homog_prob, strategy, config, limits) else {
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
    let (nb, db) = Poly::rational_from_expr(lifted_big, limits).ok()?;
    let (ns, ds) = Poly::rational_from_expr(lifted_small, limits).ok()?;
    if db.is_zero() || ds.is_zero() {
        return None;
    }
    let big_prod = nb.mul(&ds, limits).ok()?;
    let small_prod = ns.mul(&db, limits).ok()?;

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
    if max_deg == 0 || max_deg > 10 {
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
        if is_simple_var_sign(a, &problem.variables) {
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
    // Determine whether `small_prod >= 0` is directly provable or needs a `CaseSplit` on `small_prod`.
    let big_nn_ok = lift_b.prove_nonneg(&big_prod.to_expr()).is_some();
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
