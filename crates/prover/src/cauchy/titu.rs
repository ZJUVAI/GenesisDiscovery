use super::*;

/// Attempt to prove a rational sum inequality `sum_i (N_i / D_i) >= R` (or `>`, `<=`, `<`) via
/// pure-L0 Titu / Cauchy-Schwarz Engel reduction.
pub fn prove_via_titu_cauchy(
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
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    // Identify the sum side (`sum_side >= other_side` or `sum_side > other_side`).
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };
    if sum_side.has_radicals() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    // Parse each additive term as a fraction `N_i / D_i` (require at least 2 genuine denominators).
    let mut fracs: Vec<(Poly, Poly)> = Vec::with_capacity(k);
    let mut non_unit_dens = 0usize;
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if n_p.is_zero() {
            return None;
        }
        if d_p != Poly::one() {
            non_unit_dens += 1;
        }
        fracs.push((n_p, d_p));
    }
    if non_unit_dens < 2 {
        return None;
    }

    // Build up to 2 clean, non-explosive Titu representations `(P_i, Q_i, extra_factor_i)`
    // where `N_i / D_i == P_i^2 / Q_i` and `Q_i == extra_factor_i * D_i` (`extra_factor_i > 0`):
    // 1. Direct square-numerator (if every `N_i = A_i^2`, e.g., `1`, `a^2`, `(a+b)^2`):
    //    `P_i = A_i`, `Q_i = D_i`, `extra_factor_i = 1`.
    // 2. Standard Engel (`N_i > 0`):
    //    `P_i = N_i`, `Q_i = N_i * D_i`, `extra_factor_i = N_i`.
    type TituCand = Vec<(Poly, Poly, Poly)>; // (P_i, Q_i, extra_i)
    let mut candidates: Vec<TituCand> = Vec::new();

    // Candidate 1: exact polynomial square root of each `N_i` (handles `1`, `c^2`, `x^2`, `c^2*x^2`, etc.).
    let mut sq_cand = Vec::with_capacity(k);
    let mut all_sq = true;
    for (n_p, d_p) in &fracs {
        if let Some(root_p) = exact_poly_sqrt(n_p, limits) {
            sq_cand.push((root_p, d_p.clone(), Poly::one()));
        } else {
            all_sq = false;
            break;
        }
    }
    if all_sq {
        candidates.push(sq_cand);
    }

    // Candidate 1b: Minimal-Square Engel for monomial numerators with odd exponents >= 3
    // (e.g., `a^3 / b = (a^2)^2 / (a * b)`, cutting degree by -2 to -4 vs standard Engel!).
    if !all_sq {
        let mut min_sq_cand = Vec::with_capacity(k);
        let mut ok = true;
        let mut strictly_smaller = false;
        for (n_p, d_p) in &fracs {
            if let Some((p_i, extra_i)) = minimal_monomial_square_factor(n_p, limits)
                && let Ok(q_i) = extra_i.mul(d_p, limits)
            {
                if extra_i.degree() < n_p.degree() {
                    strictly_smaller = true;
                }
                min_sq_cand.push((p_i, q_i, extra_i));
            } else {
                ok = false;
                break;
            }
        }
        if ok && strictly_smaller {
            candidates.push(min_sq_cand);
        }
    }

    // Candidate 2: Standard Engel `P_i = N_i, Q_i = N_i * D_i` (skip if all `N_i == 1`, already in Cand 1).
    if !fracs.iter().all(|(n_p, _)| *n_p == Poly::one()) {
        let mut engel_cand = Vec::with_capacity(k);
        let mut ok = true;
        for (n_p, d_p) in &fracs {
            if let Ok(q_p) = n_p.mul(d_p, limits) {
                engel_cand.push((n_p.clone(), q_p, n_p.clone()));
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            candidates.push(engel_cand);
        }
    }

    // Candidate 3: Variable-weighted Titu (`W_i = v_i`) when `k == problem.variables.len()` and `all_sq`.
    // E.g., `1/(a*(a+b)) = a^2 / (a^3*(a+b))` or `1/D_i = v_i^2 / (v_i^2 * D_i)`.
    if all_sq && k == problem.variables.len() && k <= 4 {
        let mut w_cand = Vec::with_capacity(k);
        let mut ok = true;
        for (i, (n_p, d_p)) in fracs.iter().enumerate() {
            if let Some(root_p) = exact_poly_sqrt(n_p, limits)
                && let Ok(w_p) = Poly::var(&problem.variables[i]).mul(&root_p, limits)
                && let Ok(w_sq) = Poly::var(&problem.variables[i]).pow(2, limits)
                && let Ok(q_p) = d_p.mul(&w_sq, limits)
            {
                w_cand.push((w_p, q_p, w_sq));
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            candidates.push(w_cand);
        }
    }

    for cand in candidates {
        if let Some(cert) = try_titu_candidate(
            problem,
            &fracs,
            &cand,
            other_side,
            sum_on_lhs,
            is_strict,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        ) {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Complement Titu for UPPER-BOUND rational sums:
/// Rewrites `sum_{i=1}^k (N_i / D_i) <= R` (or `< R`, or `R >= sum ...`) into the
/// algebraically identical lower-bound problem `sum_{i=1}^k ((D_i - N_i) / D_i) >= k - R`
/// whenever every `D_i - N_i` is non-zero, solves via `prove_via_titu_cauchy`, and verifies
/// the resulting certificate directly on `problem` (same cleared-denominator polynomial!).
pub fn prove_via_complement_titu(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if sum_side.has_radicals() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut comp_terms: Vec<Expr> = Vec::with_capacity(k);
    let mut non_unit_dens = 0usize;
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if d_p != Poly::one() {
            non_unit_dens += 1;
        }
        let comp_p = d_p.sub(&n_p, limits).ok()?;
        if comp_p.is_zero() {
            return None;
        }
        // Fast filter: skip if `D_i - N_i` has all negative coefficients.
        if !comp_p.terms().values().any(Signed::is_positive) {
            return None;
        }
        comp_terms.push(Expr::mk_div(comp_p.to_expr(), d_p.to_expr()));
    }
    if non_unit_dens < 2 {
        return None;
    }

    let comp_lhs = comp_terms.into_iter().reduce(Expr::mk_add)?;
    let comp_rhs = Expr::mk_sub(Expr::int(k as i64), other_side.clone());
    let comp_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: comp_lhs,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: comp_rhs,
        },
    };

    let cert = prove_via_titu_cauchy(&comp_prob, max_mult_deg, max_sos_deg, max_sos_vars, limits)?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_titu_candidate(
    problem: &Problem,
    fracs: &[(Poly, Poly)],
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut sum_p = Poly::zero();
    let mut sum_q = Poly::zero();
    for (p_i, q_i, _) in cand {
        sum_p = sum_p.add(p_i, limits).ok()?;
        sum_q = sum_q.add(q_i, limits).ok()?;
    }
    if sum_p.is_zero() || sum_q.is_zero() {
        return None;
    }

    // Build reduced single-denominator problem: `(sum P_i)^2 / (sum Q_i) >= other_side` (or `>`).
    let sum_p_sq_expr = Expr::mk_pow(sum_p.to_expr(), Expr::int(2));
    let reduced_lhs = Expr::mk_div(sum_p_sq_expr, sum_q.to_expr());
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: reduced_lhs,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: reduced_lhs,
        }
    };
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: reduced_goal,
    };

    // Quick numerical check: if the reduced inequality is FALSE at a random positive point, skip SOS immediately!
    if !quick_numeric_check(&reduced_prob) {
        return None;
    }

    let reduced_cert = prove_inequality_sos(
        &reduced_prob,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
    )
    .or_else(|| {
        prove_via_prod_one_param(
            &reduced_prob,
            max_mult_deg,
            max_sos_deg,
            max_sos_vars,
            limits,
        )
    })?;

    lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_titu_leaf(
            leaf_prob, fracs, cand, other_side, sum_on_lhs, is_strict, leaf_cert, limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn assemble_titu_leaf(
    problem: &Problem,
    fracs: &[(Poly, Poly)],
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = cand.len();
    let mut sum_q = Poly::zero();
    for (_, q_i, _) in cand {
        sum_q = sum_q.add(q_i, limits).ok()?;
    }
    // Build the combined 100% pure-L0 DAG certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Guard denominators on `sum_side` (and `other_side` if radical-free; radical denominators are guarded by `reduced_cert`).
    if sum_on_lhs {
        if !builder.guard_all_denominators(&problem.goal.lhs) {
            return None;
        }
    } else if !builder.guard_all_denominators(&problem.goal.rhs) {
        return None;
    }
    if !other_side.has_radicals() && !builder.guard_all_denominators(other_side) {
        return None;
    }

    // Prove every `Q_i > 0` and every `extra_i > 0` (when `extra_i != 1`).
    let mut q_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut extra_pos_steps: Vec<Option<usize>> = Vec::with_capacity(k);
    for (_, q_i, extra_i) in cand {
        let qs = builder.prove_pos(&q_i.to_expr())?;
        q_pos_steps.push(qs);
        if *extra_i == Poly::one() {
            extra_pos_steps.push(None);
        } else {
            extra_pos_steps.push(Some(builder.prove_pos(&extra_i.to_expr())?));
        }
    }

    // Prove `sum_q > 0` and `prod_q > 0`.
    let mut sum_q_pos = q_pos_steps[0];
    let mut prod_q_pos = q_pos_steps[0];
    for &qs in &q_pos_steps[1..] {
        sum_q_pos = builder.push_step(L0Rule::AddNonNeg(sum_q_pos, qs));
        prod_q_pos = builder.push_step(L0Rule::MulPos(prod_q_pos, qs));
    }
    let sum_q_pos = builder.push_step(L0Rule::PolyIdentity {
        target: sum_q.to_expr(),
        base: Some(sum_q_pos),
        ideal_terms: vec![],
    });

    // Apply any radical lifts from `reduced_cert` to `other_side` so we can get `d_other` cleanly.
    let mut lifted_other = other_side.clone();
    for lift in &reduced_cert.radical_lifts {
        lifted_other = lifted_other.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (_, d_other) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let d_other_pos = if d_other == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_other.to_expr())?)
    };

    // Inline-expand Lagrange / Titu identity:
    // `sum_{i<j} (P_i * Q_j - P_j * Q_i)^2 * prod_{m!=i,j} Q_m >= 0`.
    let mut titu_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let diff_ij = cand[i]
                .0
                .mul(&cand[j].1, limits)
                .ok()?
                .sub(&cand[j].0.mul(&cand[i].1, limits).ok()?, limits)
                .ok()?;
            let mut term_step = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            for (m, &qm_pos) in q_pos_steps.iter().enumerate() {
                if m != i && m != j {
                    term_step = builder.push_step(L0Rule::MulNonNeg(term_step, qm_pos));
                }
            }
            titu_sum = Some(match titu_sum {
                None => term_step,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_step)),
            });
        }
    }
    let mut titu_total = titu_sum?;
    if let Some(dp) = d_other_pos {
        titu_total = builder.push_step(L0Rule::MulNonNeg(titu_total, dp));
    }

    // Splice `reduced_cert.steps`, `radical_lifts`, `denom_guards`, and `homogenization` into `builder`.
    let offset = builder.steps.len();
    for lift in &reduced_cert.radical_lifts {
        builder.radical_lifts.push(RadicalLift {
            var: lift.var.clone(),
            radicand: lift.radicand.clone(),
            nonneg_step: lift.nonneg_step + offset,
            degree: lift.degree,
        });
    }
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;
    let scaled_reduced = if is_strict {
        builder.push_step(L0Rule::MulPos(prod_q_pos, reduced_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(prod_q_pos, reduced_concl))
    };

    // Combine: `titu_total + scaled_reduced >= 0` (or `> 0`) equals `(sum Q_i) * (prod extra_i) * target_poly`!
    let combined = builder.push_step(L0Rule::AddNonNeg(titu_total, scaled_reduced));

    // Build exact divisor `div_poly = sum_q * prod(extra_i)` and its strict positivity proof `div_pos`!
    let mut div_poly = sum_q.clone();
    let mut div_pos = sum_q_pos;
    for (i, (_, _, extra_i)) in cand.iter().enumerate() {
        if let Some(ep) = extra_pos_steps[i] {
            div_poly = div_poly.mul(extra_i, limits).ok()?;
            div_pos = builder.push_step(L0Rule::MulPos(div_pos, ep));
        }
    }

    // Compute exact `target_poly` of `problem.goal` (after applying any `reduced_cert.radical_lifts`).
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (nl, dl) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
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

    // Check if `dl` (from `sum_side`) collapsed any duplicate denominators compared to `prod_i D_i`:
    let mut prod_d = Poly::one();
    for (_, d_i) in fracs {
        prod_d = prod_d.mul(d_i, limits).ok()?;
    }
    let sum_den = if sum_on_lhs { &dl } else { &dr };
    if *sum_den != prod_d {
        return None;
    }

    let expected_prod = div_poly.mul(&target_poly, limits).ok()?;
    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: expected_prod.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: div_pos,
        quotient: target_poly.to_expr(),
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ---------------------------------------------------------------------------
// StepEnv Composable Subgoal & Pure-L0 Replay Exports
// ---------------------------------------------------------------------------

type TituStepPlan = (
    Problem,
    Problem,
    Vec<(Poly, Poly)>,
    Vec<(Poly, Poly, Poly)>,
    Expr,
    bool,
    bool,
);

pub(crate) fn step_build_titu(
    problem: &Problem,
    weights: Option<&[String]>,
    complement: bool,
    limits: PolyLimits,
) -> Option<TituStepPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let work_prob = if complement {
        let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
        let (sum_side, other_side) = match problem.goal.op {
            RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
            RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
            _ => return None,
        };
        if sum_side.has_radicals() {
            return None;
        }
        let mut raw_terms = Vec::new();
        flatten_add(sum_side, &mut raw_terms);
        let k = raw_terms.len();
        if !(2..=6).contains(&k) {
            return None;
        }
        let mut comp_terms: Vec<Expr> = Vec::with_capacity(k);
        let mut non_unit_dens = 0usize;
        for t in &raw_terms {
            let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
            if d_p != Poly::one() {
                non_unit_dens += 1;
            }
            let comp_p = d_p.sub(&n_p, limits).ok()?;
            if comp_p.is_zero() {
                return None;
            }
            comp_terms.push(Expr::mk_div(comp_p.to_expr(), d_p.to_expr()));
        }
        if non_unit_dens < 2 {
            return None;
        }
        let comp_lhs = comp_terms.into_iter().reduce(Expr::mk_add)?;
        let comp_rhs = Expr::mk_sub(Expr::int(k as i64), other_side.clone());
        Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: comp_lhs,
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: comp_rhs,
            },
        }
    } else {
        problem.clone()
    };

    let is_strict = matches!(work_prob.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side, sum_on_lhs) = match work_prob.goal.op {
        RelOp::Ge | RelOp::Gt => (&work_prob.goal.lhs, &work_prob.goal.rhs, true),
        RelOp::Le | RelOp::Lt => (&work_prob.goal.rhs, &work_prob.goal.lhs, false),
        _ => return None,
    };
    if sum_side.has_radicals() {
        return None;
    }

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut fracs: Vec<(Poly, Poly)> = Vec::with_capacity(k);
    let mut non_unit_dens = 0usize;
    for t in &raw_terms {
        let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
        if n_p.is_zero() {
            return None;
        }
        if d_p != Poly::one() {
            non_unit_dens += 1;
        }
        fracs.push((n_p, d_p));
    }
    if non_unit_dens < 2 {
        return None;
    }

    // Check denominator distinctness requirement (`sum_den == prod_d`) upfront so `compose` never fails on duplicate denoms.
    let (_, dl) = Poly::rational_from_expr(&work_prob.goal.lhs, limits).ok()?;
    let (_, dr) = Poly::rational_from_expr(&work_prob.goal.rhs, limits).ok()?;
    let mut prod_d = Poly::one();
    for (_, d_i) in &fracs {
        prod_d = prod_d.mul(d_i, limits).ok()?;
    }
    let sum_den = if sum_on_lhs { &dl } else { &dr };
    if *sum_den != prod_d {
        return None;
    }

    let cand: Vec<(Poly, Poly, Poly)> = if let Some(ws) = weights {
        if ws.len() != k {
            return None;
        }
        let mut custom = Vec::with_capacity(k);
        for (i, (n_p, d_p)) in fracs.iter().enumerate() {
            let w_expr = expr::parse(&ws[i]).ok()?;
            let w_p = Poly::from_expr(&w_expr, limits).ok()?;
            if w_p.is_zero() {
                return None;
            }
            if let Ok(nw) = n_p.mul(&w_p, limits)
                && let Some(root_nw) = exact_poly_sqrt(&nw, limits)
            {
                let q_p = w_p.mul(d_p, limits).ok()?;
                custom.push((root_nw, q_p, w_p));
            } else if let Some(root_n) = exact_poly_sqrt(n_p, limits) {
                let p_i = root_n.mul(&w_p, limits).ok()?;
                let w2 = w_p.pow(2, limits).ok()?;
                let q_p = w2.mul(d_p, limits).ok()?;
                custom.push((p_i, q_p, w2));
            } else {
                let p_i = n_p.mul(&w_p, limits).ok()?;
                let w2 = w_p.pow(2, limits).ok()?;
                let extra = n_p.mul(&w2, limits).ok()?;
                let q_p = extra.mul(d_p, limits).ok()?;
                custom.push((p_i, q_p, extra));
            }
        }
        custom
    } else {
        // Build ordered default Titu candidates and pick the first passing `quick_numeric_check` (or first valid).
        let mut cands: Vec<Vec<(Poly, Poly, Poly)>> = Vec::new();
        let mut sq_cand = Vec::with_capacity(k);
        let mut all_sq = true;
        for (n_p, d_p) in &fracs {
            if let Some(root_p) = exact_poly_sqrt(n_p, limits) {
                sq_cand.push((root_p, d_p.clone(), Poly::one()));
            } else {
                all_sq = false;
                break;
            }
        }
        if all_sq {
            cands.push(sq_cand);
        } else {
            let mut min_sq_cand = Vec::with_capacity(k);
            let mut ok = true;
            let mut strictly_smaller = false;
            for (n_p, d_p) in &fracs {
                if let Some((p_i, extra_i)) = minimal_monomial_square_factor(n_p, limits)
                    && let Ok(q_i) = extra_i.mul(d_p, limits)
                {
                    if extra_i.degree() < n_p.degree() {
                        strictly_smaller = true;
                    }
                    min_sq_cand.push((p_i, q_i, extra_i));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && strictly_smaller {
                cands.push(min_sq_cand);
            }
        }
        if !fracs.iter().all(|(n_p, _)| *n_p == Poly::one()) {
            let mut engel_cand = Vec::with_capacity(k);
            let mut ok = true;
            for (n_p, d_p) in &fracs {
                if let Ok(q_p) = n_p.mul(d_p, limits) {
                    engel_cand.push((n_p.clone(), q_p, n_p.clone()));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                cands.push(engel_cand);
            }
        }
        if all_sq && k == work_prob.variables.len() && k <= 4 {
            let mut w_cand = Vec::with_capacity(k);
            let mut ok = true;
            for (i, (n_p, d_p)) in fracs.iter().enumerate() {
                if let Some(root_p) = exact_poly_sqrt(n_p, limits)
                    && let Ok(w_p) = Poly::var(&work_prob.variables[i]).mul(&root_p, limits)
                    && let Ok(w_sq) = Poly::var(&work_prob.variables[i]).pow(2, limits)
                    && let Ok(q_p) = d_p.mul(&w_sq, limits)
                {
                    w_cand.push((w_p, q_p, w_sq));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                cands.push(w_cand);
            }
        }
        if cands.is_empty() {
            return None;
        }
        let mut selected = None;
        for c in &cands {
            if let Some(rp) =
                build_titu_reduced_prob(&work_prob, c, other_side, sum_on_lhs, is_strict, limits)
                && quick_numeric_check(&rp)
            {
                selected = Some(c.clone());
                break;
            }
        }
        match selected {
            Some(c) => c,
            None => cands.into_iter().next()?,
        }
    };

    let reduced_prob =
        build_titu_reduced_prob(&work_prob, &cand, other_side, sum_on_lhs, is_strict, limits)?;
    Some((
        reduced_prob,
        work_prob.clone(),
        fracs,
        cand,
        other_side.clone(),
        sum_on_lhs,
        is_strict,
    ))
}

fn build_titu_reduced_prob(
    work_prob: &Problem,
    cand: &[(Poly, Poly, Poly)],
    other_side: &Expr,
    sum_on_lhs: bool,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<Problem> {
    let mut sum_p = Poly::zero();
    let mut sum_q = Poly::zero();
    for (p_i, q_i, _) in cand {
        sum_p = sum_p.add(p_i, limits).ok()?;
        sum_q = sum_q.add(q_i, limits).ok()?;
    }
    if sum_p.is_zero() || sum_q.is_zero() {
        return None;
    }
    let sum_p_sq_expr = Expr::mk_pow(sum_p.to_expr(), Expr::int(2));
    let reduced_lhs = Expr::mk_div(sum_p_sq_expr, sum_q.to_expr());
    let reduced_goal = if sum_on_lhs {
        Relation {
            lhs: reduced_lhs,
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: reduced_lhs,
        }
    };
    Some(Problem {
        variables: work_prob.variables.clone(),
        assumptions: work_prob.assumptions.clone(),
        goal: reduced_goal,
    })
}

pub(crate) fn step_compose_titu(
    problem: &Problem,
    weights: Option<&[String]>,
    complement: bool,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (_, work_prob, fracs, cand, other_side, sum_on_lhs, is_strict) =
        step_build_titu(problem, weights, complement, limits)?;
    let cert = lift_case_split_cert(&work_prob, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_titu_leaf(
            leaf_prob,
            &fracs,
            &cand,
            &other_side,
            sum_on_lhs,
            is_strict,
            leaf_cert,
            limits,
        )
    })?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
