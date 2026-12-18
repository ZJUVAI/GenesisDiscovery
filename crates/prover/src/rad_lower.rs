//! Pure-L0 Radical Linear Lower-Bound (Minkowski / Completing-the-Square) &
//! Assumption AM-GM Relaxation Engine.
//!
//! 1. **`prove_sqrt_sum_via_linear_lower`**:
//!    For `sum_{i=1}^k sqrt(Q_i) >= R` (or `>`, or `R <= sum sqrt(Q_i)`), finds a common
//!    rational `c > 0` and linear forms `L_i` such that `Q_i - c * L_i^2 = d_i * S_i^2 >= 0`
//!    (`d_i >= 0`), e.g.:
//!    - `u^2 + v^2 >= (1/2) * (u + v)^2` (`sqrt(a^2 + (1-b)^2) >= (a + 1 - b) / sqrt(2)`,
//!      `sqrt(x^2 + 1) >= (x + 1) / sqrt(2)`),
//!    - `x^2 + k*x*y + y^2 >= ((2+k)/4) * (x + y)^2` (`sqrt(x^2 + x*y + y^2) >= (sqrt(3)/2)*(x+y)`).
//!
//!    Handles both nonnegative `L_i >= 0` (direct `NonNegSquareDiff`) and arbitrary-sign `L_i`
//!    (via a depth-`k` `CaseSplitCert` on `L_i`, where `-L_i >= 0` gives `r_i - r_c*L_i >= 0` directly!).
//!
//! 2. **`prove_via_assump_sqrt_amgm`**:
//!    Relaxes `>=` assumptions containing `sqrt(x * y)` via `sqrt(x*y) <= (x + y)/2` in pure L0,
//!    reducing radical-constrained problems (e.g. `a*sqrt(bc) + b*sqrt(ca) + c*sqrt(ab) >= 1`)
//!    to radical-free polynomial constraints (`ab + bc + ca >= 1`).

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use egraph::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        other => out.push(other),
    }
}

/// Try decomposing a polynomial `q` as `c * L^2 + d * S^2` (`c > 0, d >= 0`) with linear `L, S`.
fn find_linear_lower_bound(
    q_expr: &Expr,
    limits: PolyLimits,
) -> Option<(BigRational, Poly, BigRational, Poly)> {
    // Pattern A: syntactic sum of two squares `A^2 + B^2` (e.g. `a^2 + (1-b)^2` or `x^2 + 1`).
    if let Expr::Add(left, right) = q_expr {
        let extract_sq_base = |e: &Expr| -> Option<Poly> {
            match e {
                Expr::Pow(base, exp) => {
                    if let Expr::Num(r) = exp.as_ref()
                        && *r == BigRational::from_integer(BigInt::from(2))
                    {
                        return Poly::from_expr(base, limits).ok();
                    }
                    None
                }
                Expr::Num(r) if r.is_positive() => {
                    let ns = r.numer().sqrt();
                    let ds = r.denom().sqrt();
                    if &ns * &ns == *r.numer() && &ds * &ds == *r.denom() {
                        Some(Poly::constant(BigRational::new(ns, ds)))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        if let (Some(a), Some(b)) = (extract_sq_base(left), extract_sq_base(right)) {
            let half = BigRational::new(BigInt::from(1), BigInt::from(2));
            let lin = a.add(&b, limits).ok()?;
            let diff = a.sub(&b, limits).ok()?;
            return Some((half.clone(), lin, half, diff));
        }
    }

    // Pattern B: symmetric 2-variable quadratic form `A*x^2 + B*x*y + A*y^2` (`A > 0, -2A < B <= 2A`):
    // `Q = ((2A + B)/4)*(x + y)^2 + ((2A - B)/4)*(x - y)^2`!
    let q = Poly::from_expr(q_expr, limits).ok()?;
    if q.degree() == 2 && q.is_homogeneous() == Some(2) {
        let mut vars = Vec::new();
        for m in q.terms().keys() {
            for v in m.powers().keys() {
                if !vars.contains(v) {
                    vars.push(v.clone());
                }
            }
        }
        if vars.len() == 2 {
            let (vx, vy) = (&vars[0], &vars[1]);
            let m_xx = Poly::var(vx).pow(2, limits).ok()?;
            let m_yy = Poly::var(vy).pow(2, limits).ok()?;
            let m_xy = Poly::var(vx).mul(&Poly::var(vy), limits).ok()?;
            let coeff = |b: &Poly| -> BigRational {
                b.terms()
                    .keys()
                    .next()
                    .and_then(|m| q.terms().get(m).cloned())
                    .unwrap_or_else(BigRational::zero)
            };
            let a = coeff(&m_xx);
            let b = coeff(&m_xy);
            let c = coeff(&m_yy);
            let two = BigRational::from_integer(BigInt::from(2));
            let four = BigRational::from_integer(BigInt::from(4));
            if a.is_positive() && a == c {
                let c_lin = (&two * &a + &b) / &four;
                let d_sq = (&two * &a - &b) / &four;
                if c_lin.is_positive() && !d_sq.is_negative() {
                    let lin = Poly::var(vx).add(&Poly::var(vy), limits).ok()?;
                    let diff = Poly::var(vx).sub(&Poly::var(vy), limits).ok()?;
                    return Some((c_lin, lin, d_sq, diff));
                }
            }
        }
    }
    None
}

/// Pure-L0 Minkowski / completing-the-square lower bound for `sum sqrt(Q_i) >= R`.
pub fn prove_sqrt_sum_via_linear_lower(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() < 2 || raw_terms.len() > 4 {
        return None;
    }

    let mut rad_exprs: Vec<Expr> = Vec::with_capacity(raw_terms.len());
    let mut decomps: Vec<(BigRational, Poly, BigRational, Poly)> =
        Vec::with_capacity(raw_terms.len());
    for t in &raw_terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let decomp = find_linear_lower_bound(&args[0], limits)?;
        rad_exprs.push(args[0].clone());
        decomps.push(decomp);
    }

    // All terms must share the same `c > 0` so `sum sqrt(Q_i) >= sqrt(c) * (sum L_i)`.
    let common_c = decomps[0].0.clone();
    if !decomps.iter().all(|(c, _, _, _)| *c == common_c) {
        return None;
    }

    let mut sum_lin = Poly::zero();
    for (_, l, _, _) in &decomps {
        sum_lin = sum_lin.add(l, limits).ok()?;
    }

    // Reduced inequality: `sqrt(common_c) * sum_lin >= other_side`!
    let sqrt_c_expr = Expr::Call("sqrt".to_string(), vec![Expr::Num(common_c.clone())]);
    let red_lhs = Expr::mk_mul(sqrt_c_expr, sum_lin.to_expr());
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: red_lhs,
            op: RelOp::Ge,
            rhs: other_side.clone(),
        },
    };
    let SolveOutcome::Proved(red_cert) = strategy.solve(&red_prob, config) else {
        return None;
    };
    if red_cert.homogenization.is_some() {
        return None;
    }

    // Check which `L_i` are NOT already provably `>= 0` (we'll case-split on at most 3 of them).
    let mut check_b = CertBuilder::new(limits);
    check_b.seed_assumptions(problem);
    let mut split_indices: Vec<usize> = Vec::new();
    for (i, (_, l, _, _)) in decomps.iter().enumerate() {
        if check_b.prove_nonneg(&l.to_expr()).is_none() {
            split_indices.push(i);
        }
    }
    if split_indices.len() > 3 {
        return None;
    }

    lift_red_cert_splits(problem, &red_cert, limits, &|leaf_prob, leaf_red| {
        build_rad_lower_tree(
            leaf_prob,
            &rad_exprs,
            &decomps,
            &common_c,
            other_side,
            leaf_red,
            &split_indices,
            limits,
        )
    })
}

fn lift_red_cert_splits<F>(
    problem: &Problem,
    red_cert: &ProofCert,
    limits: PolyLimits,
    assemble_leaf: &F,
) -> Option<ProofCert>
where
    F: Fn(&Problem, &ProofCert) -> Option<ProofCert>,
{
    if let Some(cs) = &red_cert.case_split {
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            lift_red_cert_splits(&nn_prob, &cs.nonneg_branch, limits, assemble_leaf)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            lift_red_cert_splits(&np_prob, &cs.nonpos_branch, limits, assemble_leaf)?;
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
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }
    assemble_leaf(problem, red_cert)
}

#[allow(clippy::too_many_arguments)]
fn build_rad_lower_tree(
    problem: &Problem,
    rad_exprs: &[Expr],
    decomps: &[(BigRational, Poly, BigRational, Poly)],
    common_c: &BigRational,
    other_side: &Expr,
    red_cert: &ProofCert,
    remaining_splits: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some((&idx, rest)) = remaining_splits.split_first() {
        let split_expr = decomps[idx].1.to_expr();
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch = build_rad_lower_tree(
            &nn_prob, rad_exprs, decomps, common_c, other_side, red_cert, rest, limits,
        )?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch = build_rad_lower_tree(
            &np_prob, rad_exprs, decomps, common_c, other_side, red_cert, rest, limits,
        )?;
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
            return Some(cert);
        }
        return None;
    }

    // Leaf: every `L_i` is now either provably `>= 0` OR provably `<= 0`!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Lift all radicals from `red_cert` first so we can replay `red_cert` cleanly!
    // Wait: `red_cert` has `red_cert.radical_lifts` (including `sqrt(common_c)` and any `sqrt` in `other_side`).
    let mut rc_var_opt: Option<String> = None;
    let mut rc_nn_step_opt: Option<usize> = None;
    let mut rc_eq_step_opt: Option<usize> = None;
    let mut other_lifted = other_side.clone();

    let mut red_lift_remap: Vec<usize> = Vec::with_capacity(red_cert.radical_lifts.len());
    let mut red_step_remap: Vec<usize> = Vec::with_capacity(red_cert.steps.len());

    // First push any `red_cert.radical_lifts`? Wait: `red_cert.radical_lifts[j].nonneg_step` refers to `red_cert.steps`!
    // Replay `red_cert.steps` and `red_cert.radical_lifts`!
    // Since `red_cert.radical_lifts[j].nonneg_step` is an index in `red_cert.steps` BEFORE `RadicalNonNeg(j)`,
    // we can replay `red_cert.steps` in order and lazily create each lift when its `nonneg_step` is ready!
    // Even simpler: in `verify::checker`, `radical_lifts` are checked AFTER `steps`? No, `nonneg_step` must be `< step_idx`?
    // Actually `verify` checks `radical_lifts` upfront using `steps[lift.nonneg_step]`, wait — let's check:
    // `red_cert.steps` only uses `Assume(0..orig_assump_len)` (unchanged in `problem`!).
    let mut lift_created: Vec<Option<usize>> = vec![None; red_cert.radical_lifts.len()];
    for (li, rl) in red_cert.radical_lifts.iter().enumerate() {
        // Reserve lift index; we'll fill `nonneg_step` after replaying `red_cert.steps`!
        let new_li = builder.radical_lifts.len();
        builder.radical_lifts.push(rl.clone());
        lift_created[li] = Some(new_li);
        red_lift_remap.push(new_li);
        if rl.radicand == Expr::Num(common_c.clone()) && rl.degree == 2 {
            rc_var_opt = Some(rl.var.clone());
        }
        other_lifted = other_lifted.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }

    for rule in &red_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => {
                builder.push_step(L0Rule::AddNonNeg(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::MulNonNeg(a, b) => {
                builder.push_step(L0Rule::MulNonNeg(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::MulPos(a, b) => {
                builder.push_step(L0Rule::MulPos(red_step_remap[*a], red_step_remap[*b]))
            }
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(red_step_remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| red_step_remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), red_step_remap[*id]))
                    .collect(),
            }),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: red_step_remap[*product_step],
                pos_factor_step: red_step_remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: red_step_remap[*lhs_nonneg],
                rhs_nonneg: red_step_remap[*rhs_nonneg],
                sq_diff: red_step_remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(li) => {
                let s = builder.push_step(L0Rule::RadicalNonNeg(red_lift_remap[*li]));
                if Some(&red_cert.radical_lifts[*li].var) == rc_var_opt.as_ref() {
                    rc_nn_step_opt = Some(s);
                }
                s
            }
            L0Rule::RadicalEq(li) => {
                let s = builder.push_step(L0Rule::RadicalEq(red_lift_remap[*li]));
                if Some(&red_cert.radical_lifts[*li].var) == rc_var_opt.as_ref() {
                    rc_eq_step_opt = Some(s);
                }
                s
            }
            _ => return None,
        };
        red_step_remap.push(nid);
    }
    // Remap `nonneg_step` in the copied `red_cert.radical_lifts`!
    for (li, &new_li) in red_lift_remap.iter().enumerate() {
        builder.radical_lifts[new_li].nonneg_step =
            red_step_remap[red_cert.radical_lifts[li].nonneg_step];
    }
    let red_concl = red_step_remap[red_cert.conclusion];

    // Ensure `sqrt(common_c)` is lifted!
    let (rc_var, rc_nn, rc_eq) =
        if let (Some(rv), Some(rnn), Some(req)) = (rc_var_opt, rc_nn_step_opt, rc_eq_step_opt) {
            (rv, rnn, req)
        } else {
            let c_pos = builder.push_step(L0Rule::ConstPos(common_c.clone()));
            let li = builder.radical_lifts.len();
            let rv = "__rlc".to_string();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: Expr::Num(common_c.clone()),
                nonneg_step: c_pos,
                degree: 2,
            });
            let rnn = builder.push_step(L0Rule::RadicalNonNeg(li));
            let req = builder.push_step(L0Rule::RadicalEq(li));
            (rv, rnn, req)
        };

    // Now for each `i`, lift `r_i = sqrt(Q_i)` and prove `r_i - r_c * L_i >= 0`!
    let mut sum_diff_step: Option<usize> = None;
    let mut r_vars: Vec<String> = Vec::with_capacity(rad_exprs.len());
    for (i, (q_expr, (_, l_poly, d_coeff, s_poly))) in
        rad_exprs.iter().zip(decomps.iter()).enumerate()
    {
        // Prove `Q_i >= 0` from `Q_i = c * L_i^2 + d * S_i^2`!
        let c_pos = builder.push_step(L0Rule::ConstPos(common_c.clone()));
        let l_sq = builder.push_step(L0Rule::SquareNonNeg(l_poly.to_expr()));
        let term1 = builder.push_step(L0Rule::MulNonNeg(c_pos, l_sq));
        let q_nn_base = if d_coeff.is_zero() {
            term1
        } else {
            let d_pos = builder.push_step(L0Rule::ConstPos(d_coeff.clone()));
            let s_sq = builder.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
            let term2 = builder.push_step(L0Rule::MulNonNeg(d_pos, s_sq));
            builder.push_step(L0Rule::AddNonNeg(term1, term2))
        };
        let q_nn = builder.push_step(L0Rule::PolyIdentity {
            target: q_expr.clone(),
            base: Some(q_nn_base),
            ideal_terms: vec![],
        });

        let rv = format!("__rlq{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: q_expr.clone(),
            nonneg_step: q_nn,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));
        r_vars.push(rv.clone());

        let diff_i_step = if let Some(l_nn) = builder.prove_nonneg(&l_poly.to_expr()) {
            // `L_i >= 0`: prove `r_i^2 - (r_c * L_i)^2 = d * S_i^2 >= 0` modulo `r_eq, rc_eq`, then `NonNegSquareDiff`!
            let rc_l_nn = builder.push_step(L0Rule::MulNonNeg(rc_nn, l_nn));
            let rhs_sq_base = if d_coeff.is_zero() {
                builder.push_step(L0Rule::ConstZero)
            } else {
                let d_pos = builder.push_step(L0Rule::ConstPos(d_coeff.clone()));
                let s_sq = builder.push_step(L0Rule::SquareNonNeg(s_poly.to_expr()));
                builder.push_step(L0Rule::MulNonNeg(d_pos, s_sq))
            };
            // `r_i^2 - r_c^2 * L_i^2 = d*S_i^2 + (r_i^2 - Q_i) - L_i^2 * (r_c^2 - c)`!
            let sq_diff_target = Poly::var(&rv)
                .pow(2, limits)
                .ok()?
                .sub(
                    &Poly::var(&rc_var)
                        .pow(2, limits)
                        .ok()?
                        .mul(&l_poly.pow(2, limits).ok()?, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let neg_l2 = l_poly.pow(2, limits).ok()?.neg();
            let sq_diff = builder.push_step(L0Rule::PolyIdentity {
                target: sq_diff_target.to_expr(),
                base: Some(rhs_sq_base),
                ideal_terms: vec![(Expr::int(1), r_eq), (neg_l2.to_expr(), rc_eq)],
            });
            builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: r_nn,
                rhs_nonneg: rc_l_nn,
                sq_diff,
            })
        } else {
            // `-L_i >= 0`: `r_i + r_c * (-L_i) >= 0` directly!
            let neg_l_nn = builder.prove_nonneg(&l_poly.neg().to_expr())?;
            let prod = builder.push_step(L0Rule::MulNonNeg(rc_nn, neg_l_nn));
            builder.push_step(L0Rule::AddNonNeg(r_nn, prod))
        };

        sum_diff_step = Some(match sum_diff_step {
            None => diff_i_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, diff_i_step)),
        });
    }

    // Add `sum (r_i - r_c * L_i) >= 0` to `red_concl` (`d_other * (r_c * sum L_i - other) >= 0`)!
    let sum_diff = sum_diff_step?;
    let (on, od) = Poly::rational_from_expr(&other_lifted, limits).ok()?;
    let d_other_pos = builder.prove_pos(&od.to_expr())?;
    let scaled_diff = builder.push_step(L0Rule::MulNonNeg(d_other_pos, sum_diff));
    let total = builder.push_step(L0Rule::AddNonNeg(scaled_diff, red_concl));

    // Target: `od * (sum r_i) - on >= 0`!
    let mut sum_r = Poly::zero();
    for rv in &r_vars {
        sum_r = sum_r.add(&Poly::var(rv), limits).ok()?;
    }
    let target = od.mul(&sum_r, limits).ok()?.sub(&on, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Relax `>=` assumptions containing `sqrt(x * y)` via `sqrt(x*y) <= (x + y)/2` in pure L0!
/// Solves e.g. `a*sqrt(b*c) + b*sqrt(c*a) + c*sqrt(a*b) >= 1 |- a+b+c >= sqrt(3)`.
pub fn prove_via_assump_sqrt_amgm(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    // Find an assumption `lhs >= rhs` (or `<=`) that has `sqrt(u * v)` terms on the larger side.
    let mut target_idx: Option<usize> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op == RelOp::Ge && a.lhs.has_radicals() && !a.rhs.has_radicals() {
            target_idx = Some(idx);
            break;
        }
    }
    let assump_idx = target_idx?;
    let orig_a = &problem.assumptions[assump_idx];

    let mut terms = Vec::new();
    flatten_add(&orig_a.lhs, &mut terms);
    if terms.is_empty() || terms.len() > 6 {
        return None;
    }

    // Parse each term as `P_i * sqrt(X_i * Y_i)` (with `P_i >= 0`, `X_i, Y_i >= 0`).
    let mut parsed: Vec<(Poly, Expr, Poly, Poly)> = Vec::new();
    let mut relaxed_lhs: Option<Expr> = None;
    for t in &terms {
        let (coeff_p, rad_e) = match t {
            Expr::Mul(a, b) => {
                if let Expr::Call(n, args) = b.as_ref()
                    && n == "sqrt"
                    && args.len() == 1
                {
                    (Poly::from_expr(a, limits).ok()?, args[0].clone())
                } else if let Expr::Call(n, args) = a.as_ref()
                    && n == "sqrt"
                    && args.len() == 1
                {
                    (Poly::from_expr(b, limits).ok()?, args[0].clone())
                } else {
                    return None;
                }
            }
            Expr::Call(n, args) if n == "sqrt" && args.len() == 1 => (Poly::one(), args[0].clone()),
            _ => return None,
        };
        let Expr::Mul(x_e, y_e) = &rad_e else {
            return None;
        };
        let xp = Poly::from_expr(x_e, limits).ok()?;
        let yp = Poly::from_expr(y_e, limits).ok()?;
        let half = BigRational::new(BigInt::from(1), BigInt::from(2));
        let am_term = coeff_p
            .mul(&xp.add(&yp, limits).ok()?, limits)
            .ok()?
            .scale(&half)
            .to_expr();
        relaxed_lhs = Some(match relaxed_lhs {
            None => am_term,
            Some(prev) => Expr::mk_add(prev, am_term),
        });
        parsed.push((coeff_p, rad_e, xp, yp));
    }
    let relaxed_lhs = relaxed_lhs?;

    let mut relaxed_prob = problem.clone();
    relaxed_prob.assumptions[assump_idx] = Relation {
        lhs: relaxed_lhs.clone(),
        op: RelOp::Ge,
        rhs: orig_a.rhs.clone(),
    };
    let SolveOutcome::Proved(sub_cert) = strategy.solve(&relaxed_prob, config) else {
        return None;
    };
    if sub_cert.case_split.is_some() || sub_cert.homogenization.is_some() {
        return None;
    }

    // Build pure-L0 proof on `problem`:
    // 1. Lift each `r_i = sqrt(X_i * Y_i)` and prove `P_i * ((X_i + Y_i)/2 - r_i) >= 0`.
    // 2. Add to `Assume(assump_idx)` (`sum P_i * r_i - rhs >= 0`) to derive `relaxed_lhs - rhs >= 0`!
    // 3. Replay `sub_cert`, mapping `Assume(assump_idx)` -> that derived step!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let orig_a_step = builder.push_step(L0Rule::Assume(assump_idx));
    let mut lift_diff_acc: Option<usize> = None;
    for (i, (cp, rad_e, xp, yp)) in parsed.iter().enumerate() {
        let cp_nn = builder.prove_nonneg(&cp.to_expr())?;
        let x_nn = builder.prove_nonneg(&xp.to_expr())?;
        let y_nn = builder.prove_nonneg(&yp.to_expr())?;
        let xy_nn = builder.push_step(L0Rule::MulNonNeg(x_nn, y_nn));
        let xy_id = builder.push_step(L0Rule::PolyIdentity {
            target: rad_e.clone(),
            base: Some(xy_nn),
            ideal_terms: vec![],
        });
        let rv = format!("__aam{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_e.clone(),
            nonneg_step: xy_id,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));

        let half = BigRational::new(BigInt::from(1), BigInt::from(2));
        let half_s = builder.push_step(L0Rule::ConstPos(half.clone()));
        let sum_xy = builder.push_step(L0Rule::AddNonNeg(x_nn, y_nn));
        let am_nn = builder.push_step(L0Rule::MulNonNeg(half_s, sum_xy));
        // `((X + Y)/2)^2 - r^2 = (1/4)*(X - Y)^2 - (r^2 - X*Y) >= 0`!
        let qtr_s = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(4),
        )));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(xp.sub(yp, limits).ok()?.to_expr()));
        let qtr_diff_sq = builder.push_step(L0Rule::MulNonNeg(qtr_s, diff_sq));
        let am_poly = xp.add(yp, limits).ok()?.scale(&half);
        let sq_diff_target = am_poly
            .pow(2, limits)
            .ok()?
            .sub(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff = builder.push_step(L0Rule::PolyIdentity {
            target: sq_diff_target.to_expr(),
            base: Some(qtr_diff_sq),
            ideal_terms: vec![(Expr::int(-1), r_eq)],
        });
        let am_ge_r = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: am_nn,
            rhs_nonneg: r_nn,
            sq_diff,
        });
        let scaled = builder.push_step(L0Rule::MulNonNeg(cp_nn, am_ge_r));
        lift_diff_acc = Some(match lift_diff_acc {
            None => scaled,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
        });
    }
    let diff_sum = lift_diff_acc?;
    let relaxed_raw = builder.push_step(L0Rule::AddNonNeg(orig_a_step, diff_sum));
    let relaxed_target = Poly::from_expr(&relaxed_lhs, limits)
        .ok()?
        .sub(&Poly::from_expr(&orig_a.rhs, limits).ok()?, limits)
        .ok()?;
    let relaxed_assump_step = builder.push_step(L0Rule::PolyIdentity {
        target: relaxed_target.to_expr(),
        base: Some(relaxed_raw),
        ideal_terms: vec![],
    });

    // Replay `sub_cert`!
    let mut sub_lift_remap: Vec<usize> = Vec::with_capacity(sub_cert.radical_lifts.len());
    for rl in &sub_cert.radical_lifts {
        let new_li = builder.radical_lifts.len();
        builder.radical_lifts.push(rl.clone());
        sub_lift_remap.push(new_li);
    }
    let mut remap: Vec<usize> = Vec::with_capacity(sub_cert.steps.len());
    for rule in &sub_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) if *idx == assump_idx => relaxed_assump_step,
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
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
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: remap[*lhs_nonneg],
                rhs_nonneg: remap[*rhs_nonneg],
                sq_diff: remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(li) => {
                builder.push_step(L0Rule::RadicalNonNeg(sub_lift_remap[*li]))
            }
            L0Rule::RadicalEq(li) => builder.push_step(L0Rule::RadicalEq(sub_lift_remap[*li])),
            _ => return None,
        };
        remap.push(nid);
    }
    for (li, &new_li) in sub_lift_remap.iter().enumerate() {
        builder.radical_lifts[new_li].nonneg_step = remap[sub_cert.radical_lifts[li].nonneg_step];
    }
    let cert = builder.finish(remap[sub_cert.conclusion]);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Mixed-Denominator Cauchy-Schwarz Lower Bound:
/// For `sum_i P_i / (Q_i + sqrt((X_i + Y_i)*(X_i + Z_i))) <= R` (e.g.
/// `x / (x + sqrt((x+y)*(x+z))) + ... <= 1`), uses the pure-L0 bound
/// `sqrt((X + Y)*(X + Z)) >= X + sqrt(Y * Z)` (since `(X+Y)(X+Z) - (X+r)^2 = X*(Y+Z - 2r)` and
/// `(Y+Z)^2 - 4*Y*Z = (Y - Z)^2 >= 0`!), reducing to `sum_i P_i / (Q_i + X_i + sqrt(Y_i*Z_i)) <= R`
/// which `strategy.solve` (`sqrt_var_subst` + Buffalo Way) proves in < 2 ms!
pub fn prove_mixed_denom_sqrt_cauchy(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    let (sum_side, other_side, sum_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if !(2..=4).contains(&raw_terms.len()) {
        return None;
    }

    // Parse each term as `P_i / (Q_i + sqrt((X_i + Y_i)*(X_i + Z_i)))`!
    struct MixedTerm {
        p: Poly,
        q: Poly,
        raw_rad: Expr,
        x: Poly,
        y: Poly,
        z: Poly,
    }
    let mut parsed: Vec<MixedTerm> = Vec::with_capacity(raw_terms.len());
    let mut reduced_terms: Vec<Expr> = Vec::with_capacity(raw_terms.len());
    for t in &raw_terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let p = Poly::from_expr(num, limits).ok()?;
        let Expr::Add(da, db) = den.as_ref() else {
            return None;
        };
        let (q_e, rad_e) = if let Expr::Call(n, args) = db.as_ref()
            && n == "sqrt"
            && args.len() == 1
        {
            (da.as_ref(), &args[0])
        } else if let Expr::Call(n, args) = da.as_ref()
            && n == "sqrt"
            && args.len() == 1
        {
            (db.as_ref(), &args[0])
        } else {
            return None;
        };
        let q = Poly::from_expr(q_e, limits).ok()?;
        let Expr::Mul(f1, f2) = rad_e else {
            return None;
        };
        let p1 = Poly::from_expr(f1, limits).ok()?;
        let p2 = Poly::from_expr(f2, limits).ok()?;
        // Find common positive term `x` shared by `p1` and `p2`: `p1 = x + y`, `p2 = x + z`.
        let mut x = Poly::zero();
        for (m, c1) in p1.terms() {
            if let Some(c2) = p2.terms().get(m)
                && c1 == c2
                && c1.is_positive()
            {
                let mut mp = Poly::constant(c1.clone());
                for (v, &e) in m.powers() {
                    mp = mp.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                }
                x = x.add(&mp, limits).ok()?;
            }
        }
        if x.is_zero() {
            return None;
        }
        let y = p1.sub(&x, limits).ok()?;
        let z = p2.sub(&x, limits).ok()?;
        if y.is_zero() || z.is_zero() {
            return None;
        }
        let yz_expr = y.mul(&z, limits).ok()?.to_expr();
        let qx_expr = q.add(&x, limits).ok()?.to_expr();
        let red_den = Expr::mk_add(qx_expr, Expr::Call("sqrt".to_string(), vec![yz_expr]));
        reduced_terms.push(Expr::mk_div(p.to_expr(), red_den));
        parsed.push(MixedTerm {
            p,
            q,
            raw_rad: rad_e.clone(),
            x,
            y,
            z,
        });
    }

    let red_sum = reduced_terms.into_iter().reduce(Expr::mk_add)?;
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: if sum_on_lhs {
            Relation {
                lhs: red_sum,
                op: RelOp::Le,
                rhs: other_side.clone(),
            }
        } else {
            Relation {
                lhs: other_side.clone(),
                op: RelOp::Ge,
                rhs: red_sum,
            }
        },
    };
    let SolveOutcome::Proved(red_cert) = strategy.solve(&red_prob, config) else {
        return None;
    };
    if red_cert.homogenization.is_some() {
        return None;
    }

    lift_red_cert_splits(problem, &red_cert, limits, &|leaf_prob, leaf_red| {
        if leaf_red.homogenization.is_some() {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);

        // Replay `leaf_red` first (which lifts `sqrt(Y_i * Z_i)` and proves `red_prob`!).
        let mut lift_remap = Vec::with_capacity(leaf_red.radical_lifts.len());
        let mut yz_var_map: std::collections::BTreeMap<Poly, (String, usize, usize)> =
            std::collections::BTreeMap::new();
        for rl in &leaf_red.radical_lifts {
            let new_li = builder.radical_lifts.len();
            builder.radical_lifts.push(rl.clone());
            lift_remap.push(new_li);
        }
        let mut step_remap = Vec::with_capacity(leaf_red.steps.len());
        for rule in &leaf_red.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
                L0Rule::AddNonNeg(a, b) => {
                    builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulNonNeg(a, b) => {
                    builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b]))
                }
                L0Rule::MulPos(a, b) => {
                    builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b]))
                }
                L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: base.map(|b| step_remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.clone(), step_remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: step_remap[*product_step],
                    pos_factor_step: step_remap[*pos_factor_step],
                    quotient: quotient.clone(),
                }),
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg,
                    rhs_nonneg,
                    sq_diff,
                } => builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: step_remap[*lhs_nonneg],
                    rhs_nonneg: step_remap[*rhs_nonneg],
                    sq_diff: step_remap[*sq_diff],
                }),
                L0Rule::RadicalNonNeg(li) => {
                    builder.push_step(L0Rule::RadicalNonNeg(lift_remap[*li]))
                }
                L0Rule::RadicalEq(li) => builder.push_step(L0Rule::RadicalEq(lift_remap[*li])),
                _ => return None,
            };
            step_remap.push(nid);
        }
        for (li, &new_li) in lift_remap.iter().enumerate() {
            builder.radical_lifts[new_li].nonneg_step =
                step_remap[leaf_red.radical_lifts[li].nonneg_step];
            let rl = &builder.radical_lifts[new_li];
            if rl.degree == 2
                && let Ok(rp) = Poly::from_expr(&rl.radicand, limits)
            {
                let v = rl.var.clone();
                let rnn = builder.push_step(L0Rule::RadicalNonNeg(new_li));
                let req = builder.push_step(L0Rule::RadicalEq(new_li));
                yz_var_map.insert(rp, (v, rnn, req));
            }
        }
        let red_concl = step_remap[leaf_red.conclusion];

        // Now lift each `R_i = sqrt((X_i + Y_i)*(X_i + Z_i))` and prove `R_i - (X_i + r_i) >= 0`!
        let mut orig_den_polys = Vec::with_capacity(parsed.len());
        let mut orig_den_pos = Vec::with_capacity(parsed.len());
        let mut red_den_polys = Vec::with_capacity(parsed.len());
        let mut red_den_pos = Vec::with_capacity(parsed.len());
        let mut gap_steps = Vec::with_capacity(parsed.len());

        for (i, mt) in parsed.iter().enumerate() {
            let yz_p = mt.y.mul(&mt.z, limits).ok()?;
            let (r_yz_var, r_yz_nn, r_yz_eq) = yz_var_map.get(&yz_p)?.clone();
            let rad_p = Poly::from_expr(&mt.raw_rad, limits).ok()?;
            let rad_pos = builder.prove_pos(&rad_p.to_expr())?;
            let big_r = format!("__mdr{i}");
            let big_li = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: big_r.clone(),
                radicand: mt.raw_rad.clone(),
                nonneg_step: rad_pos,
                degree: 2,
            });
            let big_r_nn = builder.push_step(L0Rule::RadicalNonNeg(big_li));
            let big_r_eq = builder.push_step(L0Rule::RadicalEq(big_li));

            // Prove `Y + Z - 2 * r_yz >= 0` via `NonNegSquareDiff` on `(Y + Z)^2 - 4 * r_yz^2 = (Y - Z)^2 - 4*(r_yz^2 - Y*Z) >= 0`!
            let y_nn = builder.prove_nonneg(&mt.y.to_expr())?;
            let z_nn = builder.prove_nonneg(&mt.z.to_expr())?;
            let y_plus_z = builder.push_step(L0Rule::AddNonNeg(y_nn, z_nn));
            let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
            let two_r_yz = builder.push_step(L0Rule::MulNonNeg(two_s, r_yz_nn));
            let yz_diff_sq = builder.push_step(L0Rule::SquareNonNeg(
                mt.y.sub(&mt.z, limits).ok()?.to_expr(),
            ));
            let sq_d1_target =
                mt.y.add(&mt.z, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?
                    .sub(
                        &Poly::var(&r_yz_var)
                            .pow(2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(4.into())),
                        limits,
                    )
                    .ok()?;
            let sq_d1 = builder.push_step(L0Rule::PolyIdentity {
                target: sq_d1_target.to_expr(),
                base: Some(yz_diff_sq),
                ideal_terms: vec![(Expr::int(-4), r_yz_eq)],
            });
            let am_ge_gm = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: y_plus_z,
                rhs_nonneg: two_r_yz,
                sq_diff: sq_d1,
            });

            // Prove `big_r^2 - (X + r_yz)^2 = X*(Y + Z - 2*r_yz) + (big_r^2 - (X+Y)(X+Z)) - (r_yz^2 - Y*Z) >= 0`!
            let x_nn = builder.prove_nonneg(&mt.x.to_expr())?;
            let x_times_gap = builder.push_step(L0Rule::MulNonNeg(x_nn, am_ge_gm));
            let x_plus_r_nn = builder.push_step(L0Rule::AddNonNeg(x_nn, r_yz_nn));
            let sq_d2_target = Poly::var(&big_r)
                .pow(2, limits)
                .ok()?
                .sub(
                    &mt.x
                        .add(&Poly::var(&r_yz_var), limits)
                        .ok()?
                        .pow(2, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let sq_d2 = builder.push_step(L0Rule::PolyIdentity {
                target: sq_d2_target.to_expr(),
                base: Some(x_times_gap),
                ideal_terms: vec![(Expr::int(1), big_r_eq), (Expr::int(-1), r_yz_eq)],
            });
            let big_r_ge = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: big_r_nn,
                rhs_nonneg: x_plus_r_nn,
                sq_diff: sq_d2,
            });

            // Multiply by `P_i >= 0`: `P_i * ((Q_i + big_r) - (Q_i + X_i + r_yz)) >= 0`!
            let p_nn = builder.prove_nonneg(&mt.p.to_expr())?;
            let gap_i = builder.push_step(L0Rule::MulNonNeg(p_nn, big_r_ge));
            gap_steps.push(gap_i);

            let q_pos = builder.prove_pos(&mt.q.to_expr())?;
            let o_den_p = mt.q.add(&Poly::var(&big_r), limits).ok()?;
            let o_den_s = builder.push_step(L0Rule::AddNonNeg(q_pos, big_r_nn));
            let r_den_p =
                mt.q.add(&mt.x, limits)
                    .ok()?
                    .add(&Poly::var(&r_yz_var), limits)
                    .ok()?;
            let r_den_s = builder.push_step(L0Rule::AddNonNeg(q_pos, x_plus_r_nn));
            orig_den_polys.push(o_den_p);
            orig_den_pos.push(o_den_s);
            red_den_polys.push(r_den_p);
            red_den_pos.push(r_den_s);
        }

        // Combine: `prod(orig_dens) * red_concl + d_other * sum_i gap_i * prod_{j!=i} (orig_den_j * red_den_j) >= 0`!
        let (on, od) = Poly::rational_from_expr(other_side, limits).ok()?;
        let _ = on;
        let od_pos = builder.prove_pos(&od.to_expr())?;
        let mut prod_orig_s = od_pos;
        let mut prod_orig_p = Poly::one();
        let mut prod_red_s =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(1.into())));
        let mut prod_red_p = Poly::one();
        for i in 0..parsed.len() {
            prod_orig_s = builder.push_step(L0Rule::MulPos(prod_orig_s, orig_den_pos[i]));
            prod_orig_p = prod_orig_p.mul(&orig_den_polys[i], limits).ok()?;
            prod_red_s = builder.push_step(L0Rule::MulPos(prod_red_s, red_den_pos[i]));
            prod_red_p = prod_red_p.mul(&red_den_polys[i], limits).ok()?;
        }
        // `red_concl` already has factor `od * prod_red_p`; multiply it by `prod_orig_p`!
        let mut prod_orig_only =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(1.into())));
        for &s in &orig_den_pos {
            prod_orig_only = builder.push_step(L0Rule::MulPos(prod_orig_only, s));
        }
        let mut total = builder.push_step(L0Rule::MulNonNeg(prod_orig_only, red_concl));
        for (i, &gs) in gap_steps.iter().enumerate() {
            let mut t = builder.push_step(L0Rule::MulNonNeg(od_pos, gs));
            for j in 0..parsed.len() {
                if j != i {
                    t = builder.push_step(L0Rule::MulNonNeg(t, orig_den_pos[j]));
                    t = builder.push_step(L0Rule::MulNonNeg(t, red_den_pos[j]));
                }
            }
            total = builder.push_step(L0Rule::AddNonNeg(total, t));
        }
        let _ = prod_orig_s;

        // Register lifted denominator guards `(Q_i + big_r) > 0` for `verify_proof`!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        for (dp, &ds) in orig_den_polys.iter().zip(orig_den_pos.iter()) {
            builder.pos_steps.insert(dp.clone(), ds);
            builder.nonneg_steps.insert(dp.clone(), ds);
            builder.nz_steps.insert(dp.clone(), ds);
        }
        if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
            return None;
        }
        let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
        let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
        let raw = gnl
            .mul(&gdr, limits)
            .ok()?
            .sub(&gnr.mul(&gdl, limits).ok()?, limits)
            .ok()?;
        let target = match leaf_prob.goal.op {
            RelOp::Ge => raw,
            RelOp::Le => raw.neg(),
            _ => return None,
        };
        let lifted_target = prod_red_p.mul(&target, limits).ok()?;
        let prod_id = builder.push_step(L0Rule::PolyIdentity {
            target: lifted_target.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_id,
            pos_factor_step: prod_red_s,
            quotient: target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}

/// Pure-L0 `xy + yz + zx = 1` Quadratic-Radical Factoring Engine (`prove_via_e2_sqrt_factor`):
///
/// Under `x*y + y*z + z*x = 1` (`x, y, z > 0`), `x^2 + 1 = x^2 + xy + yz + zx = (x + y)*(x + z)`.
/// Applies exact pure-L0 AM-GM upper bounds on every `sqrt(x_i^2 + 1)`:
/// 1. Direct form (`sqrt(x_i^2 + 1)` on the `<=` side): `sqrt(x_i^2 + 1) <= (2*x_i + x_j + x_k) / 2`
///    (L0 proof: `((2*x_i+x_j+x_k)/2)^2 - r_i^2 = (x_j - x_k)^2 / 4 - (r_i^2 - (x_i^2+1)) + (e2 - 1) >= 0`).
/// 2. Reciprocal form (`P_i / sqrt(x_i^2 + 1)` on the `<=` side):
///    `P_i / sqrt(x_i^2 + 1) <= (P_i / 2) * (1/(x_i+x_j) + 1/(x_i+x_k))`
///    (L0 proof: `((2*x_i+x_j+x_k)*r_i)^2 - (2*(x_i+x_j)*(x_i+x_k))^2 = (x_i+x_j)*(x_i+x_k)*(x_j-x_k)^2 >= 0` mod `r_i^2 = x_i^2+1, e2 = 1`).
///
/// Combined with `multistep.rs::prove_via_general_recip_subst` (`a+b+c = abc -> xy+yz+zx = 1`),
/// solves `sum 1/sqrt(1+a^2) <= 3/2` and `ab+bc+ca >= 3 + sum sqrt(a^2+1)` in < 5ms!
pub fn prove_via_e2_sqrt_factor(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    // Find either `e2 = x*y + y*z + z*x - 1 = 0` OR `s3 = x + y + z - x*y*z = 0` assumption!
    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let p0 = Poly::var(v0);
    let p1 = Poly::var(v1);
    let p2 = Poly::var(v2);
    let e2_target = p0
        .mul(&p1, limits)
        .ok()?
        .add(&p1.mul(&p2, limits).ok()?, limits)
        .ok()?
        .add(&p2.mul(&p0, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let s3_target = p0
        .add(&p1, limits)
        .ok()?
        .add(&p2, limits)
        .ok()?
        .sub(&p0.mul(&p1, limits).ok()?.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let (e2_idx, e2_sign, is_s3) =
        problem
            .assumptions
            .iter()
            .enumerate()
            .find_map(|(idx, a)| {
                if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                    return None;
                }
                let (num, den) =
                    Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                        .ok()?;
                if den != Poly::one() {
                    return None;
                }
                if num == e2_target {
                    Some((idx, 1i64, false))
                } else if num == e2_target.neg() {
                    Some((idx, -1i64, false))
                } else if num == s3_target {
                    Some((idx, 1i64, true))
                } else if num == s3_target.neg() {
                    Some((idx, -1i64, true))
                } else {
                    None
                }
            })?;

    let (upper_side, lower_side, upper_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(upper_side, &mut terms);
    if terms.is_empty() {
        return None;
    }

    // Helper: identify if `rad` equals `v_i^2 + 1` for some `i in 0..3`.
    let match_v2_plus_1 = |rad: &Expr| -> Option<usize> {
        let rp = Poly::from_expr(rad, limits).ok()?;
        for (i, pv) in [&p0, &p1, &p2].iter().enumerate() {
            let target = pv.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
            if rp == target {
                return Some(i);
            }
        }
        None
    };

    enum E2Term {
        Plain(Expr),
        // `coeff_expr * sqrt(v_i^2 + 1)` where `coeff_expr` is rational (possibly `1 / v_i`).
        Direct(Expr, Expr, usize),
        // `numer_expr / sqrt(v_i^2 + 1)` where `numer_expr` is polynomial/rational.
        Recip(Expr, Expr, usize),
    }

    let mut parsed: Vec<E2Term> = Vec::with_capacity(terms.len());
    let mut has_e2_rad = false;
    for t in &terms {
        if !t.has_radicals() {
            parsed.push(E2Term::Plain((*t).clone()));
            continue;
        }
        // Check `sqrt(v_i^2 + 1)` directly, `c * sqrt(...)`, `sqrt(...) / d`, or `p / sqrt(...)`.
        if let Expr::Call(name, args) = t
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Direct(Expr::int(1), args[0].clone(), vi));
            has_e2_rad = true;
        } else if let Expr::Div(num, den) = t
            && !num.has_radicals()
            && let Expr::Call(name, args) = den.as_ref()
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Recip(num.as_ref().clone(), args[0].clone(), vi));
            has_e2_rad = true;
        } else if let Expr::Div(num, den) = t
            && !den.has_radicals()
            && let Expr::Call(name, args) = num.as_ref()
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Direct(
                Expr::mk_div(Expr::int(1), den.as_ref().clone()),
                args[0].clone(),
                vi,
            ));
            has_e2_rad = true;
        } else if let Expr::Mul(a, b) = t {
            if !a.has_radicals()
                && let Expr::Call(name, args) = b.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && let Some(vi) = match_v2_plus_1(&args[0])
            {
                parsed.push(E2Term::Direct(a.as_ref().clone(), args[0].clone(), vi));
                has_e2_rad = true;
            } else if !b.has_radicals()
                && let Expr::Call(name, args) = a.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && let Some(vi) = match_v2_plus_1(&args[0])
            {
                parsed.push(E2Term::Direct(b.as_ref().clone(), args[0].clone(), vi));
                has_e2_rad = true;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    if !has_e2_rad {
        return None;
    }

    // Build upper-bound expression for each term.
    let v_exprs = [
        Expr::Var(v0.clone()),
        Expr::Var(v1.clone()),
        Expr::Var(v2.clone()),
    ];
    let mut bound_terms: Vec<Expr> = Vec::with_capacity(parsed.len());
    for pt in &parsed {
        match pt {
            E2Term::Plain(e) => bound_terms.push(e.clone()),
            E2Term::Direct(coeff, _, vi) => {
                let vj = &v_exprs[(vi + 1) % 3];
                let vk = &v_exprs[(vi + 2) % 3];
                let vi_e = &v_exprs[*vi];
                let ub = if !is_s3 {
                    // Under `xy+yz+zx=1`: `sqrt(x_i^2+1) <= (2*x_i + x_j + x_k) / 2`
                    Expr::mk_div(
                        Expr::mk_add(
                            Expr::mk_mul(Expr::int(2), vi_e.clone()),
                            Expr::mk_add(vj.clone(), vk.clone()),
                        ),
                        Expr::int(2),
                    )
                } else {
                    // Under `x+y+z=xyz`: `sqrt(x_i^2+1) <= (x_i*(x_j+x_k) + 2*x_j*x_k) / (2*x_j*x_k)`
                    let num = Expr::mk_add(
                        Expr::mk_mul(vi_e.clone(), Expr::mk_add(vj.clone(), vk.clone())),
                        Expr::mk_mul(Expr::int(2), Expr::mk_mul(vj.clone(), vk.clone())),
                    );
                    let den = Expr::mk_mul(Expr::int(2), Expr::mk_mul(vj.clone(), vk.clone()));
                    Expr::mk_div(num, den)
                };
                bound_terms.push(Expr::mk_mul(coeff.clone(), ub));
            }
            E2Term::Recip(numer, _, vi) => {
                let vj = &v_exprs[(vi + 1) % 3];
                let vk = &v_exprs[(vi + 2) % 3];
                let vi_e = &v_exprs[*vi];
                let sum_pair = if !is_s3 {
                    // Under `xy+yz+zx=1`: `1/(x_i+x_j) + 1/(x_i+x_k)`
                    let s1 = Expr::mk_div(Expr::int(1), Expr::mk_add(vi_e.clone(), vj.clone()));
                    let s2 = Expr::mk_div(Expr::int(1), Expr::mk_add(vi_e.clone(), vk.clone()));
                    Expr::mk_add(s1, s2)
                } else {
                    // Under `x+y+z=xyz`: `x_j/(x_i+x_j) + x_k/(x_i+x_k)`
                    let s1 = Expr::mk_div(vj.clone(), Expr::mk_add(vi_e.clone(), vj.clone()));
                    let s2 = Expr::mk_div(vk.clone(), Expr::mk_add(vi_e.clone(), vk.clone()));
                    Expr::mk_add(s1, s2)
                };
                bound_terms.push(Expr::mk_mul(
                    Expr::mk_div(numer.clone(), Expr::int(2)),
                    sum_pair,
                ));
            }
        }
    }
    let reduced_upper = bound_terms.into_iter().reduce(Expr::mk_add)?;
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: if upper_on_lhs {
            Relation {
                lhs: reduced_upper.clone(),
                op: RelOp::Le,
                rhs: lower_side.clone(),
            }
        } else {
            Relation {
                lhs: lower_side.clone(),
                op: RelOp::Ge,
                rhs: reduced_upper.clone(),
            }
        },
    };
    let mut sub_cfg = config.clone();
    sub_cfg.max_multistep_depth = if is_s3 { 1 } else { 0 };
    let SolveOutcome::Proved(red_cert) = strategy.solve(&red_prob, &sub_cfg) else {
        return None;
    };
    if !red_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_red_cert_splits(problem, &red_cert, limits, &|leaf_prob, leaf_cert| {
        if leaf_cert.homogenization.is_some() {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);

        // Lift each distinct `sqrt(v_i^2 + 1) -> __e2r{i}`!
        let mut lift_map: std::collections::BTreeMap<usize, (String, usize, usize)> =
            std::collections::BTreeMap::new();
        for pt in &parsed {
            let (rad, vi) = match pt {
                E2Term::Direct(_, rad, vi) | E2Term::Recip(_, rad, vi) => (rad, *vi),
                E2Term::Plain(_) => continue,
            };
            if lift_map.contains_key(&vi) {
                continue;
            }
            let pos_s = builder.prove_pos(rad)?;
            let rv = format!("__e2r{vi}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: rad.clone(),
                nonneg_step: pos_s,
                degree: 2,
            });
            let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.pos_steps.insert(Poly::var(&rv), r_pos);
            builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![rad.clone()]), r_pos));
            builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
            lift_map.insert(vi, (rv, r_pos, r_eq));
        }

        // Guard denominators after lifting!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
            return None;
        }

        // Splice `leaf_cert` (proves `D_red * (lower_side - reduced_upper) >= 0`).
        let mut remap = Vec::with_capacity(leaf_cert.steps.len());
        for rule in &leaf_cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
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
        let red_s = remap[leaf_cert.conclusion];
        let e2_step = builder.push_step(L0Rule::Assume(e2_idx));

        // Prove each term's local upper bound `U_k - T_k >= 0` cleared by its denominator `D_k > 0`!
        // Collect `(num_diff_poly, den_poly, den_pos_step, diff_step)` for each radical term.
        let mut local_bounds: Vec<(Poly, Poly, usize, usize)> = Vec::new();
        let pv = [&p0, &p1, &p2];
        for pt in &parsed {
            match pt {
                E2Term::Plain(_) => {}
                E2Term::Direct(coeff, _, vi) => {
                    let (rv, r_pos, r_eq) = &lift_map[vi];
                    let (cn, cd) = Poly::rational_from_expr(coeff, limits).ok()?;
                    let cn_nn = builder.prove_nonneg(&cn.to_expr())?;
                    let cd_pos = builder.prove_pos(&cd.to_expr())?;
                    let pi = pv[*vi];
                    let pj = pv[(vi + 1) % 3];
                    let pk = pv[(vi + 2) % 3];
                    let r_p = Poly::var(rv);
                    if !is_s3 {
                        // `L = 2*x_i + x_j + x_k > 0`, `L^2 - 4*r^2 = (x_j - x_k)^2 - 4*(r^2 - (x_i^2+1)) + 4*(e2 - 1) >= 0`!
                        let lin = pi
                            .scale(&BigRational::from_integer(BigInt::from(2)))
                            .add(pj, limits)
                            .ok()?
                            .add(pk, limits)
                            .ok()?;
                        let lin_pos = builder.prove_pos(&lin.to_expr())?;
                        let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_r_pos = builder.push_step(L0Rule::MulPos(two_c, *r_pos));
                        let conj_pos = builder.push_step(L0Rule::AddNonNeg(lin_pos, two_r_pos));
                        let sq_jk = builder
                            .push_step(L0Rule::SquareNonNeg(pj.sub(pk, limits).ok()?.to_expr()));
                        let l_m_2r = lin
                            .sub(
                                &r_p.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let l_p_2r = lin
                            .add(
                                &r_p.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: l_p_2r.mul(&l_m_2r, limits).ok()?.to_expr(),
                            base: Some(sq_jk),
                            ideal_terms: vec![
                                (Expr::int(-4), *r_eq),
                                (Expr::int(4 * e2_sign), e2_step),
                            ],
                        });
                        let diff_base = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: l_m_2r.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let cn_half = builder.push_step(L0Rule::MulNonNeg(cn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(cn_half, diff_base));
                        let num_p = cn
                            .mul(&l_m_2r, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        local_bounds.push((num_p, cd.clone(), cd_pos, term_s));
                    } else {
                        let pjk = pj.mul(pk, limits).ok()?;
                        let pjk_pos = builder.prove_pos(&pjk.to_expr())?;
                        let u_num = pi
                            .mul(&pj.add(pk, limits).ok()?, limits)
                            .ok()?
                            .add(
                                &pjk.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let u_num_pos = builder.prove_pos(&u_num.to_expr())?;
                        let two_jk_r = pjk
                            .mul(&r_p, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(2)));
                        let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_jk_pos = builder.push_step(L0Rule::MulPos(two_c, pjk_pos));
                        let two_jk_r_pos = builder.push_step(L0Rule::MulPos(two_jk_pos, *r_pos));
                        let conj_pos =
                            builder.push_step(L0Rule::AddNonNeg(u_num_pos, two_jk_r_pos));
                        let sq_term = builder.push_step(L0Rule::SquareNonNeg(
                            pi.mul(&pj.sub(pk, limits).ok()?, limits).ok()?.to_expr(),
                        ));
                        let diff_p = u_num.sub(&two_jk_r, limits).ok()?;
                        let conj_p = u_num.add(&two_jk_r, limits).ok()?;
                        let neg4_jk2 = pjk
                            .pow(2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(-4)));
                        let s3_mult = pi
                            .mul(&pjk, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(4 * e2_sign)));
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: conj_p.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(sq_term),
                            ideal_terms: vec![
                                (neg4_jk2.to_expr(), *r_eq),
                                (s3_mult.to_expr(), e2_step),
                            ],
                        });
                        let diff_base = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let cn_half = builder.push_step(L0Rule::MulNonNeg(cn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(cn_half, diff_base));
                        let num_p = cn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = cd.mul(&pjk, limits).ok()?;
                        let den_pos = builder.push_step(L0Rule::MulPos(cd_pos, pjk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    }
                }
                E2Term::Recip(numer, _, vi) => {
                    let (rv, r_pos, r_eq) = &lift_map[vi];
                    let (nn, nd) = Poly::rational_from_expr(numer, limits).ok()?;
                    let nn_nn = builder.prove_nonneg(&nn.to_expr())?;
                    let nd_pos = builder.prove_pos(&nd.to_expr())?;
                    let pi = pv[*vi];
                    let pj = pv[(vi + 1) % 3];
                    let pk = pv[(vi + 2) % 3];
                    let r_p = Poly::var(rv);
                    let sum_ij = pi.add(pj, limits).ok()?;
                    let sum_ik = pi.add(pk, limits).ok()?;
                    let sum_ij_pos = builder.prove_pos(&sum_ij.to_expr())?;
                    let sum_ik_pos = builder.prove_pos(&sum_ik.to_expr())?;
                    let prod_ijk = sum_ij.mul(&sum_ik, limits).ok()?;
                    let prod_ijk_pos = builder.push_step(L0Rule::MulPos(sum_ij_pos, sum_ik_pos));
                    if !is_s3 {
                        let lin = sum_ij.add(&sum_ik, limits).ok()?;
                        let lin_pos = builder.push_step(L0Rule::AddNonNeg(sum_ij_pos, sum_ik_pos));
                        let sq_jk = builder
                            .push_step(L0Rule::SquareNonNeg(pj.sub(pk, limits).ok()?.to_expr()));
                        let base_s = builder.push_step(L0Rule::MulNonNeg(prod_ijk_pos, sq_jk));
                        let lin_r = lin.mul(&r_p, limits).ok()?;
                        let two_prod = prod_ijk.scale(&BigRational::from_integer(BigInt::from(2)));
                        let diff_p = lin_r.sub(&two_prod, limits).ok()?;
                        let conj_p = lin_r.add(&two_prod, limits).ok()?;
                        let lin_r_pos = builder.push_step(L0Rule::MulPos(lin_pos, *r_pos));
                        let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_prod_pos = builder.push_step(L0Rule::MulPos(two_s, prod_ijk_pos));
                        let conj_pos =
                            builder.push_step(L0Rule::AddNonNeg(lin_r_pos, two_prod_pos));
                        let lin2 = lin.pow(2, limits).ok()?;
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: conj_p.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(base_s),
                            ideal_terms: vec![
                                (lin2.to_expr(), *r_eq),
                                (
                                    lin2.scale(&BigRational::from_integer(BigInt::from(-e2_sign)))
                                        .to_expr(),
                                    e2_step,
                                ),
                            ],
                        });
                        let diff_s = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let nn_half = builder.push_step(L0Rule::MulNonNeg(nn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(nn_half, diff_s));
                        let num_p = nn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = nd.mul(&r_p, limits).ok()?.mul(&prod_ijk, limits).ok()?;
                        let nd_r_pos = builder.push_step(L0Rule::MulPos(nd_pos, *r_pos));
                        let den_pos = builder.push_step(L0Rule::MulPos(nd_r_pos, prod_ijk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    } else {
                        let pjk = pj.mul(pk, limits).ok()?;
                        let pjk_pos = builder.prove_pos(&pjk.to_expr())?;
                        let u_num = pi
                            .mul(&pj.add(pk, limits).ok()?, limits)
                            .ok()?
                            .add(
                                &pjk.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let u_num_pos = builder.prove_pos(&u_num.to_expr())?;
                        let sq_term = builder.push_step(L0Rule::SquareNonNeg(
                            pi.mul(&pj.sub(pk, limits).ok()?, limits).ok()?.to_expr(),
                        ));
                        let base_s = builder.push_step(L0Rule::MulNonNeg(prod_ijk_pos, sq_term));
                        let ur = u_num.mul(&r_p, limits).ok()?;
                        let two_prod = prod_ijk.scale(&BigRational::from_integer(BigInt::from(2)));
                        let diff_p = ur.sub(&two_prod, limits).ok()?;
                        let conj_p = ur.add(&two_prod, limits).ok()?;
                        let ur_pos = builder.push_step(L0Rule::MulPos(u_num_pos, *r_pos));
                        let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_prod_pos = builder.push_step(L0Rule::MulPos(two_s, prod_ijk_pos));
                        let conj_pos = builder.push_step(L0Rule::AddNonNeg(ur_pos, two_prod_pos));
                        let u2 = u_num.pow(2, limits).ok()?;
                        let eq_r_mult = pjk.mul(&u2, limits).ok()?;
                        let eq_s3_mult = pi
                            .mul(&u2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
                        let full_fac = pjk.mul(&conj_p, limits).ok()?;
                        let full_fac_pos = builder.push_step(L0Rule::MulPos(pjk_pos, conj_pos));
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: full_fac.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(base_s),
                            ideal_terms: vec![
                                (eq_r_mult.to_expr(), *r_eq),
                                (eq_s3_mult.to_expr(), e2_step),
                            ],
                        });
                        let diff_s = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: full_fac_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let nn_half = builder.push_step(L0Rule::MulNonNeg(nn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(nn_half, diff_s));
                        let num_p = nn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = nd.mul(&r_p, limits).ok()?.mul(&prod_ijk, limits).ok()?;
                        let nd_r_pos = builder.push_step(L0Rule::MulPos(nd_pos, *r_pos));
                        let den_pos = builder.push_step(L0Rule::MulPos(nd_r_pos, prod_ijk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    }
                }
            }
        }

        // Combine `red_s` (whose cleared denominator is `d_red * d_low`) and all `local_bounds`!
        let (_, d_red) = Poly::rational_from_expr(&reduced_upper, limits).ok()?;
        let (_, d_low) = Poly::rational_from_expr(lower_side, limits).ok()?;
        let d_red_pos = builder.prove_pos(&d_red.to_expr())?;
        let d_low_pos = builder.prove_pos(&d_low.to_expr())?;
        let mut common_den = d_red.mul(&d_low, limits).ok()?;
        let mut common_pos = builder.push_step(L0Rule::MulPos(d_red_pos, d_low_pos));

        // Add each local bound `(num_k / den_k)` to `red_s / (d_red * d_low)`!
        let mut cur_step = red_s;
        for (_, den_k, den_k_pos, step_k) in &local_bounds {
            let t1 = builder.push_step(L0Rule::MulNonNeg(cur_step, *den_k_pos));
            let t2 = builder.push_step(L0Rule::MulNonNeg(*step_k, common_pos));
            cur_step = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            common_den = common_den.mul(den_k, limits).ok()?;
            common_pos = builder.push_step(L0Rule::MulPos(common_pos, *den_k_pos));
        }

        // Target cleared polynomial of `leaf_prob`:
        let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
        let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
        let raw = gnl
            .mul(&gdr, limits)
            .ok()?
            .sub(&gnr.mul(&gdl, limits).ok()?, limits)
            .ok()?;
        let goal_target = match leaf_prob.goal.op {
            RelOp::Ge => raw,
            RelOp::Le => raw.neg(),
            _ => return None,
        };
        let goal_den = gdl.mul(&gdr, limits).ok()?;
        // `cur_step` proves `(common_den / goal_den) * goal_target >= 0`, or multiply by `goal_den` and divide by `common_den`!
        let goal_den_pos = builder.prove_pos(&goal_den.to_expr())?;
        let scaled_cur = builder.push_step(L0Rule::MulNonNeg(cur_step, goal_den_pos));
        let expected = common_den.mul(&goal_target, limits).ok()?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: expected.to_expr(),
            base: Some(scaled_cur),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: common_pos,
            quotient: goal_target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}

/// Extract radical-free `(num_sq, den_sq)` representing `e^2` if `e` is a product/quotient of
/// rational expressions and `sqrt(...)` factors.
fn extract_expr_square(e: &Expr, limits: PolyLimits) -> Option<(Poly, Poly)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Poly::rational_from_expr(&args[0], limits).ok()
        }
        Expr::Mul(a, b) => {
            let (na, da) = extract_expr_square(a, limits)?;
            let (nb, db) = extract_expr_square(b, limits)?;
            Some((na.mul(&nb, limits).ok()?, da.mul(&db, limits).ok()?))
        }
        Expr::Div(a, b) => {
            let (na, da) = extract_expr_square(a, limits)?;
            let (nb, db) = extract_expr_square(b, limits)?;
            Some((na.mul(&db, limits).ok()?, da.mul(&nb, limits).ok()?))
        }
        _ if !e.has_radicals() => {
            let (n, d) = Poly::rational_from_expr(e, limits).ok()?;
            Some((n.pow(2, limits).ok()?, d.pow(2, limits).ok()?))
        }
        _ => None,
    }
}

/// Exact polynomial division `poly = q * eq_p + rem` eliminating `r_var^2` using `eq_p = rd * r_var^2 - rn`
/// where `rd` is a single-term polynomial (constant or monomial, e.g. `1`, `a`, `c`).
fn div_rem_by_r_sq_rad(
    poly: &Poly,
    eq_p: &Poly,
    r_var: &str,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    // Find leading coefficient `rd` of `r_var^2` in `eq_p`.
    let mut rd_poly = Poly::zero();
    for (m, c) in eq_p.terms() {
        if m.powers().get(r_var).copied().unwrap_or(0) == 2 {
            let mut np = m.powers().clone();
            np.remove(r_var);
            let mut term = Poly::constant(c.clone());
            for (v, &pe) in &np {
                term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
            }
            rd_poly = rd_poly.add(&term, limits).ok()?;
        }
    }
    if rd_poly.num_terms() != 1 {
        return None;
    }
    let (rd_mon, rd_coeff) = rd_poly.terms().iter().next()?;
    if rd_coeff.is_zero() {
        return None;
    }
    let mut rem = poly.clone();
    let mut quot = Poly::zero();
    for _ in 0..16 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if e >= 2 {
                // Check divisibility by `rd_mon`.
                let mut new_p = m.powers().clone();
                if e == 2 {
                    new_p.remove(r_var);
                } else {
                    new_p.insert(r_var.to_string(), e - 2);
                }
                let mut div_ok = true;
                for (rv, &re) in rd_mon.powers() {
                    let cur_e = new_p.get(rv).copied().unwrap_or(0);
                    if cur_e < re {
                        div_ok = false;
                        break;
                    }
                    if cur_e == re {
                        new_p.remove(rv);
                    } else {
                        new_p.insert(rv.clone(), cur_e - re);
                    }
                }
                if !div_ok {
                    continue;
                }
                let mut term = Poly::constant(c / rd_coeff);
                for (v, &pe) in &new_p {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        quot = quot.add(&step_q, limits).ok()?;
        let sub_p = step_q.mul(eq_p, limits).ok()?;
        rem = rem.sub(&sub_p, limits).ok()?;
    }
    Some((quot, rem))
}

/// Pure-L0 3-Term Radical AM-GM Engine (`T_1 + T_2 + T_3 >= R`):
///
/// Uses the exact pure-L0 polynomial identity
///   `(T_1 + T_2 + T_3)^3 - 27*T_1*T_2*T_3 = (1/2)*(T_1+T_2+T_3)*sum(T_i-T_j)^2 + 3*sum T_i*(T_j-T_k)^2 >= 0`
/// and squares both sides to reduce to the radical-free inequality
///   `729 * (T_1^2 * T_2^2 * T_3^2) >= R^6`!
///
/// Solves `sum sqrt((a+b)/c) >= 3*sqrt(2)`, `sum sqrt(1/a-1)*sqrt(1/b-1) >= 6` (`a+b+c=1`),
/// `sum sqrt(a(b+c)) >= 3*sqrt(2abc)` (`a+b+c=3`), etc., with full `CaseSplitCert` lifting!
pub fn prove_radical_sum_via_amgm(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le if problem.goal.rhs.has_radicals() => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 || !terms.iter().all(|t| t.has_radicals()) {
        return None;
    }

    // Extract radical-free squares `T_i^2 = N_i / D_i` and `R^2 = NR / DR`.
    let mut sq_terms = Vec::with_capacity(3);
    for t in &terms {
        sq_terms.push(extract_expr_square(t, limits)?);
    }
    let (nr, dr) = extract_expr_square(rhs_side, limits)?;

    // Build reduced radical-free inequality: `729 * N_1 * N_2 * N_3 * DR^3 >= NR^3 * D_1 * D_2 * D_3`!
    let n_prod = sq_terms[0]
        .0
        .mul(&sq_terms[1].0, limits)
        .ok()?
        .mul(&sq_terms[2].0, limits)
        .ok()?;
    let d_prod = sq_terms[0]
        .1
        .mul(&sq_terms[1].1, limits)
        .ok()?
        .mul(&sq_terms[2].1, limits)
        .ok()?;
    let lhs_red = n_prod
        .mul(&dr.pow(3, limits).ok()?, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(729)));
    let rhs_red = nr.pow(3, limits).ok()?.mul(&d_prod, limits).ok()?;
    if lhs_red.degree() > 14 || rhs_red.degree() > 14 {
        return None;
    }

    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_red.to_expr(),
            op: RelOp::Ge,
            rhs: rhs_red.to_expr(),
        },
    };
    let mut sub_cfg = config.clone();
    sub_cfg.max_multistep_depth = 0;
    let red_cert = if let Some(bc) = crate::buffalo::prove_via_buffalo_way(&red_prob, false, limits)
    {
        bc
    } else if let SolveOutcome::Proved(sc) = strategy.solve(&red_prob, &sub_cfg) {
        sc
    } else {
        return None;
    };
    if !red_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_red_cert_splits(problem, &red_cert, limits, &|leaf_prob, leaf_cert| {
        if leaf_cert.homogenization.is_some() {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);

        // Collect all unique `sqrt(...)` radicands across `sum_side` and `rhs_side`.
        let mut rads: Vec<Expr> = Vec::new();
        for rad in sum_side
            .sqrt_radicands()
            .into_iter()
            .chain(rhs_side.sqrt_radicands())
        {
            if !rads.contains(&rad) {
                rads.push(rad);
            }
        }
        if rads.is_empty() || rads.len() > 6 {
            return None;
        }

        // Guard denominators inside radicands and lift every `sqrt(rad_i) -> __ram{i}`!
        // Note: only handle radicands with constant denominator (`rd == const`) so `r_eq` divides cleanly,
        // OR if `rad = A / B` with variable `B`, lift `r_i^2 * B - A = 0` directly and clear `B`!
        let mut r_eqs: Vec<(Poly, Poly, usize)> = Vec::new(); // (eq_p, rd_poly, eq_step)
        let mut lifted_terms: Vec<Expr> = terms.iter().map(|t| (*t).clone()).collect();
        let mut lifted_rhs = rhs_side.clone();
        for (ri, rad) in rads.iter().enumerate() {
            if !builder.guard_all_denominators(rad) {
                return None;
            }
            let (rn, rd) = Poly::rational_from_expr(rad, limits).ok()?;
            let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(&rn.to_expr()) {
                (ps, true)
            } else {
                (builder.prove_nonneg(&rn.to_expr())?, false)
            };
            let rv = format!("__ram{ri}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: rad.clone(),
                nonneg_step: nn_step,
                degree: 2,
            });
            let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
            if is_pos {
                builder.pos_steps.insert(Poly::var(&rv), r_nn);
            }
            let eq_p = rd
                .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
                .ok()?
                .sub(&rn, limits)
                .ok()?;
            r_eqs.push((eq_p, rd, r_eq));
            for lt in &mut lifted_terms {
                *lt = lt.replace_frac_power(rad, 2, &rv);
            }
            lifted_rhs = lifted_rhs.replace_frac_power(rad, 2, &rv);
        }

        if lifted_terms.iter().any(|t| t.has_radicals()) || lifted_rhs.has_radicals() {
            return None;
        }
        let mut lifted_sum = lifted_terms[0].clone();
        for lt in &lifted_terms[1..] {
            lifted_sum = Expr::mk_add(lifted_sum, lt.clone());
        }
        if !builder.guard_all_denominators(&lifted_sum)
            || !builder.guard_all_denominators(&lifted_rhs)
        {
            return None;
        }

        // Convert lifted `T_1, T_2, T_3` to common denominator `D_t` -> `T_i = tn_i / D_t`!
        let mut t_rats = Vec::with_capacity(3);
        for lt in &lifted_terms {
            t_rats.push(Poly::rational_from_expr(lt, limits).ok()?);
        }
        let (rn_r, rd_r) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
        let t0 = t_rats[0]
            .0
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let t1 = t_rats[1]
            .0
            .mul(&t_rats[0].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let t2 = t_rats[2]
            .0
            .mul(&t_rats[0].1, limits)
            .ok()?
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let d_common = t_rats[0]
            .1
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?;
        let r_scaled = rn_r.mul(&d_common, limits).ok()?;

        // Prove `t0, t1, t2, r_scaled >= 0`!
        let t0_nn = builder.prove_nonneg(&t0.to_expr())?;
        let t1_nn = builder.prove_nonneg(&t1.to_expr())?;
        let t2_nn = builder.prove_nonneg(&t2.to_expr())?;
        let r_nn = builder.prove_nonneg(&r_scaled.to_expr())?;
        let s_poly = t0.add(&t1, limits).ok()?.add(&t2, limits).ok()?;
        let t01_nn = builder.push_step(L0Rule::AddNonNeg(t0_nn, t1_nn));
        let s_nn = builder.push_step(L0Rule::AddNonNeg(t01_nn, t2_nn));

        // Pure-L0 3-term AM-GM:
        // `(t0+t1+t2)^3 - 27*t0*t1*t2 = (1/2)*(t0+t1+t2)*((t0-t1)^2+(t1-t2)^2+(t2-t0)^2) + 3*(t0*(t1-t2)^2+t1*(t2-t0)^2+t2*(t0-t1)^2) >= 0`!
        let sq01 = builder.push_step(L0Rule::SquareNonNeg(t0.sub(&t1, limits).ok()?.to_expr()));
        let sq12 = builder.push_step(L0Rule::SquareNonNeg(t1.sub(&t2, limits).ok()?.to_expr()));
        let sq20 = builder.push_step(L0Rule::SquareNonNeg(t2.sub(&t0, limits).ok()?.to_expr()));
        let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
        let sum_sq = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let half_s_nn = builder.push_step(L0Rule::MulNonNeg(half, s_nn));
        let part1 = builder.push_step(L0Rule::MulNonNeg(half_s_nn, sum_sq));
        let three = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
        let w0 = builder.push_step(L0Rule::MulNonNeg(t0_nn, sq12));
        let w1 = builder.push_step(L0Rule::MulNonNeg(t1_nn, sq20));
        let w2 = builder.push_step(L0Rule::MulNonNeg(t2_nn, sq01));
        let w01 = builder.push_step(L0Rule::AddNonNeg(w0, w1));
        let wsum = builder.push_step(L0Rule::AddNonNeg(w01, w2));
        let part2 = builder.push_step(L0Rule::MulNonNeg(three, wsum));
        let amgm_raw = builder.push_step(L0Rule::AddNonNeg(part1, part2));

        let s3 = s_poly.pow(3, limits).ok()?;
        let prod27 = t0
            .mul(&t1, limits)
            .ok()?
            .mul(&t2, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(27)));
        let s3_m_p = s3.sub(&prod27, limits).ok()?;
        let amgm3_step = builder.push_step(L0Rule::PolyIdentity {
            target: s3_m_p.to_expr(),
            base: Some(amgm_raw),
            ideal_terms: vec![],
        });

        // Square: `s^6 - 729*(t0*t1*t2)^2 = (s^3 - 27*t0*t1*t2) * (s^3 + 27*t0*t1*t2) >= 0`!
        let s2_nn = builder.push_step(L0Rule::MulNonNeg(s_nn, s_nn));
        let s3_nn = builder.push_step(L0Rule::MulNonNeg(s2_nn, s_nn));
        let c27 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(
            27,
        ))));
        let t01_p = builder.push_step(L0Rule::MulNonNeg(t0_nn, t1_nn));
        let t012_p = builder.push_step(L0Rule::MulNonNeg(t01_p, t2_nn));
        let prod27_nn = builder.push_step(L0Rule::MulNonNeg(c27, t012_p));
        let s3_plus_p = builder.push_step(L0Rule::AddNonNeg(s3_nn, prod27_nn));
        let amgm6_step = builder.push_step(L0Rule::MulNonNeg(amgm3_step, s3_plus_p));

        // Splice `leaf_cert` (proves `lhs_red - rhs_red >= 0`).
        let mut remap = Vec::with_capacity(leaf_cert.steps.len());
        for rule in &leaf_cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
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
        let red_s = remap[leaf_cert.conclusion];

        // Scale `red_s` so its positive polynomial matches `729*(t0*t1*t2)^2 - r_scaled^6` modulo `r_eqs`!
        // Note: `729*(t0*t1*t2)^2 - r_scaled^6` reduced by `r_i^2 = rn_i / rd_i` equals
        // `scale_fac * (lhs_red - rhs_red)`! Compute `prod(rd_i^2)` multiplier cleanly!
        let mut mul_p = Poly::one();
        let mut mul_s =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(1))));
        for (_, rd_i, _) in &r_eqs {
            if *rd_i != Poly::one() {
                let rdi_pos = builder.prove_pos(&rd_i.to_expr())?;
                mul_p = mul_p.mul(rd_i, limits).ok()?.mul(rd_i, limits).ok()?;
                let tmp_m = builder.push_step(L0Rule::MulPos(mul_s, rdi_pos));
                mul_s = builder.push_step(L0Rule::MulPos(tmp_m, rdi_pos));
            }
        }
        // Check `s^6 - r_scaled^6`:
        let s6_m_r6 = s_poly
            .pow(6, limits)
            .ok()?
            .sub(&r_scaled.pow(6, limits).ok()?, limits)
            .ok()?;
        let p729 = prod27.pow(2, limits).ok()?;
        let r6 = r_scaled.pow(6, limits).ok()?;
        let gap_raw = p729.sub(&r6, limits).ok()?;

        // Reduce `gap_raw * mul_p` modulo `r_eqs` to eliminate all `r_i^2`!
        let mut scaled_gap = gap_raw.mul(&mul_p, limits).ok()?;
        let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
        for (ri, (eq_p, rd_i, eq_step)) in r_eqs.iter().enumerate() {
            let rv = &builder.radical_lifts[ri].var;
            if let Some((q, rem)) = div_rem_by_r_sq_rad(&scaled_gap, eq_p, rv, limits) {
                if !q.is_zero() {
                    ideal_terms.push((q.to_expr(), *eq_step));
                }
                scaled_gap = rem;
            } else {
                // `rd_i` is a non-constant polynomial: divide `scaled_gap` by `rd_i * r^2 - rn_i` by multiplying
                // or extracting `r^2` terms divisible by `rd_i`!
                let _ = rd_i;
                return None;
            }
        }
        // Now `scaled_gap` is radical-free and should equal `m_fac * red_diff` for a positive monomial/constant `m_fac`!
        let red_diff = lhs_red.sub(&rhs_red, limits).ok()?;
        let scaled_red_step = if scaled_gap == red_diff {
            red_s
        } else {
            // Find candidate single-term factor `m_fac` by dividing the lexicographically smallest
            // monomial of `scaled_gap` by the lexicographically smallest monomial of `red_diff`.
            let (m0, c0) = red_diff.terms().iter().next()?;
            let (m1, c1) = scaled_gap.terms().iter().next()?;
            let ratio = c1 / c0;
            if !ratio.is_positive() {
                return None;
            }
            let mut m_fac = Poly::constant(ratio);
            for (v, &e1) in m1.powers() {
                let e0 = m0.powers().get(v).copied().unwrap_or(0);
                if e1 < e0 {
                    return None;
                }
                if e1 > e0 {
                    m_fac = m_fac
                        .mul(&Poly::var(v).pow(e1 - e0, limits).ok()?, limits)
                        .ok()?;
                }
            }
            if red_diff.mul(&m_fac, limits).ok()? != scaled_gap {
                return None;
            }
            let fac_pos = builder.prove_pos(&m_fac.to_expr())?;
            builder.push_step(L0Rule::MulNonNeg(fac_pos, red_s))
        };

        // Combine: `mul_p * (s^6 - r_scaled^6) = mul_p * (s^6 - 729*(t0*t1*t2)^2) + scaled_red_step + sum q_i * eq_i`!
        let scaled_amgm6 = builder.push_step(L0Rule::MulNonNeg(mul_s, amgm6_step));
        let sum6 = builder.push_step(L0Rule::AddNonNeg(scaled_amgm6, scaled_red_step));
        let s6_r6_scaled = builder.push_step(L0Rule::PolyIdentity {
            target: mul_p.mul(&s6_m_r6, limits).ok()?.to_expr(),
            base: Some(sum6),
            ideal_terms,
        });
        let s6_r6_step = if mul_p == Poly::one() {
            s6_r6_scaled
        } else {
            builder.push_step(L0Rule::DivPosFactor {
                product_step: s6_r6_scaled,
                pos_factor_step: mul_s,
                quotient: s6_m_r6.to_expr(),
            })
        };

        // `s^6 - r^6 >= 0` -> `NonNegSquareDiff` -> `s^3 - r^3 >= 0`!
        let r2_nn = builder.push_step(L0Rule::MulNonNeg(r_nn, r_nn));
        let r3_nn = builder.push_step(L0Rule::MulNonNeg(r2_nn, r_nn));
        let s3_r3_step = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: s3_nn,
            rhs_nonneg: r3_nn,
            sq_diff: s6_r6_step,
        });

        // `s^3 - r^3 = (s - r) * (s^2 + s*r + r^2) >= 0` -> `DivPosFactor` on `s^2 + s*r + r^2 > 0`!
        let geom2 = s_poly
            .pow(2, limits)
            .ok()?
            .add(&s_poly.mul(&r_scaled, limits).ok()?, limits)
            .ok()?
            .add(&r_scaled.pow(2, limits).ok()?, limits)
            .ok()?;
        let geom2_pos = builder.prove_pos(&geom2.to_expr())?;
        let s_m_r = s_poly.sub(&r_scaled, limits).ok()?;
        let geom_prod_s = builder.push_step(L0Rule::PolyIdentity {
            target: geom2.mul(&s_m_r, limits).ok()?.to_expr(),
            base: Some(s3_r3_step),
            ideal_terms: vec![],
        });
        let s_ge_r = builder.push_step(L0Rule::DivPosFactor {
            product_step: geom_prod_s,
            pos_factor_step: geom2_pos,
            quotient: s_m_r.to_expr(),
        });

        // Match exact cleared goal polynomial of `leaf_prob`!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
        let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
        let raw = gnl
            .mul(&gdr, limits)
            .ok()?
            .sub(&gnr.mul(&gdl, limits).ok()?, limits)
            .ok()?;
        let goal_target = match leaf_prob.goal.op {
            RelOp::Ge => raw,
            RelOp::Le => raw.neg(),
            _ => return None,
        };
        let concl = if s_m_r == goal_target {
            s_ge_r
        } else {
            builder.push_step(L0Rule::PolyIdentity {
                target: goal_target.to_expr(),
                base: Some(s_ge_r),
                ideal_terms: vec![],
            })
        };
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}
