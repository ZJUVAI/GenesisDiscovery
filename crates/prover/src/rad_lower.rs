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
    let red_cert = if let SolveOutcome::Proved(rc) = strategy.solve(&red_prob, &sub_cfg) {
        rc
    } else if is_s3 {
        // Direct pure-L0 proof via `a+b+c = abc |- ab+bc+ca >= 9`:
        // `(ab+bc+ca)*(ab+bc+ca - 9) = (1/2)*sum(ab-bc)^2 + (3/2)*sum(a-b)^2 - 3*(a+b+c)*(a+b+c - abc) >= 0`.
        let mut rb = CertBuilder::new(limits);
        rb.seed_assumptions(&red_prob);
        if !rb.guard_all_denominators(&red_prob.goal.lhs)
            || !rb.guard_all_denominators(&red_prob.goal.rhs)
        {
            return None;
        }
        let (rnl, rdl) = Poly::rational_from_expr(&red_prob.goal.lhs, limits).ok()?;
        let (rnr, rdr) = Poly::rational_from_expr(&red_prob.goal.rhs, limits).ok()?;
        let r_raw = rnl
            .mul(&rdr, limits)
            .ok()?
            .sub(&rnr.mul(&rdl, limits).ok()?, limits)
            .ok()?;
        let r_target = match red_prob.goal.op {
            RelOp::Ge => r_raw,
            RelOp::Le => r_raw.neg(),
            _ => return None,
        };
        let ab = p0.mul(&p1, limits).ok()?;
        let bc = p1.mul(&p2, limits).ok()?;
        let ca = p2.mul(&p0, limits).ok()?;
        let e2_p = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
        let s_p = p0.add(&p1, limits).ok()?.add(&p2, limits).ok()?;
        let abc_p = ab.mul(&p2, limits).ok()?;
        let s3_step = rb.push_step(L0Rule::Assume(e2_idx));

        let sq_e1 = rb.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
        let sq_e2 = rb.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
        let sq_e3 = rb.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
        let sq_e12 = rb.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
        let sq_e_all = rb.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
        let half_c = rb.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let part_e = rb.push_step(L0Rule::MulNonNeg(half_c, sq_e_all));

        let sq_v1 = rb.push_step(L0Rule::SquareNonNeg(p0.sub(&p1, limits).ok()?.to_expr()));
        let sq_v2 = rb.push_step(L0Rule::SquareNonNeg(p1.sub(&p2, limits).ok()?.to_expr()));
        let sq_v3 = rb.push_step(L0Rule::SquareNonNeg(p2.sub(&p0, limits).ok()?.to_expr()));
        let sq_v12 = rb.push_step(L0Rule::AddNonNeg(sq_v1, sq_v2));
        let sq_v_all = rb.push_step(L0Rule::AddNonNeg(sq_v12, sq_v3));
        let three_half = rb.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(3),
            BigInt::from(2),
        )));
        let part_v = rb.push_step(L0Rule::MulNonNeg(three_half, sq_v_all));
        let base_e2 = rb.push_step(L0Rule::AddNonNeg(part_e, part_v));

        let e2_m_9 = e2_p
            .sub(
                &Poly::constant(BigRational::from_integer(BigInt::from(9))),
                limits,
            )
            .ok()?;
        let neg3_s = s_p.scale(&BigRational::from_integer(BigInt::from(-3 * e2_sign)));
        let prod_e2 = rb.push_step(L0Rule::PolyIdentity {
            target: e2_p.mul(&e2_m_9, limits).ok()?.to_expr(),
            base: Some(base_e2),
            ideal_terms: vec![(neg3_s.to_expr(), s3_step)],
        });
        let e2_pos = rb.prove_pos(&e2_p.to_expr())?;
        let e2_ge_9 = rb.push_step(L0Rule::DivPosFactor {
            product_step: prod_e2,
            pos_factor_step: e2_pos,
            quotient: e2_m_9.to_expr(),
        });

        // Match `r_target == k_fac * (abc * (e2 - 9) - e2 * (a+b+c - abc))` where `k_fac = (rdl * rdr) / (2*abc)`!
        let r_den = rdl.mul(&rdr, limits).ok()?;
        if r_den.num_terms() != 1 {
            return None;
        }
        let (dm, dc) = r_den.terms().iter().next()?;
        let mut k_fac = Poly::constant(dc / BigRational::from_integer(BigInt::from(2)));
        for (v, &e) in dm.powers() {
            let need = if v == v0 || v == v1 || v == v2 { 1 } else { 0 };
            if e < need {
                return None;
            }
            if e > need {
                k_fac = k_fac
                    .mul(&Poly::var(v).pow(e - need, limits).ok()?, limits)
                    .ok()?;
            }
        }
        let k_abc = k_fac.mul(&abc_p, limits).ok()?;
        let k_abc_pos = rb.prove_pos(&k_abc.to_expr())?;
        let main_s = rb.push_step(L0Rule::MulNonNeg(k_abc_pos, e2_ge_9));
        let ideal_q = k_fac
            .mul(&e2_p, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
        let r_concl = rb.push_step(L0Rule::PolyIdentity {
            target: r_target.to_expr(),
            base: Some(main_s),
            ideal_terms: vec![(ideal_q.to_expr(), s3_step)],
        });
        let rc = rb.finish(r_concl);
        if verify_proof(&red_prob, &rc, limits).is_ok() {
            rc
        } else {
            return None;
        }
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
            // Find candidate single-term factor `m_fac` using variable-wise minimum exponents
            // (since multiplying by a monomial can change BTreeMap iteration order!).
            let min_exps = |p: &Poly| -> std::collections::BTreeMap<String, u32> {
                let mut vars = std::collections::BTreeSet::new();
                for m in p.terms().keys() {
                    for v in m.powers().keys() {
                        vars.insert(v.clone());
                    }
                }
                let mut res = std::collections::BTreeMap::new();
                for v in vars {
                    let me = p
                        .terms()
                        .keys()
                        .map(|m| m.powers().get(&v).copied().unwrap_or(0))
                        .min()
                        .unwrap_or(0);
                    if me > 0 {
                        res.insert(v, me);
                    }
                }
                res
            };
            let min0 = min_exps(&red_diff);
            let min1 = min_exps(&scaled_gap);
            let mut m_fac_pows = std::collections::BTreeMap::new();
            for (v, &e1) in &min1 {
                let e0 = min0.get(v).copied().unwrap_or(0);
                if e1 < e0 {
                    return None;
                }
                if e1 > e0 {
                    m_fac_pows.insert(v.clone(), e1 - e0);
                }
            }
            let (m0, c0) = red_diff.terms().iter().next()?;
            let mut target_m_pows = m0.powers().clone();
            for (v, &de) in &m_fac_pows {
                *target_m_pows.entry(v.clone()).or_insert(0) += de;
            }
            let target_m = expr::Monomial::from_powers(target_m_pows);
            let c1 = scaled_gap.terms().get(&target_m)?;
            let ratio = c1 / c0;
            if !ratio.is_positive() {
                return None;
            }
            let mut m_fac = Poly::constant(ratio);
            for (v, &de) in &m_fac_pows {
                m_fac = m_fac
                    .mul(&Poly::var(v).pow(de, limits).ok()?, limits)
                    .ok()?;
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

/// Pure-L0 `ab + bc + ca = 1` Irrational-Equality-Point (`a = b = c = 1/sqrt(3)`) Engine:
/// Proves symmetric rational inequalities under `a, b, c >= 0, a*b + b*c + c*a = 1` with `sqrt(3)`
/// bounds (`sum 1/(1+a) >= 3*sqrt(3)/(sqrt(3)+1)` and `sum a^2/(1+a) >= sqrt(3)/(sqrt(3)+1)`),
/// using the exact pure-L0 decomposition:
///   `(2 - r)*(s - r) + (1 - 3*r*p) >= 0` (`r = sqrt(3), s = a+b+c, p = a*b*c`).
pub fn prove_via_sqrt3_e2_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    if !problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() {
        return None;
    }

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
    let (e2_idx, e2_sign) = problem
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
                Some((idx, 1i64))
            } else if num == e2_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    // Check that the only radical in the goal is `sqrt(3)`.
    let mut rads = problem.goal.lhs.sqrt_radicands();
    rads.extend(problem.goal.rhs.sqrt_radicands());
    rads.dedup();
    if rads.len() != 1 || rads[0] != Expr::int(3) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let three_pos = builder.prove_pos(&Expr::int(3))?;
    let lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r3".to_string(),
        radicand: Expr::int(3),
        nonneg_step: three_pos,
        degree: 2,
    });
    let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
    let pr = Poly::var("__r3");
    builder.pos_steps.insert(pr.clone(), r_pos);
    builder.nonneg_steps.insert(pr.clone(), r_pos);
    builder
        .denom_guards
        .push((Expr::Call("sqrt".into(), vec![Expr::int(3)]), r_pos));
    builder.denom_guards.push((Expr::Var("__r3".into()), r_pos));

    let gl = problem
        .goal
        .lhs
        .replace_frac_power(&Expr::int(3), 2, "__r3");
    let gr = problem
        .goal
        .rhs
        .replace_frac_power(&Expr::int(3), 2, "__r3");
    if gl.has_radicals() || gr.has_radicals() {
        return None;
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
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };

    // Derive the 3 universal `ab + bc + ca = 1` facts:
    // 1. `s - r >= 0` (`s = a+b+c`)
    let s_poly = p0.add(&p1, limits).ok()?.add(&p2, limits).ok()?;
    let p_poly = p0.mul(&p1, limits).ok()?.mul(&p2, limits).ok()?;
    let e2_step = builder.push_step(L0Rule::Assume(e2_idx));

    let sq01 = builder.push_step(L0Rule::SquareNonNeg(p0.sub(&p1, limits).ok()?.to_expr()));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(p1.sub(&p2, limits).ok()?.to_expr()));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(p2.sub(&p0, limits).ok()?.to_expr()));
    let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq_sum = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_sum));
    let s_m_r = s_poly.sub(&pr, limits).ok()?;
    let s_p_r = s_poly.add(&pr, limits).ok()?;
    let s2_m_r2 = s_p_r.mul(&s_m_r, limits).ok()?;
    let s2_m_r2_s = builder.push_step(L0Rule::PolyIdentity {
        target: s2_m_r2.to_expr(),
        base: Some(half_sq),
        ideal_terms: vec![(Expr::int(3 * e2_sign), e2_step), (Expr::int(-1), r_eq)],
    });
    let s_nn = builder.prove_nonneg(&s_poly.to_expr())?;
    let s_p_r_pos = builder.push_step(L0Rule::AddNonNeg(s_nn, r_pos));
    let s_ge_r = builder.push_step(L0Rule::DivPosFactor {
        product_step: s2_m_r2_s,
        pos_factor_step: s_p_r_pos,
        quotient: s_m_r.to_expr(),
    });

    // 2. `2 - r > 0`
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(1))));
    let two_m_r = Poly::constant(BigRational::from_integer(BigInt::from(2)))
        .sub(&pr, limits)
        .ok()?;
    let two_p_r = Poly::constant(BigRational::from_integer(BigInt::from(2)))
        .add(&pr, limits)
        .ok()?;
    let two_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
    let two_p_r_pos = builder.push_step(L0Rule::AddNonNeg(two_pos, r_pos));
    let four_m_r2_s = builder.push_step(L0Rule::PolyIdentity {
        target: two_p_r.mul(&two_m_r, limits).ok()?.to_expr(),
        base: Some(one_pos),
        ideal_terms: vec![(Expr::int(-1), r_eq)],
    });
    let two_gt_r = builder.push_step(L0Rule::DivPosFactor {
        product_step: four_m_r2_s,
        pos_factor_step: two_p_r_pos,
        quotient: two_m_r.to_expr(),
    });

    // 3. `1 - 3*r*p >= 0` from `(ab+bc+ca)^3 - 27*(abc)^2 >= 0`!
    let ab = p0.mul(&p1, limits).ok()?;
    let bc = p1.mul(&p2, limits).ok()?;
    let ca = p2.mul(&p0, limits).ok()?;
    let ab_nn = builder.prove_nonneg(&ab.to_expr())?;
    let bc_nn = builder.prove_nonneg(&bc.to_expr())?;
    let ca_nn = builder.prove_nonneg(&ca.to_expr())?;
    let e2_p = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let e2_nn1 = builder.push_step(L0Rule::AddNonNeg(ab_nn, bc_nn));
    let e2_nn = builder.push_step(L0Rule::AddNonNeg(e2_nn1, ca_nn));
    let sq_e1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq_e2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq_e3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_e12 = builder.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
    let sq_e_all = builder.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
    let half_e2 = builder.push_step(L0Rule::MulNonNeg(half, e2_nn));
    let am1 = builder.push_step(L0Rule::MulNonNeg(half_e2, sq_e_all));
    let three_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
    let w1 = builder.push_step(L0Rule::MulNonNeg(ab_nn, sq_e2));
    let w2 = builder.push_step(L0Rule::MulNonNeg(bc_nn, sq_e3));
    let w3 = builder.push_step(L0Rule::MulNonNeg(ca_nn, sq_e1));
    let w12 = builder.push_step(L0Rule::AddNonNeg(w1, w2));
    let w123 = builder.push_step(L0Rule::AddNonNeg(w12, w3));
    let am2 = builder.push_step(L0Rule::MulNonNeg(three_c, w123));
    let am_e2 = builder.push_step(L0Rule::AddNonNeg(am1, am2));
    // `1 - 9*r^2*p^2 = (e2^3 - 27*p^2) - (e2 - 1)*(e2^2 + e2 + 1) - 9*p^2*(r^2 - 3)`!
    let three_r_p = pr
        .mul(&p_poly, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(3)));
    let one_m_3rp = Poly::one().sub(&three_r_p, limits).ok()?;
    let one_p_3rp = Poly::one().add(&three_r_p, limits).ok()?;
    let e2_geom = e2_p
        .pow(2, limits)
        .ok()?
        .add(&e2_p, limits)
        .ok()?
        .add(&Poly::one(), limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
    let neg9_p2 = p_poly
        .pow(2, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(-9)));
    let prod_1_3rp = builder.push_step(L0Rule::PolyIdentity {
        target: one_p_3rp.mul(&one_m_3rp, limits).ok()?.to_expr(),
        base: Some(am_e2),
        ideal_terms: vec![(e2_geom.to_expr(), e2_step), (neg9_p2.to_expr(), r_eq)],
    });
    let three_rp_nn = builder.prove_nonneg(&three_r_p.to_expr())?;
    let one_p_3rp_pos = builder.push_step(L0Rule::AddNonNeg(one_pos, three_rp_nn));
    let one_ge_3rp = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_1_3rp,
        pos_factor_step: one_p_3rp_pos,
        quotient: one_m_3rp.to_expr(),
    });

    // Core nonneg base: `base_core = (2 - r)*(s - r) + (1 - 3*r*p) >= 0`!
    let term_a = builder.push_step(L0Rule::MulNonNeg(two_gt_r, s_ge_r));
    let base_core = builder.push_step(L0Rule::AddNonNeg(term_a, one_ge_3rp));
    let base_core_p = two_m_r
        .mul(&s_m_r, limits)
        .ok()?
        .add(&one_m_3rp, limits)
        .ok()?;

    // Prove `r - 1 > 0` from `r^2 - 1 = 2 > 0` via `DivPosFactor` on `r + 1 > 0` (matches rationalized
    // denominators `(9 - 3*sqrt(3))/2` and `(3 - sqrt(3))/2` produced by `bound_rel.rs`!).
    let r_p_1 = pr.add(&Poly::one(), limits).ok()?;
    let r_m_1 = pr.sub(&Poly::one(), limits).ok()?;
    let rp1_pos = builder.prove_pos(&r_p_1.to_expr())?;
    let r2_m_1_s = builder.push_step(L0Rule::PolyIdentity {
        target: r_p_1.mul(&r_m_1, limits).ok()?.to_expr(),
        base: Some(two_pos),
        ideal_terms: vec![(Expr::int(1), r_eq)],
    });
    let r_gt_1 = builder.push_step(L0Rule::DivPosFactor {
        product_step: r2_m_1_s,
        pos_factor_step: rp1_pos,
        quotient: r_m_1.to_expr(),
    });

    // Check Pattern 1 (`sum 1/(1+a) >= 3*r/(r+1)`): `goal_target == base_core_p` mod `(e2 - 1, r^2 - 3)`.
    // Check Pattern 2 (`sum a^2/(1+a) >= r/(r+1)`): `goal_target == base_core_p + (r+1)*(1+a)(1+b)(1+c)*(s - r)` mod `(e2 - 1, r^2 - 3)`.
    // Also check `(r - 1) * Pattern 1/2` for rationalized-denominator bounds (`(9 - 3*r)/2`, `(3 - r)/2`)!
    let prod_1p = Poly::one()
        .add(&p0, limits)
        .ok()?
        .mul(&Poly::one().add(&p1, limits).ok()?, limits)
        .ok()?
        .mul(&Poly::one().add(&p2, limits).ok()?, limits)
        .ok()?;
    let extra_p = r_p_1.mul(&prod_1p, limits).ok()?.mul(&s_m_r, limits).ok()?;
    let pat2_p = base_core_p.add(&extra_p, limits).ok()?;
    let pat2_s = {
        let p1_pos = builder.prove_pos(&prod_1p.to_expr())?;
        let fac = builder.push_step(L0Rule::MulPos(rp1_pos, p1_pos));
        let ex_s = builder.push_step(L0Rule::MulNonNeg(fac, s_ge_r));
        builder.push_step(L0Rule::AddNonNeg(base_core, ex_s))
    };
    let pat1_rat_p = r_m_1.mul(&base_core_p, limits).ok()?;
    let pat1_rat_s = builder.push_step(L0Rule::MulNonNeg(r_gt_1, base_core));
    let pat2_rat_p = r_m_1.mul(&pat2_p, limits).ok()?;
    let pat2_rat_s = builder.push_step(L0Rule::MulNonNeg(r_gt_1, pat2_s));

    let candidates = [
        (base_core_p.clone(), base_core),
        (pat2_p, pat2_s),
        (pat1_rat_p, pat1_rat_s),
        (pat2_rat_p, pat2_rat_s),
    ];

    for (cand_p, cand_step) in candidates {
        // Check `goal_target - cand_p` modulo `e2 = 1` and `r^2 = 3`!
        let gap = goal_target.sub(&cand_p, limits).ok()?;
        let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
        // Reduce `r^2 - 3` first:
        let (q_r, rem1) = div_rem_by_r_sq_rad(
            &gap,
            &pr.pow(2, limits)
                .ok()?
                .sub(
                    &Poly::constant(BigRational::from_integer(BigInt::from(3))),
                    limits,
                )
                .ok()?,
            "__r3",
            limits,
        )?;
        if !q_r.is_zero() {
            ideal_terms.push((q_r.to_expr(), r_eq));
        }
        // Check if `rem1` is a multiple of `e2_target` (`(c0 + c1*r) * e2_target`!):
        if !rem1.is_zero() {
            // Evaluate `rem1` with `ab -> 1 - bc - ca` by checking linear combinations `(k0 + k1*r) * e2_target`
            // from the coefficient of `a*b` and `a*b*__r3`!
            let ab_mon = expr::Monomial::from_powers(
                [(v0.clone(), 1), (v1.clone(), 1)].into_iter().collect(),
            );
            let abr_mon = expr::Monomial::from_powers(
                [(v0.clone(), 1), (v1.clone(), 1), ("__r3".to_string(), 1)]
                    .into_iter()
                    .collect(),
            );
            let k0 = rem1
                .terms()
                .get(&ab_mon)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let k1 = rem1
                .terms()
                .get(&abr_mon)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let q_e2 = Poly::constant(k0).add(&pr.scale(&k1), limits).ok()?;
            let rem2 = rem1.sub(&q_e2.mul(&e2_target, limits).ok()?, limits).ok()?;
            if !rem2.is_zero() {
                continue;
            }
            ideal_terms.push((
                q_e2.scale(&BigRational::from_integer(BigInt::from(e2_sign)))
                    .to_expr(),
                e2_step,
            ));
        }
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(cand_step),
            ideal_terms,
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Strict AM-GM for `sqrt(a/(b+c)) + sqrt(b/(c+a)) + sqrt(c/(a+b)) > 2` (and `>= 2`):
/// Proves `(a+b+c)*r_i - 2*a >= 0` (with exact strict-sum residual `a*(b+c-a)^2 + ... > 0`).
pub fn prove_sqrt_ratio_strict_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3
        || !matches!(
            problem.goal.op,
            RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le
        )
    {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Gt | RelOp::Ge
            if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() =>
        {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Lt | RelOp::Le
            if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() =>
        {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::from_integer(BigInt::from(2)))
    {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let pv = [Poly::var(v0), Poly::var(v1), Poly::var(v2)];
    let mut matched_rads: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut found = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let jk = pv[j].add(&pv[k], limits).ok()?;
            if rn == pv[i] && rd == jk && matched_rads[i].is_none() {
                matched_rads[i] = Some(args[0].clone());
                found = true;
                break;
            }
        }
        if !found {
            return None;
        }
    }
    let rads = [
        matched_rads[0].clone()?,
        matched_rads[1].clone()?,
        matched_rads[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    for rad in &rads {
        if !builder.guard_all_denominators(rad) {
            return None;
        }
    }

    // Lift `r_i = sqrt(v_i / (v_j + v_k))` (`r_i > 0`, `(v_j + v_k)*r_i^2 - v_i = 0`).
    let mut r_vars = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let vp = builder.prove_pos(&pv[i].to_expr())?;
        let rv = format!("__srr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: vp,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let re = builder.push_step(L0Rule::RadicalEq(lidx));
        let r_poly = Poly::var(&rv);
        builder.pos_steps.insert(r_poly.clone(), rp);
        builder.nonneg_steps.insert(r_poly.clone(), rp);
        r_vars.push(r_poly);
        r_pos.push(rp);
        r_eqs.push(re);
    }

    let s_poly = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s_pos = builder.prove_pos(&s_poly.to_expr())?;
    let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));

    // For each `i`, compute `D_i = (v_j + v_k) * (S*r_i + 2*v_i) > 0` and
    // `N_i = D_i * (S*r_i - 2*v_i) = v_i * (v_j + v_k - v_i)^2 + S^2 * ((v_j+v_k)*r_i^2 - v_i)`.
    // Notice `D_i = 2*v_i*(v_j+v_k) + S*(v_j+v_k)*r_i` where `S*(v_j+v_k)*r_i > 0`!
    // Summing `N_i * prod_{m!=i} D_m`:
    // Every `D_m = 2*v_m*(v_a+v_b) + S*(v_a+v_b)*r_m`, so `N_0*D_1*D_2 + N_1*D_2*D_0 + N_2*D_0*D_1`
    // splits cleanly into:
    //   - Strictly positive pure-variable core `4*a*b*c * sum_{cyc} (b+c)*(c+a)*(b+c-a)^2`?
    //   Wait: even simpler! `D_i >= 2*v_i*(v_j+v_k)` is NOT needed —
    //   Just prove `sum_i (v_i*(v_j+v_k-v_i)^2 * prod_{m!=i} D_m) > 0` directly by keeping the
    //   strictly positive `r_i`-free core `4*a*b*c * sum_{cyc} (a+b)*(c+a)*(b+c-a)^2`?
    //   NO! Even SIMPLER: in `(b+c-a)^2`, split into `D_i = C_i + E_i` where `C_i = 2*v_i*(v_j+v_k) > 0`
    //   and `E_i = S*(v_j+v_k)*r_i > 0`, OR notice:
    //   `sum_{i=0}^2 (v_j+v_k-v_i)^2 = 3*(a^2+b^2+c^2) - 2*(ab+bc+ca) = (a-b)^2+(b-c)^2+(c-a)^2 + a^2+b^2+c^2 > 0`!
    //   And `prod_{m!=i} D_m = (C_{i+1} + E_{i+1})*(C_{i+2} + E_{i+2}) >= C_{i+1}*C_{i+2}`!
    //   For `i = 0`: `v_0 * C_1 * C_2 = 4*a*b*c*(c+a)*(a+b) >= 4*a*b*c * a^2`? Better:
    //   `sum_{cyc} 4*a*b*c*(c+a)*(a+b)*(b+c-a)^2 = 4*a*b*c * [ (ab+bc+ca)*sum(b+c-a)^2 + sum a^2*(b+c-a)^2 ]`!
    //   LOOK AT THAT FIRST TERM: `4*a*b*c*(ab+bc+ca) * ((a-b)^2 + (b-c)^2 + (c-a)^2 + a^2 + b^2 + c^2) > 0`!!
    //   Check: `(c+a)*(a+b) = (ab+bc+ca) + a^2`!!
    //   SO `sum_{cyc} (c+a)*(a+b)*(b+c-a)^2 = (ab+bc+ca)*sum(b+c-a)^2 + sum a^2*(b+c-a)^2`!!
    //   EVERY SINGLE TERM IS MANIFESTLY `>= 0` AND THE FIRST TERM IS STRICTLY `> 0`!!
    let mut d_polys = Vec::with_capacity(3);
    let mut d_pos_steps = Vec::with_capacity(3);
    let mut c_polys = Vec::with_capacity(3);
    let mut e_polys = Vec::with_capacity(3);
    let mut c_pos_steps = Vec::with_capacity(3);
    let mut e_pos_steps = Vec::with_capacity(3);
    let mut sq_steps = Vec::with_capacity(3);
    let mut sq_polys = Vec::with_capacity(3);
    let mut v_pos_steps = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let vi_pos = builder.prove_pos(&pv[i].to_expr())?;
        v_pos_steps.push(vi_pos);
        let jk = pv[j].add(&pv[k], limits).ok()?;
        let jk_pos = builder.prove_pos(&jk.to_expr())?;
        let c_p = pv[i]
            .mul(&jk, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(2)));
        let c_p_s1 = builder.push_step(L0Rule::MulPos(two_c, vi_pos));
        let c_p_s = builder.push_step(L0Rule::MulPos(c_p_s1, jk_pos));
        let e_p = s_poly.mul(&jk, limits).ok()?.mul(&r_vars[i], limits).ok()?;
        let e_p_s1 = builder.push_step(L0Rule::MulPos(s_pos, jk_pos));
        let e_p_s = builder.push_step(L0Rule::MulPos(e_p_s1, r_pos[i]));
        let d_p = c_p.add(&e_p, limits).ok()?;
        let d_p_s = builder.push_step(L0Rule::AddNonNeg(c_p_s, e_p_s));
        let lin = jk.sub(&pv[i], limits).ok()?;
        let sq_s = builder.push_step(L0Rule::SquareNonNeg(lin.to_expr()));
        sq_steps.push(sq_s);
        sq_polys.push(lin.pow(2, limits).ok()?);
        c_polys.push(c_p);
        e_polys.push(e_p);
        c_pos_steps.push(c_p_s);
        e_pos_steps.push(e_p_s);
        d_polys.push(d_p);
        d_pos_steps.push(d_p_s);
    }

    // Strictly positive core: `4*a*b*c*(ab+bc+ca) * ((a-b)^2+(b-c)^2+(c-a)^2 + a^2+b^2+c^2) > 0`!
    let ab_bc_ca = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let four_abc = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(4)));
    let four_abc_pos = builder.prove_pos(&four_abc.to_expr())?;
    let e2_pos = builder.prove_pos(&ab_bc_ca.to_expr())?;
    let a2_b2_c2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let a2_pos = builder.prove_pos(&a2_b2_c2.to_expr())?;
    let d01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let d12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let d20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let d012 = builder.push_step(L0Rule::AddNonNeg(d01, d12));
    let d_all = builder.push_step(L0Rule::AddNonNeg(d012, d20));
    let sum_sq_pos = builder.push_step(L0Rule::AddNonNeg(d_all, a2_pos));
    let fac_core_pos = builder.push_step(L0Rule::MulPos(four_abc_pos, e2_pos));
    let strict_core = builder.push_step(L0Rule::MulPos(fac_core_pos, sum_sq_pos));

    // Remaining nonneg terms:
    // 1. `4*a*b*c * sum_i v_i^2 * (v_j+v_k-v_i)^2 >= 0`
    // 2. `sum_i v_i * (v_j+v_k-v_i)^2 * (C_j*E_k + E_j*C_k + E_j*E_k) >= 0`
    let mut acc = strict_core;
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let vi2_pos = builder.push_step(L0Rule::MulPos(v_pos_steps[i], v_pos_steps[i]));
        let c1 = builder.push_step(L0Rule::MulPos(four_abc_pos, vi2_pos));
        let t_sq = builder.push_step(L0Rule::MulNonNeg(c1, sq_steps[i]));
        acc = builder.push_step(L0Rule::AddNonNeg(acc, t_sq));

        let ce = builder.push_step(L0Rule::MulPos(c_pos_steps[j], e_pos_steps[k]));
        let ec = builder.push_step(L0Rule::MulPos(e_pos_steps[j], c_pos_steps[k]));
        let ee = builder.push_step(L0Rule::MulPos(e_pos_steps[j], e_pos_steps[k]));
        let cee = builder.push_step(L0Rule::AddNonNeg(ce, ec));
        let rem_d = builder.push_step(L0Rule::AddNonNeg(cee, ee));
        let vi_rem = builder.push_step(L0Rule::MulPos(v_pos_steps[i], rem_d));
        let t_rem = builder.push_step(L0Rule::MulNonNeg(vi_rem, sq_steps[i]));
        acc = builder.push_step(L0Rule::AddNonNeg(acc, t_rem));
    }

    // Now `acc` proves `sum_i v_i*(v_j+v_k-v_i)^2 * prod_{m!=i} D_m > 0`!
    // Add ideal terms `S^2 * prod_{m!=i} D_m * ((v_j+v_k)*r_i^2 - v_i)` to obtain
    // `D_0*D_1*D_2 * S * (r_0 + r_1 + r_2 - 2) > 0`!
    let s2 = s_poly.pow(2, limits).ok()?;
    let d01_p = d_polys[0].mul(&d_polys[1], limits).ok()?;
    let d12_p = d_polys[1].mul(&d_polys[2], limits).ok()?;
    let d20_p = d_polys[2].mul(&d_polys[0], limits).ok()?;
    let d_all_p = d01_p.mul(&d_polys[2], limits).ok()?;
    let d01_s = builder.push_step(L0Rule::MulPos(d_pos_steps[0], d_pos_steps[1]));
    let d_all_s = builder.push_step(L0Rule::MulPos(d01_s, d_pos_steps[2]));
    let full_pos = builder.push_step(L0Rule::MulPos(d_all_s, s_pos));
    let full_p = d_all_p.mul(&s_poly, limits).ok()?;

    let goal_diff = r_vars[0]
        .add(&r_vars[1], limits)
        .ok()?
        .add(&r_vars[2], limits)
        .ok()?
        .sub(
            &Poly::constant(BigRational::from_integer(BigInt::from(2))),
            limits,
        )
        .ok()?;
    let lifted = full_p.mul(&goal_diff, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted.to_expr(),
        base: Some(acc),
        ideal_terms: vec![
            (s2.mul(&d12_p, limits).ok()?.to_expr(), r_eqs[0]),
            (s2.mul(&d20_p, limits).ok()?.to_expr(), r_eqs[1]),
            (s2.mul(&d01_p, limits).ok()?.to_expr(), r_eqs[2]),
        ],
    });
    let div_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: full_pos,
        quotient: goal_diff.to_expr(),
    });
    let concl = if matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        builder.push_step(L0Rule::WeakenGtToGe(div_s))
    } else {
        div_s
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Exact division by `r_var^deg - rhs_p` (monic in `r_var^deg`).
fn div_rem_by_monic_r_pow(
    poly: &Poly,
    eq_p: &Poly,
    r_var: &str,
    deg: u32,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let mut rem = poly.clone();
    let mut quot = Poly::zero();
    for _ in 0..16 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if e >= deg {
                let mut np = m.powers().clone();
                if e == deg {
                    np.remove(r_var);
                } else {
                    np.insert(r_var.to_string(), e - deg);
                }
                let mut term = Poly::constant(c.clone());
                for (v, &pe) in &np {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        quot = quot.add(&step_q, limits).ok()?;
        rem = rem.sub(&step_q.mul(eq_p, limits).ok()?, limits).ok()?;
    }
    Some((quot, rem))
}

/// Pure-L0 Carleman Mixed-Root Inequality Engine:
/// Proves `(a + sqrt(a*b) + (a*b*c)^(1/3)) / 3 <= (a * ((a+b)/2) * ((a+b+c)/3))^(1/3)` (`a, b, c > 0`)
/// using the exact degree-8 3-term SOS identity with parameter `t = (r_1 + 3*a) / (2*r_1)` and cubic
/// `NonNegSquareDiff` ($k = 3$).
pub fn prove_carleman_mixed_root(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    if !problem.goal.lhs.has_radicals() || !problem.goal.rhs.has_radicals() {
        return None;
    }

    let (small_side, big_side) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Match `big_side = (rad_big)^(1/3)` where `6 * rad_big == a*(a+b)*(a+b+c)` for some permutation of variables!
    let Expr::Pow(big_base, big_exp) = big_side else {
        return None;
    };
    if big_exp
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::new(BigInt::from(1), BigInt::from(3)))
    {
        return None;
    }
    if big_base.has_radicals() {
        return None;
    }
    let (bn, bd) = Poly::rational_from_expr(big_base, limits).ok()?;
    // Check all 6 permutations of `(v0, v1, v2)` as `(a, b, c)`:
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut matched_vars: Option<(String, String, String)> = None;
    for perm in perms {
        let va = &problem.variables[perm[0]];
        let vb = &problem.variables[perm[1]];
        let vc = &problem.variables[perm[2]];
        let pa = Poly::var(va);
        let pb = Poly::var(vb);
        let pc = Poly::var(vc);
        let prod_abc = pa
            .mul(&pa.add(&pb, limits).ok()?, limits)
            .ok()?
            .mul(&pa.add(&pb, limits).ok()?.add(&pc, limits).ok()?, limits)
            .ok()?;
        let six_bn = bn.scale(&BigRational::from_integer(BigInt::from(6)));
        if six_bn == prod_abc.mul(&bd, limits).ok()? {
            matched_vars = Some((va.clone(), vb.clone(), vc.clone()));
            break;
        }
    }
    let (va, vb, vc) = matched_vars?;
    let pa = Poly::var(&va);
    let pb = Poly::var(&vb);
    let pc = Poly::var(&vc);
    let ab_p = pa.mul(&pb, limits).ok()?;
    let abc_p = ab_p.mul(&pc, limits).ok()?;

    // Collect `sqrt(...)` and `(...)^(1/3)` radicands on `small_side`.
    let sq_rads = small_side.sqrt_radicands();
    if sq_rads.len() != 1 {
        return None;
    }
    let sq_rad = &sq_rads[0];
    if Poly::from_expr(sq_rad, limits).ok()? != ab_p {
        return None;
    }
    // Find the unique `(...)^(1/3)` radicand on `small_side`:
    fn find_cbrt_rads(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Pow(base, exp)
                if exp.eval_rational(&std::collections::BTreeMap::new()).ok()
                    == Some(BigRational::new(BigInt::from(1), BigInt::from(3))) =>
            {
                if !out.contains(base.as_ref()) {
                    out.push(base.as_ref().clone());
                }
            }
            Expr::Add(x, y) | Expr::Sub(x, y) | Expr::Mul(x, y) | Expr::Div(x, y) => {
                find_cbrt_rads(x, out);
                find_cbrt_rads(y, out);
            }
            Expr::Neg(x) => find_cbrt_rads(x, out),
            Expr::Call(_, args) => {
                for a in args {
                    find_cbrt_rads(a, out);
                }
            }
            _ => {}
        }
    }
    let mut cb_rads = Vec::new();
    find_cbrt_rads(small_side, &mut cb_rads);
    if cb_rads.len() != 1 {
        return None;
    }
    let cb_rad = &cb_rads[0];
    if Poly::from_expr(cb_rad, limits).ok()? != abc_p {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let ab_pos = builder.prove_pos(&ab_p.to_expr())?;
    let abc_pos = builder.prove_pos(&abc_p.to_expr())?;
    let bn_pos = builder.prove_pos(&bn.to_expr())?;
    if !builder.guard_all_denominators(big_base) {
        return None;
    }

    // Lift `r1 = sqrt(a*b)`, `r2 = (a*b*c)^(1/3)`, `r3 = (big_base)^(1/3)`.
    let l1 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr1".into(),
        radicand: sq_rad.clone(),
        nonneg_step: ab_pos,
        degree: 2,
    });
    let r1_pos = builder.push_step(L0Rule::RadicalNonNeg(l1));
    let r1_eq = builder.push_step(L0Rule::RadicalEq(l1));

    let l2 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr2".into(),
        radicand: cb_rad.clone(),
        nonneg_step: abc_pos,
        degree: 3,
    });
    let r2_pos = builder.push_step(L0Rule::RadicalNonNeg(l2));
    let r2_eq = builder.push_step(L0Rule::RadicalEq(l2));

    let l3 = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__cr3".into(),
        radicand: big_base.as_ref().clone(),
        nonneg_step: bn_pos,
        degree: 3,
    });
    let r3_pos = builder.push_step(L0Rule::RadicalNonNeg(l3));
    let r3_eq = builder.push_step(L0Rule::RadicalEq(l3));

    let pr1 = Poly::var("__cr1");
    let pr2 = Poly::var("__cr2");
    let pr3 = Poly::var("__cr3");
    builder.pos_steps.insert(pr1.clone(), r1_pos);
    builder.nonneg_steps.insert(pr1.clone(), r1_pos);
    builder.pos_steps.insert(pr2.clone(), r2_pos);
    builder.nonneg_steps.insert(pr2.clone(), r2_pos);
    builder.pos_steps.insert(pr3.clone(), r3_pos);
    builder.nonneg_steps.insert(pr3.clone(), r3_pos);

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if gl.has_radicals() || gr.has_radicals() {
        return None;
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
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };

    // Build exact 3-term degree-8 SOS: `T1 + T2 + T3 >= 0`!
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let three_a = pa.scale(&c_int(3));
    let r1_p_3a = pr1.add(&three_a, limits).ok()?;
    let r1_m_a = pr1.sub(&pa, limits).ok()?;
    let a_p_r1 = pa.add(&pr1, limits).ok()?;
    let h_lin = pr1
        .mul(&a_p_r1, limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&pr2.mul(&r1_p_3a, limits).ok()?, limits)
        .ok()?;
    let h_pos_p = pr2
        .mul(&pr1.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(5))
        .add(
            &pa.mul(&pr2, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(18)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr2, limits)
                .ok()?
                .scale(&c_int(9)),
            limits,
        )
        .ok()?
        .add(&pr1.pow(3, limits).ok()?.scale(&c_int(8)), limits)
        .ok()?
        .add(
            &pa.mul(&pr1.pow(2, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(20)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(12)),
            limits,
        )
        .ok()?;
    let a_pos = builder.prove_pos(&pa.to_expr())?;
    let sq_h = builder.push_step(L0Rule::SquareNonNeg(h_lin.to_expr()));
    let h_pos_s = builder.prove_pos(&h_pos_p.to_expr())?;
    let t1_a = builder.push_step(L0Rule::MulNonNeg(a_pos, sq_h));
    let t1_s = builder.push_step(L0Rule::MulNonNeg(t1_a, h_pos_s));
    let t1_p = pa
        .mul(&h_lin.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&h_pos_p, limits)
        .ok()?;

    let sq_r1a = builder.push_step(L0Rule::SquareNonNeg(r1_m_a.to_expr()));
    let sq_r13a = builder.push_step(L0Rule::SquareNonNeg(r1_p_3a.to_expr()));
    let t2_fac_p = pa
        .mul(&pr2.pow(3, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(9));
    let t2_fac_s = builder.prove_pos(&t2_fac_p.to_expr())?;
    let t2_sq = builder.push_step(L0Rule::MulNonNeg(sq_r1a, sq_r13a));
    let t2_s = builder.push_step(L0Rule::MulNonNeg(t2_fac_s, t2_sq));
    let t2_p = t2_fac_p
        .mul(&r1_m_a.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&r1_p_3a.pow(2, limits).ok()?, limits)
        .ok()?;

    let q4_p = pr1
        .pow(4, limits)
        .ok()?
        .add(
            &pa.mul(&pr1.pow(3, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(6)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(2, limits)
                .ok()?
                .mul(&pr1.pow(2, limits).ok()?, limits)
                .ok()?
                .scale(&c_int(12)),
            limits,
        )
        .ok()?
        .add(
            &pa.pow(3, limits)
                .ok()?
                .mul(&pr1, limits)
                .ok()?
                .scale(&c_int(10)),
            limits,
        )
        .ok()?
        .add(&pa.pow(4, limits).ok()?.scale(&c_int(7)), limits)
        .ok()?;
    let t3_fac_p = pr1
        .pow(2, limits)
        .ok()?
        .mul(&q4_p, limits)
        .ok()?
        .scale(&c_int(18));
    let t3_fac_s = builder.prove_pos(&t3_fac_p.to_expr())?;
    let t3_s = builder.push_step(L0Rule::MulNonNeg(t3_fac_s, sq_r1a));
    let t3_p = t3_fac_p.mul(&r1_m_a.pow(2, limits).ok()?, limits).ok()?;

    let sum12 = builder.push_step(L0Rule::AddNonNeg(t1_s, t2_s));
    let base_sum = builder.push_step(L0Rule::AddNonNeg(sum12, t3_s));
    let base_p = t1_p.add(&t2_p, limits).ok()?.add(&t3_p, limits).ok()?;

    let prod_abc = pa
        .mul(&pa.add(&pb, limits).ok()?, limits)
        .ok()?
        .mul(&pa.add(&pb, limits).ok()?.add(&pc, limits).ok()?, limits)
        .ok()?;
    let sum_lhs = pa.add(&pr1, limits).ok()?.add(&pr2, limits).ok()?;
    let core_diff = prod_abc
        .scale(&c_int(9))
        .sub(&sum_lhs.pow(3, limits).ok()?.scale(&c_int(2)), limits)
        .ok()?;
    let mul_p = pa
        .pow(2, limits)
        .ok()?
        .mul(&pb, limits)
        .ok()?
        .mul(&r1_p_3a.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let mul_pos = builder.prove_pos(&mul_p.to_expr())?;
    let lhs_full = mul_p.mul(&core_diff, limits).ok()?;

    let gap = lhs_full.sub(&base_p, limits).ok()?;
    let r2_eq_p = pr2.pow(3, limits).ok()?.sub(&abc_p, limits).ok()?;
    let r1_eq_p = pr1.pow(2, limits).ok()?.sub(&ab_p, limits).ok()?;
    let (q2, rem1) = div_rem_by_monic_r_pow(&gap, &r2_eq_p, "__cr2", 3, limits)?;
    let (q1, rem2) = div_rem_by_monic_r_pow(&rem1, &r1_eq_p, "__cr1", 2, limits)?;
    if !rem2.is_zero() {
        return None;
    }

    let mut ideal_terms = Vec::new();
    if !q2.is_zero() {
        ideal_terms.push((q2.to_expr(), r2_eq));
    }
    if !q1.is_zero() {
        ideal_terms.push((q1.to_expr(), r1_eq));
    }
    let scaled_core_s = builder.push_step(L0Rule::PolyIdentity {
        target: lhs_full.to_expr(),
        base: Some(base_sum),
        ideal_terms,
    });
    let core_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: scaled_core_s,
        pos_factor_step: mul_pos,
        quotient: core_diff.to_expr(),
    });

    // Replace `9*prod_abc` with `54*r3^3` via `bd*r3^3 - bn = 0` (`6*bn = prod_abc * bd`)!
    // `bd * (54*r3^3 - 2*sum_lhs^3) = bd * core_diff + 54 * (bd*r3^3 - bn)`!
    let bd_pos = builder.prove_pos(&bd.to_expr())?;
    let bd_core = builder.push_step(L0Rule::MulNonNeg(bd_pos, core_s));
    let three_r3 = pr3.scale(&c_int(3));
    let cube_diff = three_r3
        .pow(3, limits)
        .ok()?
        .sub(&sum_lhs.pow(3, limits).ok()?, limits)
        .ok()?;
    let two_bd = bd.scale(&c_int(2));
    let two_bd_pos = builder.prove_pos(&two_bd.to_expr())?;
    let bd_cube_s = builder.push_step(L0Rule::PolyIdentity {
        target: two_bd.mul(&cube_diff, limits).ok()?.to_expr(),
        base: Some(bd_core),
        ideal_terms: vec![(Expr::int(54), r3_eq)],
    });
    let cube_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: bd_cube_s,
        pos_factor_step: two_bd_pos,
        quotient: cube_diff.to_expr(),
    });

    let three_r3_pos = builder.prove_pos(&three_r3.to_expr())?;
    let sum_lhs_pos = builder.prove_pos(&sum_lhs.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: three_r3_pos,
        rhs_nonneg: sum_lhs_pos,
        sq_diff: cube_s,
    });

    let concl = if three_r3.sub(&sum_lhs, limits).ok()? == goal_target {
        lin_s
    } else {
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(lin_s),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-Var Cubic-Mean Upper Bound (`sum 1/a_i = 4 |- sum ((a_i^3+a_{i+1}^3)/2)^(1/3) <= 2*(a+b+c+d) - 4`):
/// 1. Proves `((x^3+y^3)/2)^(1/3) <= (x^2+y^2)/(x+y)` via exact `(x-y)^4*(x^2+xy+y^2) >= 0` + cubic `NonNegSquareDiff`.
/// 2. Proves `sum 2*xy/(x+y) >= 4` under `sum 1/x = 4` via exact 4-term Cauchy-Schwarz `(sum P_i/S_i)*(sum S_i/P_i) >= 16`.
pub fn prove_cbrt_avg_upper_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 4 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (rad_side, rhs_side) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let e3 = pv[1]
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?
        .add(
            &pv[2].mul(&pv[3], limits).ok()?.mul(&pv[0], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[3].mul(&pv[0], limits).ok()?.mul(&pv[1], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?,
            limits,
        )
        .ok()?;
    let abcd = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?;
    let recip4_target = e3.sub(&abcd.scale(&c_int(4)), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, _) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if n == recip4_target {
                Some((idx, 1i64))
            } else if n == recip4_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (rn, rd) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rd != Poly::one() {
        return None;
    }
    let exp_rhs = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&Poly::constant(c_int(4)), limits)
        .ok()?;
    if rn != exp_rhs {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(rad_side, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let mut matched: Vec<(Expr, usize, usize)> = Vec::with_capacity(4);
    for t in &terms {
        let Expr::Pow(base, exp) = t else {
            return None;
        };
        if exp.eval_rational(&std::collections::BTreeMap::new()).ok()
            != Some(BigRational::new(BigInt::from(1), BigInt::from(3)))
        {
            return None;
        }
        let (bn, bd) = Poly::rational_from_expr(base, limits).ok()?;
        let mut found = None;
        for i in 0..4 {
            let j = (i + 1) % 4;
            let x3y3 = pv[i]
                .pow(3, limits)
                .ok()?
                .add(&pv[j].pow(3, limits).ok()?, limits)
                .ok()?;
            if bn.scale(&c_int(2)) == x3y3.mul(&bd, limits).ok()? {
                found = Some((base.as_ref().clone(), i, j));
                break;
            }
        }
        matched.push(found?);
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    let mut r_polys = Vec::with_capacity(4);
    let mut s_polys = Vec::with_capacity(4);
    let mut s_pos_steps = Vec::with_capacity(4);
    let mut p_polys = Vec::with_capacity(4);
    let mut local_steps = Vec::with_capacity(4);
    for (k, (rad_base, xi, yi)) in matched.iter().enumerate() {
        let (bn, bd) = Poly::rational_from_expr(rad_base, limits).ok()?;
        let bn_pos = builder.prove_pos(&bn.to_expr())?;
        if !builder.guard_all_denominators(rad_base) {
            return None;
        }
        let rv = format!("__cbrt{k}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_base.clone(),
            nonneg_step: bn_pos,
            degree: 3,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = builder.push_step(L0Rule::RadicalEq(li));
        let pr = Poly::var(&rv);
        builder.pos_steps.insert(pr.clone(), r_pos);
        builder.nonneg_steps.insert(pr.clone(), r_pos);

        let px = &pv[*xi];
        let py = &pv[*yi];
        let xpy = px.add(py, limits).ok()?;
        let xmy = px.sub(py, limits).ok()?;
        let xy = px.mul(py, limits).ok()?;
        let x2_y2 = px
            .pow(2, limits)
            .ok()?
            .add(&py.pow(2, limits).ok()?, limits)
            .ok()?;
        let x2_xy_y2 = x2_y2.add(&xy, limits).ok()?;
        let xpy_pos = builder.prove_pos(&xpy.to_expr())?;
        let x2_y2_pos = builder.prove_pos(&x2_y2.to_expr())?;
        let x2_xy_y2_pos = builder.prove_pos(&x2_xy_y2.to_expr())?;

        let bd_pos = builder.prove_pos(&bd.to_expr())?;
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(xmy.pow(2, limits).ok()?.to_expr()));
        let t_a = builder.push_step(L0Rule::MulNonNeg(bd_pos, sq2));
        let t_b = builder.push_step(L0Rule::MulNonNeg(t_a, x2_xy_y2_pos));
        let xpy_r = xpy.mul(&pr, limits).ok()?;
        let cube_diff = x2_y2
            .pow(3, limits)
            .ok()?
            .sub(&xpy_r.pow(3, limits).ok()?, limits)
            .ok()?;
        let two_bd = bd.scale(&c_int(2));
        let two_bd_pos = builder.prove_pos(&two_bd.to_expr())?;
        let ideal_q = xpy.pow(3, limits).ok()?.scale(&c_int(-2));
        let prod_c = builder.push_step(L0Rule::PolyIdentity {
            target: two_bd.mul(&cube_diff, limits).ok()?.to_expr(),
            base: Some(t_b),
            ideal_terms: vec![(ideal_q.to_expr(), r_eq)],
        });
        let cube_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_c,
            pos_factor_step: two_bd_pos,
            quotient: cube_diff.to_expr(),
        });
        let xpy_r_pos = builder.push_step(L0Rule::MulPos(xpy_pos, r_pos));
        let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: x2_y2_pos,
            rhs_nonneg: xpy_r_pos,
            sq_diff: cube_s,
        });
        r_polys.push(pr);
        s_polys.push(xpy);
        s_pos_steps.push(xpy_pos);
        p_polys.push(xy);
        local_steps.push(lin_s);
    }

    let abcd2 = abcd.pow(2, limits).ok()?;
    let mut cs_acc: Option<usize> = None;
    for i in 0..4 {
        for j in (i + 1)..4 {
            let diff_ij = p_polys[i]
                .mul(&s_polys[j], limits)
                .ok()?
                .sub(&p_polys[j].mul(&s_polys[i], limits).ok()?, limits)
                .ok()?;
            let sq_ij = builder.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
            let pipj = p_polys[i].mul(&p_polys[j], limits).ok()?;
            let (m_num, _) = abcd2.terms().iter().next()?;
            let (m_den, _) = pipj.terms().iter().next()?;
            let mut q_mon = Poly::one();
            for (v, &en) in m_num.powers() {
                let ed = m_den.powers().get(v).copied().unwrap_or(0);
                if en < ed {
                    return None;
                }
                if en > ed {
                    q_mon = q_mon
                        .mul(&Poly::var(v).pow(en - ed, limits).ok()?, limits)
                        .ok()?;
                }
            }
            let mut w_step = builder.prove_pos(&q_mon.to_expr())?;
            for (k, &sk_pos) in s_pos_steps.iter().enumerate() {
                if k != i && k != j {
                    w_step = builder.push_step(L0Rule::MulPos(w_step, sk_pos));
                }
            }
            let term = builder.push_step(L0Rule::MulNonNeg(w_step, sq_ij));
            cs_acc = Some(match cs_acc {
                None => term,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
            });
        }
    }
    let cs_sum = cs_acc?;

    let mut prod_s_poly = Poly::one();
    let mut prod_s_pos = builder.push_step(L0Rule::ConstPos(c_int(1)));
    for i in 0..4 {
        prod_s_poly = prod_s_poly.mul(&s_polys[i], limits).ok()?;
        prod_s_pos = builder.push_step(L0Rule::MulPos(prod_s_pos, s_pos_steps[i]));
    }
    let mut sum_ps = Poly::zero();
    for (i, pi) in p_polys.iter().enumerate() {
        let mut t = pi.clone();
        for (k, sk) in s_polys.iter().enumerate() {
            if k != i {
                t = t.mul(sk, limits).ok()?;
            }
        }
        sum_ps = sum_ps.add(&t, limits).ok()?;
    }
    let titu_target = sum_ps
        .scale(&c_int(2))
        .sub(&prod_s_poly.scale(&c_int(4)), limits)
        .ok()?;
    let four_abcd2 = abcd2.scale(&c_int(4));
    let four_abcd2_pos = builder.prove_pos(&four_abcd2.to_expr())?;
    let ideal_titu = abcd.mul(&sum_ps, limits).ok()?.scale(&c_int(-2 * eq_sign));
    let titu_prod = builder.push_step(L0Rule::PolyIdentity {
        target: four_abcd2.mul(&titu_target, limits).ok()?.to_expr(),
        base: Some(cs_sum),
        ideal_terms: vec![(ideal_titu.to_expr(), eq_step)],
    });
    let titu_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: titu_prod,
        pos_factor_step: four_abcd2_pos,
        quotient: titu_target.to_expr(),
    });

    let mut total = titu_step;
    for (k, &ls) in local_steps.iter().enumerate() {
        let mut t = ls;
        for (j, &sj_pos) in s_pos_steps.iter().enumerate() {
            if j != k {
                t = builder.push_step(L0Rule::MulNonNeg(t, sj_pos));
            }
        }
        total = builder.push_step(L0Rule::AddNonNeg(total, t));
    }

    let sum_r = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?
        .add(&r_polys[3], limits)
        .ok()?;
    let goal_target = exp_rhs.sub(&sum_r, limits).ok()?;
    let lifted_goal = prod_s_poly.mul(&goal_target, limits).ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: lifted_goal.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_s_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Strict 2-Var Radical AM-GM (`a^2 + b^2 + 1 > a*sqrt(b^2+1) + b*sqrt(a^2+1)`).
pub fn prove_strict_2var_sqrt_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 2
        || !matches!(
            problem.goal.op,
            RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le
        )
    {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (big_side, small_side) = match problem.goal.op {
        RelOp::Gt | RelOp::Ge
            if !problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() =>
        {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Lt | RelOp::Le
            if !problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() =>
        {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let a2_1 = pa.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
    let b2_1 = pb.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
    let (bn, bd) = Poly::rational_from_expr(big_side, limits).ok()?;
    if bd != Poly::one() || bn != pa.pow(2, limits).ok()?.add(&b2_1, limits).ok()? {
        return None;
    }
    let rads = small_side.sqrt_radicands();
    if rads.len() != 2 {
        return None;
    }
    let mut ra_rad = None;
    let mut rb_rad = None;
    for r in &rads {
        let rp = Poly::from_expr(r, limits).ok()?;
        if rp == a2_1 {
            ra_rad = Some(r.clone());
        } else if rp == b2_1 {
            rb_rad = Some(r.clone());
        }
    }
    let (ra_rad, rb_rad) = (ra_rad?, rb_rad?);

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let a2_1_pos = builder.prove_pos(&a2_1.to_expr())?;
    let b2_1_pos = builder.prove_pos(&b2_1.to_expr())?;
    builder.radical_lifts.push(RadicalLift {
        var: "__sa".into(),
        radicand: ra_rad.clone(),
        nonneg_step: a2_1_pos,
        degree: 2,
    });
    builder.radical_lifts.push(RadicalLift {
        var: "__sb".into(),
        radicand: rb_rad.clone(),
        nonneg_step: b2_1_pos,
        degree: 2,
    });
    let ra_pos = builder.push_step(L0Rule::RadicalNonNeg(0));
    let ra_eq = builder.push_step(L0Rule::RadicalEq(0));
    let rb_pos = builder.push_step(L0Rule::RadicalNonNeg(1));
    let rb_eq = builder.push_step(L0Rule::RadicalEq(1));
    let pra = Poly::var("__sa");
    let prb = Poly::var("__sb");
    builder.pos_steps.insert(pra.clone(), ra_pos);
    builder.pos_steps.insert(prb.clone(), rb_pos);

    let small_lifted = small_side
        .replace_frac_power(&ra_rad, 2, "__sa")
        .replace_frac_power(&rb_rad, 2, "__sb");
    if small_lifted.has_radicals() {
        return None;
    }
    let (sn, sd) = Poly::rational_from_expr(&small_lifted, limits).ok()?;
    let exp_small = pa
        .mul(&prb, limits)
        .ok()?
        .add(&pb.mul(&pra, limits).ok()?, limits)
        .ok()?;
    if sd != Poly::one() || sn != exp_small {
        return None;
    }

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let goal_target = bn.sub(&sn, limits).ok()?;
    let a_p_rb = pa.add(&prb, limits).ok()?;
    let b_p_ra = pb.add(&pra, limits).ok()?;
    let a_m_rb = pa.sub(&prb, limits).ok()?;
    let b_m_ra = pb.sub(&pra, limits).ok()?;
    let mult_p = a_p_rb
        .pow(2, limits)
        .ok()?
        .add(&b_p_ra.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let mult_pos = builder.prove_pos(&mult_p.to_expr())?;
    let cross = a_m_rb
        .mul(&b_p_ra, limits)
        .ok()?
        .sub(&b_m_ra.mul(&a_p_rb, limits).ok()?, limits)
        .ok()?;
    let four_pos = builder.push_step(L0Rule::ConstPos(c_int(4)));
    let sq_cross = builder.push_step(L0Rule::SquareNonNeg(cross.to_expr()));
    let strict_base = builder.push_step(L0Rule::AddNonNeg(four_pos, sq_cross));
    let gap = mult_p
        .mul(&goal_target, limits)
        .ok()?
        .sub(
            &Poly::constant(c_int(4))
                .add(&cross.pow(2, limits).ok()?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let ra_eq_p = pra.pow(2, limits).ok()?.sub(&a2_1, limits).ok()?;
    let rb_eq_p = prb.pow(2, limits).ok()?.sub(&b2_1, limits).ok()?;
    let (qa, rem1) = div_rem_by_monic_r_pow(&gap, &ra_eq_p, "__sa", 2, limits)?;
    let (qb, rem2) = div_rem_by_monic_r_pow(&rem1, &rb_eq_p, "__sb", 2, limits)?;
    if !rem2.is_zero() {
        return None;
    }
    let mut ideal_terms = Vec::new();
    if !qa.is_zero() {
        ideal_terms.push((qa.to_expr(), ra_eq));
    }
    if !qb.is_zero() {
        ideal_terms.push((qb.to_expr(), rb_eq));
    }
    let prod_s = builder.push_step(L0Rule::PolyIdentity {
        target: mult_p.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(strict_base),
        ideal_terms,
    });
    let div_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_s,
        pos_factor_step: mult_pos,
        quotient: goal_target.to_expr(),
    });
    let concl = if matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        builder.push_step(L0Rule::WeakenGtToGe(div_s))
    } else {
        div_s
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Hölder + `e_2 >= 3` Engine (`ab+bc+ca >= 3 |- sum a/sqrt(a+b) >= 3/sqrt(2)`).
pub fn prove_holder_e2_ge_3_sqrt(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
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

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let e2_p = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .add(&pv[1].mul(&pv[2], limits).ok()?, limits)
        .ok()?
        .add(&pv[2].mul(&pv[0], limits).ok()?, limits)
        .ok()?;
    let e2_m_3 = e2_p.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let e2_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            (d == e2_m_3).then_some(idx)
        })?;

    let (r_sq_n, r_sq_d) = extract_expr_square(rhs_side, limits)?;
    if r_sq_n.scale(&c_int(2)) != r_sq_d.scale(&c_int(9)) {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let Expr::Call(name, args) = den.as_ref() else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || num.has_radicals() || args[0].has_radicals() {
            return None;
        }
        let np = Poly::from_expr(num, limits).ok()?;
        let dp = Poly::from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            if np == pv[i] && dp == pv[i].add(&pv[j], limits).ok()? && matched[i].is_none() {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let e2_ge_3 = builder.push_step(L0Rule::Assume(e2_idx));

    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let rad_pos = builder.prove_pos(rad)?;
        let rv = format!("__he{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: rad_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        builder.nonneg_steps.insert(r_p.clone(), rp);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![rad.clone()]), rp));
        builder.denom_guards.push((Expr::Var(rv), rp));
        r_polys.push(r_p);
        r_pos.push(rp);
        r_eqs.push(re);
    }

    let two_pos = builder.prove_pos(&Expr::int(2))?;
    let l2_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__hec2".into(),
        radicand: Expr::int(2),
        nonneg_step: two_pos,
        degree: 2,
    });
    let r2_pos = builder.push_step(L0Rule::RadicalNonNeg(l2_idx));
    let r2_eq = builder.push_step(L0Rule::RadicalEq(l2_idx));
    let pr2 = Poly::var("__hec2");
    builder.pos_steps.insert(pr2.clone(), r2_pos);
    builder
        .denom_guards
        .push((Expr::Call("sqrt".into(), vec![Expr::int(2)]), r2_pos));
    builder
        .denom_guards
        .push((Expr::Var("__hec2".into()), r2_pos));

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let big_l = pv[0]
        .mul(&pv[0].add(&pv[1], limits).ok()?, limits)
        .ok()?
        .add(
            &pv[1].mul(&pv[1].add(&pv[2], limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2].mul(&pv[2].add(&pv[0], limits).ok()?, limits).ok()?,
            limits,
        )
        .ok()?;
    let s1_l = s1.mul(&big_l, limits).ok()?;
    let s1_l_pos = builder.prove_pos(&s1_l.to_expr())?;
    let lu_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__heu".into(),
        radicand: s1_l.to_expr(),
        nonneg_step: s1_l_pos,
        degree: 2,
    });
    let u_pos = builder.push_step(L0Rule::RadicalNonNeg(lu_idx));
    let u_eq = builder.push_step(L0Rule::RadicalEq(lu_idx));
    let pu = Poly::var("__heu");
    builder.pos_steps.insert(pu.clone(), u_pos);

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if gl.has_radicals() || gr.has_radicals() {
        return None;
    }
    if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
        return None;
    }

    let r_prod = r_polys[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?;
    let s_num = pv[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?
        .add(
            &pv[1]
                .mul(&r_polys[2], limits)
                .ok()?
                .mul(&r_polys[0], limits)
                .ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2]
                .mul(&r_polys[0], limits)
                .ok()?
                .mul(&r_polys[1], limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let mut sum_h: Option<usize> = None;
    let mut sum_h_p = Poly::zero();
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let w_i = pv[i]
            .mul(&r_polys[j], limits)
            .ok()?
            .mul(&r_polys[k], limits)
            .ok()?;
        let w_pos = builder.prove_pos(&w_i.to_expr())?;
        let ru_m_l = r_polys[i].mul(&pu, limits).ok()?.sub(&big_l, limits).ok()?;
        let ru_p_2l = r_polys[i]
            .mul(&pu, limits)
            .ok()?
            .add(&big_l.scale(&c_int(2)), limits)
            .ok()?;
        let sq_i = builder.push_step(L0Rule::SquareNonNeg(ru_m_l.to_expr()));
        let fac_pos = builder.prove_pos(&ru_p_2l.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(w_pos, sq_i));
        let t2 = builder.push_step(L0Rule::MulNonNeg(t1, fac_pos));
        let tp = w_i
            .mul(&ru_m_l.pow(2, limits).ok()?, limits)
            .ok()?
            .mul(&ru_p_2l, limits)
            .ok()?;
        sum_h_p = sum_h_p.add(&tp, limits).ok()?;
        sum_h = Some(match sum_h {
            None => t2,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t2)),
        });
    }
    let sum_h_s = sum_h?;

    let two_l2 = big_l.pow(2, limits).ok()?.scale(&c_int(2));
    let two_l2_pos = builder.prove_pos(&two_l2.to_expr())?;
    let lin_h = big_l
        .mul(&s_num, limits)
        .ok()?
        .sub(
            &r_prod.mul(&s1, limits).ok()?.mul(&pu, limits).ok()?,
            limits,
        )
        .ok()?;
    let prod_h = two_l2.mul(&lin_h, limits).ok()?;
    let gap_h = prod_h.sub(&sum_h_p, limits).ok()?;
    let u_eq_p = pu.pow(2, limits).ok()?.sub(&s1_l, limits).ok()?;
    let (qu, mut rem_h) = div_rem_by_monic_r_pow(&gap_h, &u_eq_p, "__heu", 2, limits)?;
    let mut ideal_h = Vec::new();
    if !qu.is_zero() {
        ideal_h.push((qu.to_expr(), u_eq));
    }
    for i in 0..3 {
        let j = (i + 1) % 3;
        let ri_eq_p = r_polys[i]
            .pow(2, limits)
            .ok()?
            .sub(&pv[i].add(&pv[j], limits).ok()?, limits)
            .ok()?;
        let (qi, nr) = div_rem_by_monic_r_pow(&rem_h, &ri_eq_p, &format!("__he{i}"), 2, limits)?;
        if !qi.is_zero() {
            ideal_h.push((qi.to_expr(), r_eqs[i]));
        }
        rem_h = nr;
    }
    if !rem_h.is_zero() {
        return None;
    }
    let h_scaled = builder.push_step(L0Rule::PolyIdentity {
        target: prod_h.to_expr(),
        base: Some(sum_h_s),
        ideal_terms: ideal_h,
    });
    let lin_h_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: h_scaled,
        pos_factor_step: two_l2_pos,
        quotient: lin_h.to_expr(),
    });

    let conj_h = big_l
        .mul(&s_num, limits)
        .ok()?
        .add(
            &r_prod.mul(&s1, limits).ok()?.mul(&pu, limits).ok()?,
            limits,
        )
        .ok()?;
    let conj_h_pos = builder.prove_pos(&conj_h.to_expr())?;
    let sq_h = builder.push_step(L0Rule::MulNonNeg(lin_h_s, conj_h_pos));
    let two_s_sq = s_num.pow(2, limits).ok()?.scale(&c_int(2));
    let nine_r2 = r_prod.pow(2, limits).ok()?.scale(&c_int(9));

    let sq_s3 = builder.push_step(L0Rule::SquareNonNeg(
        s1.sub(&Poly::constant(c_int(3)), limits).ok()?.to_expr(),
    ));
    let two_s_p_3 = s1
        .scale(&c_int(2))
        .add(&Poly::constant(c_int(3)), limits)
        .ok()?;
    let two_s_p_3_pos = builder.prove_pos(&two_s_p_3.to_expr())?;
    let p_a = builder.push_step(L0Rule::MulNonNeg(sq_s3, two_s_p_3_pos));
    let c9 = builder.push_step(L0Rule::ConstPos(c_int(9)));
    let p_b = builder.push_step(L0Rule::MulNonNeg(c9, e2_ge_3));
    let p_ab = builder.push_step(L0Rule::AddNonNeg(p_a, p_b));

    let c2 = builder.push_step(L0Rule::ConstPos(c_int(2)));
    let two_sq_h = builder.push_step(L0Rule::MulNonNeg(c2, sq_h));
    let l_r2 = big_l.mul(&r_prod.pow(2, limits).ok()?, limits).ok()?;
    let l_r2_pos = builder.prove_pos(&l_r2.to_expr())?;
    let scaled_ab = builder.push_step(L0Rule::MulNonNeg(l_r2_pos, p_ab));
    let comb_s = builder.push_step(L0Rule::AddNonNeg(two_sq_h, scaled_ab));

    let l2_p = big_l.pow(2, limits).ok()?;
    let l2_pos = builder.prove_pos(&l2_p.to_expr())?;
    let sq_goal = two_s_sq.sub(&nine_r2, limits).ok()?;
    let u_ideal_q = r_prod
        .pow(2, limits)
        .ok()?
        .mul(&s1.pow(2, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(2));
    let comb_id = builder.push_step(L0Rule::PolyIdentity {
        target: l2_p.mul(&sq_goal, limits).ok()?.to_expr(),
        base: Some(comb_s),
        ideal_terms: vec![(u_ideal_q.to_expr(), u_eq)],
    });
    let sq_goal_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: comb_id,
        pos_factor_step: l2_pos,
        quotient: sq_goal.to_expr(),
    });

    let r2_s = pr2.mul(&s_num, limits).ok()?;
    let three_r = r_prod.scale(&c_int(3));
    let r2_s_pos = builder.prove_pos(&r2_s.to_expr())?;
    let three_r_pos = builder.prove_pos(&three_r.to_expr())?;
    let sq_diff_r2 = builder.push_step(L0Rule::PolyIdentity {
        target: r2_s
            .pow(2, limits)
            .ok()?
            .sub(&three_r.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(sq_goal_s),
        ideal_terms: vec![(s_num.pow(2, limits).ok()?.to_expr(), r2_eq)],
    });
    let lin_final = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: r2_s_pos,
        rhs_nonneg: three_r_pos,
        sq_diff: sq_diff_r2,
    });

    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let lin_poly = r2_s.sub(&three_r, limits).ok()?;
    let concl = if goal_target == lin_poly {
        lin_final
    } else {
        let r2_lin = builder.push_step(L0Rule::MulNonNeg(r2_pos, lin_final));
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(r2_lin),
            ideal_terms: vec![(s_num.neg().to_expr(), r2_eq)],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Unit-Sum `x+y+z = 1 |- sum xy/sqrt(1/3 + z^2) <= 1/2` Engine:
/// Uses `1/3 + z^2 - (x+z)*(y+z) = (1/6)*sum(x-y)^2 >= 0` (mod `x+y+z = 1`) and
/// `xy/sqrt(1/3 + z^2) <= (xy/2)*(1/(x+z) + 1/(y+z))`, whose cyclic sum equals `(x+y+z)/2 = 1/2`!
pub fn prove_unit_sum_xy_sqrt_third(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(BigRational::new(BigInt::from(1), BigInt::from(2)))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s1_m_1 = s1.sub(&Poly::one(), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s1_m_1 {
                Some((idx, 1i64))
            } else if n == s1_m_1.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let Expr::Call(name, args) = den.as_ref() else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || num.has_radicals() || args[0].has_radicals() {
            return None;
        }
        let np = Poly::from_expr(num, limits).ok()?;
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let exp_num = pv[j].mul(&pv[k], limits).ok()?;
            let exp_rad = Poly::one()
                .add(&pv[i].pow(2, limits).ok()?.scale(&c_int(3)), limits)
                .ok()?;
            if np == exp_num
                && rn.scale(&c_int(3)) == exp_rad.mul(&rd, limits).ok()?
                && matched[i].is_none()
            {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

    // Prove `sum (v_i - v_j)^2 >= 0` once:
    let sq01 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq12 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq20 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
    let sixth = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(6),
    )));
    let sixth_sq = builder.push_step(L0Rule::MulNonNeg(sixth, sq_all));

    // Lift `r_i = sqrt(1/3 + v_i^2)` and prove `((v_i+v_j) + (v_i+v_k)) * r_i - 2*(v_i+v_j)*(v_i+v_k) >= 0`!
    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut pair_polys = Vec::with_capacity(3); // `v_i + v_j`
    let mut pair_pos = Vec::with_capacity(3);
    let mut local_steps = Vec::with_capacity(3); // `v_j*v_k * (((v_i+v_j)+(v_i+v_k))*r_i - 2*(v_i+v_j)*(v_i+v_k)) >= 0`
    for i in 0..3 {
        let j = (i + 1) % 3;
        let pp = pv[i].add(&pv[j], limits).ok()?;
        pair_pos.push(builder.prove_pos(&pp.to_expr())?);
        pair_polys.push(pp);
    }

    for (i, rad) in rads.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let (rn, rd) = Poly::rational_from_expr(rad, limits).ok()?;
        let rn_pos = builder.prove_pos(&rn.to_expr())?;
        if !builder.guard_all_denominators(rad) {
            return None;
        }
        let rv = format!("__ust{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: rn_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![rad.clone()]), rp));
        builder.denom_guards.push((Expr::Var(rv), rp));

        // `L_i = (v_i+v_j) + (v_i+v_k)`, `P_i = (v_i+v_j)*(v_i+v_k)`.
        // `3*(L_i^2*r_i^2 - 4*P_i^2) = 3*L_i^2*(1/3 + v_i^2 - P_i) + 3*P_i*(v_j - v_k)^2 >= 0` (mod `r_i^2 = 1/3+v_i^2, s1 = 1`)!
        let p_ij = pv[i].add(&pv[j], limits).ok()?;
        let p_ik = pv[i].add(&pv[k], limits).ok()?;
        let l_i = p_ij.add(&p_ik, limits).ok()?;
        let p_i = p_ij.mul(&p_ik, limits).ok()?;
        let l_i_pos = builder.prove_pos(&l_i.to_expr())?;
        let p_i_pos = builder.prove_pos(&p_i.to_expr())?;

        let sq_jk = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&pv[k], limits).ok()?.to_expr(),
        ));
        let l_i2_pos = builder.push_step(L0Rule::MulPos(l_i_pos, l_i_pos));
        let t1 = builder.push_step(L0Rule::MulNonNeg(l_i2_pos, sixth_sq));
        let t2 = builder.push_step(L0Rule::MulNonNeg(p_i_pos, sq_jk));
        let base_sq = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        let rd_pos = builder.prove_pos(&rd.to_expr())?;
        let rd_base = builder.push_step(L0Rule::MulNonNeg(rd_pos, base_sq));

        // Ideal multipliers for `rd * ((L_i*r_i)^2 - (2*P_i)^2) - rd * (L_i^2*(1/6)*sum(v-v)^2 + P_i*(v_j-v_k)^2)`:
        // `= L_i^2 * (rd*r_i^2 - rn) - (1/3)*rd*L_i^2*(s1 + 1)*(s1 - 1)`!
        let l_i2 = l_i.pow(2, limits).ok()?;
        let s1_p_1 = s1.add(&Poly::one(), limits).ok()?;
        let q_s1 = rd
            .mul(&l_i2, limits)
            .ok()?
            .mul(&s1_p_1, limits)
            .ok()?
            .scale(&BigRational::new(BigInt::from(-eq_sign), BigInt::from(3)));
        let l_r = l_i.mul(&r_p, limits).ok()?;
        let two_pi = p_i.scale(&c_int(2));
        let sq_diff_p = l_r
            .pow(2, limits)
            .ok()?
            .sub(&two_pi.pow(2, limits).ok()?, limits)
            .ok()?;
        let prod_sq = builder.push_step(L0Rule::PolyIdentity {
            target: rd.mul(&sq_diff_p, limits).ok()?.to_expr(),
            base: Some(rd_base),
            ideal_terms: vec![(l_i2.to_expr(), re), (q_s1.to_expr(), eq_step)],
        });
        let sq_diff_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_sq,
            pos_factor_step: rd_pos,
            quotient: sq_diff_p.to_expr(),
        });
        let l_r_pos = builder.push_step(L0Rule::MulPos(l_i_pos, rp));
        let two_pi_pos = builder.prove_pos(&two_pi.to_expr())?;
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: l_r_pos,
            rhs_nonneg: two_pi_pos,
            sq_diff: sq_diff_s,
        });
        let vjk_pos = builder.prove_pos(&pv[j].mul(&pv[k], limits).ok()?.to_expr())?;
        let loc_i = builder.push_step(L0Rule::MulNonNeg(vjk_pos, lin_ge));
        r_polys.push(r_p);
        r_pos.push(rp);
        local_steps.push(loc_i);
    }

    // Combine: `sum_i local_steps[i] * pair_other_i * r_j * r_k = (v0+v1)*(v1+v2)*(v2+v0) * (r0*r1*r2 - 2*sum v_j*v_k*r_j*r_k)` (mod `s1 = 1`)!
    // Wait: `pair_polys[0] = v0+v1`, `pair_polys[1] = v1+v2`, `pair_polys[2] = v2+v0`.
    // For term `i`: `P_i = (v_i+v_j)*(v_i+v_k)` = all pairs EXCEPT `pair_polys[(i+1)%3]` (`v_j+v_k`)!
    let mut total: Option<usize> = None;
    for (i, &loc_i) in local_steps.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let mut t = builder.push_step(L0Rule::MulNonNeg(loc_i, pair_pos[j]));
        t = builder.push_step(L0Rule::MulNonNeg(t, r_pos[j]));
        t = builder.push_step(L0Rule::MulNonNeg(t, r_pos[k]));
        total = Some(match total {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let total_s = total?;

    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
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
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };

    let prod_pair = pair_polys[0]
        .mul(&pair_polys[1], limits)
        .ok()?
        .mul(&pair_polys[2], limits)
        .ok()?;
    let prod_pair_pos = {
        let p01 = builder.push_step(L0Rule::MulPos(pair_pos[0], pair_pos[1]));
        builder.push_step(L0Rule::MulPos(p01, pair_pos[2]))
    };
    let r_prod = r_polys[0]
        .mul(&r_polys[1], limits)
        .ok()?
        .mul(&r_polys[2], limits)
        .ok()?;
    // Handle both `Expr::Div(1, 2)` (`den = 2`) and `Expr::Num(1/2)` (`den = 1` from `solve_bound`!).
    let rhs_den_c = if problem.goal.op == RelOp::Le {
        gdr.as_constant()?.clone()
    } else {
        gdl.as_constant()?.clone()
    };
    let scale_rat = rhs_den_c / c_int(2);
    let scaled_total = if scale_rat == c_int(1) {
        total_s
    } else {
        let sc_s = builder.push_step(L0Rule::ConstPos(scale_rat.clone()));
        builder.push_step(L0Rule::MulNonNeg(sc_s, total_s))
    };
    let q_final = prod_pair
        .mul(&r_prod, limits)
        .ok()?
        .scale(&(scale_rat * c_int(-eq_sign)));
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: prod_pair.mul(&goal_target, limits).ok()?.to_expr(),
        base: Some(scaled_total),
        ideal_terms: vec![(q_final.to_expr(), eq_step)],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: prod_pair_pos,
        quotient: goal_target.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `sum sqrt(x*(y+z)) >= 2*sqrt((x+y)*(y+z)*(z+x)/(x+y+z))` Engine:
/// Squares both sides via `NonNegSquareDiff`, uses `r_i*r_j >= x_i*x_j` (from `r_i^2*r_j^2 - (x_i*x_j)^2 = xyz*(x+y+z) > 0`),
/// and `4*(x+y+z)*(xy+yz+zx) - 4*(x+y)*(y+z)*(z+x) = 4*xyz > 0`!
pub fn prove_sqrt_sum_xy_lower(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let prod_pairs = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .mul(&pv[1].add(&pv[2], limits).ok()?, limits)
        .ok()?
        .mul(&pv[2].add(&pv[0], limits).ok()?, limits)
        .ok()?;
    let (r_sq_n, r_sq_d) = extract_expr_square(rhs_side, limits)?;
    if r_sq_n.mul(&s1, limits).ok()? != prod_pairs.scale(&c_int(4)).mul(&r_sq_d, limits).ok()? {
        return None;
    }

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let rp = Poly::from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            if rp == pv[i].mul(&pv[j].add(&pv[k], limits).ok()?, limits).ok()?
                && matched[i].is_none()
            {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];
    let rhs_rads = rhs_side.sqrt_radicands();
    if rhs_rads.len() != 1 {
        return None;
    }
    let rhs_rad = &rhs_rads[0];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(rhs_rad) {
        return None;
    }
    let mut r_polys = Vec::with_capacity(3);
    let mut r_pos = Vec::with_capacity(3);
    let mut r_eqs = Vec::with_capacity(3);
    for (i, rad) in rads.iter().enumerate() {
        let pos_s = builder.prove_pos(rad)?;
        let rv = format!("__sxy{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: pos_s,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);
        r_polys.push(r_p);
        r_pos.push(rp);
        r_eqs.push(re);
    }
    let (rr_n, rr_d) = Poly::rational_from_expr(rhs_rad, limits).ok()?;
    let rr_n_pos = builder.prove_pos(&rr_n.to_expr())?;
    let li_r = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__sxyr".into(),
        radicand: rhs_rad.clone(),
        nonneg_step: rr_n_pos,
        degree: 2,
    });
    let rr_pos = builder.push_step(L0Rule::RadicalNonNeg(li_r));
    let rr_eq = builder.push_step(L0Rule::RadicalEq(li_r));
    let prr = Poly::var("__sxyr");
    builder.pos_steps.insert(prr.clone(), rr_pos);

    // Prove `r_i*r_j - v_i*v_j >= 0` for each pair `(i, j)`:
    let xyz = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let xyz_s1_pos = builder.prove_pos(&xyz.mul(&s1, limits).ok()?.to_expr())?;
    let mut pair_ge = Vec::with_capacity(3);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let rij = r_polys[i].mul(&r_polys[j], limits).ok()?;
        let vij = pv[i].mul(&pv[j], limits).ok()?;
        let rij_pos = builder.push_step(L0Rule::MulPos(r_pos[i], r_pos[j]));
        let vij_pos = builder.prove_pos(&vij.to_expr())?;
        let sq_d = rij
            .pow(2, limits)
            .ok()?
            .sub(&vij.pow(2, limits).ok()?, limits)
            .ok()?;
        let eq_i_q = r_polys[j].pow(2, limits).ok()?;
        let eq_j_q = pv[i].mul(&pv[j].add(&pv[k], limits).ok()?, limits).ok()?;
        let sq_d_s = builder.push_step(L0Rule::PolyIdentity {
            target: sq_d.to_expr(),
            base: Some(xyz_s1_pos),
            ideal_terms: vec![(eq_i_q.to_expr(), r_eqs[i]), (eq_j_q.to_expr(), r_eqs[j])],
        });
        pair_ge.push(builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: rij_pos,
            rhs_nonneg: vij_pos,
            sq_diff: sq_d_s,
        }));
    }

    // Combine: `s1 * ((r0+r1+r2)^2 - (2*rr)^2) = 2*s1*(pair_ge[0]+pair_ge[1]+pair_ge[2]) + 4*xyz + s1*(r0_eq+r1_eq+r2_eq) - 4*rr_eq`!
    let p01 = builder.push_step(L0Rule::AddNonNeg(pair_ge[0], pair_ge[1]));
    let p012 = builder.push_step(L0Rule::AddNonNeg(p01, pair_ge[2]));
    let two_s1_pos = builder.prove_pos(&s1.scale(&c_int(2)).to_expr())?;
    let part1 = builder.push_step(L0Rule::MulNonNeg(two_s1_pos, p012));
    let four_xyz_pos = builder.prove_pos(&xyz.scale(&c_int(4)).to_expr())?;
    let total_pos = builder.push_step(L0Rule::AddNonNeg(part1, four_xyz_pos));
    let total_ge = builder.push_step(L0Rule::WeakenGtToGe(total_pos));

    let sum_r = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?;
    let two_rr = prr.scale(&c_int(2));
    let sq_goal = sum_r
        .pow(2, limits)
        .ok()?
        .sub(&two_rr.pow(2, limits).ok()?, limits)
        .ok()?;
    // Handle `rr_d == s1` (standard form):
    if rr_d != s1 {
        return None;
    }
    let s1_pos = builder.prove_pos(&s1.to_expr())?;
    let prod_sq = builder.push_step(L0Rule::PolyIdentity {
        target: s1.mul(&sq_goal, limits).ok()?.to_expr(),
        base: Some(total_ge),
        ideal_terms: vec![
            (s1.to_expr(), r_eqs[0]),
            (s1.to_expr(), r_eqs[1]),
            (s1.to_expr(), r_eqs[2]),
            (Expr::int(-4), rr_eq),
        ],
    });
    let sq_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_sq,
        pos_factor_step: s1_pos,
        quotient: sq_goal.to_expr(),
    });
    let sum_r_pos = builder.prove_pos(&sum_r.to_expr())?;
    let two_rr_pos = builder.prove_pos(&two_rr.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: sum_r_pos,
        rhs_nonneg: two_rr_pos,
        sq_diff: sq_s,
    });
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: sum_r.sub(&two_rr, limits).ok()?.to_expr(),
        base: Some(lin_s),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 2-Term Radical Pair Comparison (`sqrt(A) + sqrt(B) >= sqrt(C) + sqrt(D)`):
/// Proves `A + B >= C + D` AND `A*B >= C*D` via `buffalo` (on identical variable-ordering splits),
/// then chains `r_A*r_B >= r_C*r_D` and `(r_A + r_B)^2 >= (r_C + r_D)^2` via `NonNegSquareDiff`!
pub fn prove_sqrt_pair_sum_ge(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (big_side, small_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };

    let parse_two_sqrts = |side: &Expr| -> Option<(Expr, Expr, Poly, Poly)> {
        // Unwrap trivial `(1) * e` / `e * (1)` wrappers.
        let mut cur = side;
        loop {
            match cur {
                Expr::Mul(a, b)
                    if a.eval_rational(&std::collections::BTreeMap::new()).ok()
                        == Some(BigRational::from_integer(BigInt::from(1))) =>
                {
                    cur = b.as_ref();
                }
                Expr::Mul(a, b)
                    if b.eval_rational(&std::collections::BTreeMap::new()).ok()
                        == Some(BigRational::from_integer(BigInt::from(1))) =>
                {
                    cur = a.as_ref();
                }
                _ => break,
            }
        }
        let mut ts = Vec::new();
        flatten_add(cur, &mut ts);
        if ts.len() != 2 {
            return None;
        }
        let mut res = Vec::with_capacity(2);
        for t in ts {
            let Expr::Call(name, args) = t else {
                return None;
            };
            if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
                return None;
            }
            let p = Poly::from_expr(&args[0], limits).ok()?;
            res.push((args[0].clone(), p));
        }
        Some((
            res[0].0.clone(),
            res[1].0.clone(),
            res[0].1.clone(),
            res[1].1.clone(),
        ))
    };
    let (ea, eb, pa, pb) = parse_two_sqrts(big_side)?;
    let (ec, ed, pc, pd) = parse_two_sqrts(small_side)?;

    let sum_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: pa.add(&pb, limits).ok()?.to_expr(),
            op: RelOp::Ge,
            rhs: pc.add(&pd, limits).ok()?.to_expr(),
        },
    };
    let prod_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: pa.mul(&pb, limits).ok()?.to_expr(),
            op: RelOp::Ge,
            rhs: pc.mul(&pd, limits).ok()?.to_expr(),
        },
    };
    let sum_cert = crate::buffalo::prove_via_buffalo_way(&sum_prob, false, limits)?;
    let prod_cert = crate::buffalo::prove_via_buffalo_way(&prod_prob, false, limits)?;

    // Both `buffalo` certs have identical `CaseSplitCert` tree structure on 3 variables!
    // Zip both trees in lockstep and assemble each leaf in pure L0!
    #[allow(clippy::too_many_arguments)]
    fn zip_buffalo(
        leaf_prob: &Problem,
        sc: &ProofCert,
        pc_cert: &ProofCert,
        ea: &Expr,
        eb: &Expr,
        ec: &Expr,
        ed: &Expr,
        pa: &Poly,
        pb: &Poly,
        pc: &Poly,
        pd: &Poly,
        limits: PolyLimits,
    ) -> Option<ProofCert> {
        match (&sc.case_split, &pc_cert.case_split) {
            (Some(cs1), Some(cs2)) if cs1.split_expr == cs2.split_expr => {
                let mut nn_p = leaf_prob.clone();
                nn_p.assumptions.push(Relation {
                    lhs: cs1.split_expr.clone(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                });
                let mut np_p = leaf_prob.clone();
                np_p.assumptions.push(Relation {
                    lhs: Expr::mk_neg(cs1.split_expr.clone()),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                });
                let nn = zip_buffalo(
                    &nn_p,
                    &cs1.nonneg_branch,
                    &cs2.nonneg_branch,
                    ea,
                    eb,
                    ec,
                    ed,
                    pa,
                    pb,
                    pc,
                    pd,
                    limits,
                )?;
                let np = zip_buffalo(
                    &np_p,
                    &cs1.nonpos_branch,
                    &cs2.nonpos_branch,
                    ea,
                    eb,
                    ec,
                    ed,
                    pa,
                    pb,
                    pc,
                    pd,
                    limits,
                )?;
                Some(ProofCert {
                    radical_lifts: vec![],
                    homogenization: None,
                    case_split: Some(Box::new(CaseSplitCert {
                        split_expr: cs1.split_expr.clone(),
                        nonneg_branch: Box::new(nn),
                        nonpos_branch: Box::new(np),
                    })),
                    steps: vec![],
                    denom_guards: vec![],
                    conclusion: 0,
                })
            }
            (None, None) => {
                let mut b = CertBuilder::new(limits);
                b.seed_assumptions(leaf_prob);
                let splice = |b: &mut CertBuilder, sub: &ProofCert| -> Option<usize> {
                    let mut rm = Vec::with_capacity(sub.steps.len());
                    for r in &sub.steps {
                        let nid = match r {
                            L0Rule::Assume(i) => b.push_step(L0Rule::Assume(*i)),
                            L0Rule::ConstPos(c) => b.push_step(L0Rule::ConstPos(c.clone())),
                            L0Rule::ConstZero => b.push_step(L0Rule::ConstZero),
                            L0Rule::SquareNonNeg(e) => b.push_step(L0Rule::SquareNonNeg(e.clone())),
                            L0Rule::AddNonNeg(x, y) => {
                                b.push_step(L0Rule::AddNonNeg(rm[*x], rm[*y]))
                            }
                            L0Rule::MulNonNeg(x, y) => {
                                b.push_step(L0Rule::MulNonNeg(rm[*x], rm[*y]))
                            }
                            L0Rule::MulPos(x, y) => b.push_step(L0Rule::MulPos(rm[*x], rm[*y])),
                            L0Rule::WeakenGtToGe(x) => b.push_step(L0Rule::WeakenGtToGe(rm[*x])),
                            L0Rule::PolyIdentity {
                                target,
                                base,
                                ideal_terms,
                            } => b.push_step(L0Rule::PolyIdentity {
                                target: target.clone(),
                                base: base.map(|u| rm[u]),
                                ideal_terms: ideal_terms
                                    .iter()
                                    .map(|(h, id)| (h.clone(), rm[*id]))
                                    .collect(),
                            }),
                            _ => return None,
                        };
                        rm.push(nid);
                    }
                    Some(rm[sub.conclusion])
                };
                let sum_ge = splice(&mut b, sc)?;
                let prod_ge = splice(&mut b, pc_cert)?;

                let lift_one = |b: &mut CertBuilder, e: &Expr, p: &Poly, name: &str| {
                    let nn = b.prove_nonneg(&p.to_expr())?;
                    let li = b.radical_lifts.len();
                    b.radical_lifts.push(RadicalLift {
                        var: name.to_string(),
                        radicand: e.clone(),
                        nonneg_step: nn,
                        degree: 2,
                    });
                    let rn = b.push_step(L0Rule::RadicalNonNeg(li));
                    let re = b.push_step(L0Rule::RadicalEq(li));
                    Some((Poly::var(name), rn, re))
                };
                let (ra, ra_nn, ra_eq) = lift_one(&mut b, ea, pa, "__sp0")?;
                let (rb, rb_nn, rb_eq) = lift_one(&mut b, eb, pb, "__sp1")?;
                let (rc, rc_nn, rc_eq) = lift_one(&mut b, ec, pc, "__sp2")?;
                let (rd, rd_nn, rd_eq) = lift_one(&mut b, ed, pd, "__sp3")?;

                // `r_A*r_B >= r_C*r_D` via `(r_A*r_B)^2 - (r_C*r_D)^2 = (A*B - C*D) + r_B^2*(r_A^2-A) + A*(r_B^2-B) - r_D^2*(r_C^2-C) - C*(r_D^2-D)`!
                let rab = ra.mul(&rb, limits).ok()?;
                let rcd = rc.mul(&rd, limits).ok()?;
                let sq_prod_t = rab
                    .pow(2, limits)
                    .ok()?
                    .sub(&rcd.pow(2, limits).ok()?, limits)
                    .ok()?;
                let sq_prod_s = b.push_step(L0Rule::PolyIdentity {
                    target: sq_prod_t.to_expr(),
                    base: Some(prod_ge),
                    ideal_terms: vec![
                        (rb.pow(2, limits).ok()?.to_expr(), ra_eq),
                        (pa.to_expr(), rb_eq),
                        (rd.pow(2, limits).ok()?.neg().to_expr(), rc_eq),
                        (pc.neg().to_expr(), rd_eq),
                    ],
                });
                let rab_nn = b.push_step(L0Rule::MulNonNeg(ra_nn, rb_nn));
                let rcd_nn = b.push_step(L0Rule::MulNonNeg(rc_nn, rd_nn));
                let prod_lin = b.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: rab_nn,
                    rhs_nonneg: rcd_nn,
                    sq_diff: sq_prod_s,
                });

                // `(r_A + r_B)^2 - (r_C + r_D)^2 = (A+B-C-D) + 2*(r_A*r_B - r_C*r_D) + (r_A^2-A) + (r_B^2-B) - (r_C^2-C) - (r_D^2-D)`!
                let c2 = b.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
                let two_pl = b.push_step(L0Rule::MulNonNeg(c2, prod_lin));
                let comb = b.push_step(L0Rule::AddNonNeg(sum_ge, two_pl));
                let s_ab = ra.add(&rb, limits).ok()?;
                let s_cd = rc.add(&rd, limits).ok()?;
                let sq_sum_t = s_ab
                    .pow(2, limits)
                    .ok()?
                    .sub(&s_cd.pow(2, limits).ok()?, limits)
                    .ok()?;
                let sq_sum_s = b.push_step(L0Rule::PolyIdentity {
                    target: sq_sum_t.to_expr(),
                    base: Some(comb),
                    ideal_terms: vec![
                        (Expr::int(1), ra_eq),
                        (Expr::int(1), rb_eq),
                        (Expr::int(-1), rc_eq),
                        (Expr::int(-1), rd_eq),
                    ],
                });
                let sab_nn = b.push_step(L0Rule::AddNonNeg(ra_nn, rb_nn));
                let scd_nn = b.push_step(L0Rule::AddNonNeg(rc_nn, rd_nn));
                let concl = b.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: sab_nn,
                    rhs_nonneg: scd_nn,
                    sq_diff: sq_sum_s,
                });
                Some(b.finish(concl))
            }
            _ => None,
        }
    }

    let cert = zip_buffalo(
        problem, &sum_cert, &prod_cert, &ea, &eb, &ec, &ed, &pa, &pb, &pc, &pd, limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `sum sqrt(a^3 / (a^3 + (b+c)^3)) >= 1` Engine:
/// Proves `sqrt(a^3 / (a^3 + (b+c)^3)) >= a^2 / (a^2 + b^2 + c^2)` via:
///   `(2*a^2 + (b+c)^2)^2 - 4*a*(a^3 + (b+c)^3) = (b+c)^2*(2*a - b - c)^2 >= 0`
///   and `2*(a^2+b^2+c^2) - (2*a^2 + (b+c)^2) = (b - c)^2 >= 0`!
pub fn prove_sqrt_ratio_cube_lower(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Le if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(1))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 {
        return None;
    }
    let mut matched: [Option<Expr>; 3] = [None, None, None];
    for t in &terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&args[0], limits).ok()?;
        let mut ok = false;
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let a3 = pv[i].pow(3, limits).ok()?;
            let bc3 = pv[j].add(&pv[k], limits).ok()?.pow(3, limits).ok()?;
            if rn == a3 && rd == a3.add(&bc3, limits).ok()? && matched[i].is_none() {
                matched[i] = Some(args[0].clone());
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    let rads = [
        matched[0].clone()?,
        matched[1].clone()?,
        matched[2].clone()?,
    ];

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let s2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let s2_pos = builder.prove_pos(&s2.to_expr())?;

    let mut r_polys = Vec::with_capacity(3);
    let mut local_ge = Vec::with_capacity(3); // `S2 * r_i - v_i^2 >= 0`
    for (i, rad) in rads.iter().enumerate() {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        if !builder.guard_all_denominators(rad) {
            return None;
        }
        let a3 = pv[i].pow(3, limits).ok()?;
        let bc = pv[j].add(&pv[k], limits).ok()?;
        let den_p = a3.add(&bc.pow(3, limits).ok()?, limits).ok()?;
        let a3_pos = builder.prove_pos(&a3.to_expr())?;
        let den_pos = builder.prove_pos(&den_p.to_expr())?;
        let rv = format!("__src{i}");
        let li = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: a3_pos,
            degree: 2,
        });
        let rp = builder.push_step(L0Rule::RadicalNonNeg(li));
        let re = builder.push_step(L0Rule::RadicalEq(li));
        let r_p = Poly::var(&rv);
        builder.pos_steps.insert(r_p.clone(), rp);

        // `4*den_p * ((S2*r_i)^2 - v_i^4) = 4*S2^2*(den_p*r_i^2 - v_i^3) + v_i^3 * [ (2*S2 + (2*a^2+(b+c)^2))*(b-c)^2 + (b+c)^2*(2*a-b-c)^2 ] >= 0`!
        let mid_p = pv[i]
            .pow(2, limits)
            .ok()?
            .scale(&c_int(2))
            .add(&bc.pow(2, limits).ok()?, limits)
            .ok()?;
        let sum_fac = s2.scale(&c_int(2)).add(&mid_p, limits).ok()?;
        let sum_fac_pos = builder.prove_pos(&sum_fac.to_expr())?;
        let sq_bc = builder.push_step(L0Rule::SquareNonNeg(
            pv[j].sub(&pv[k], limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(sum_fac_pos, sq_bc));
        let sq_2a = builder.push_step(L0Rule::SquareNonNeg(
            bc.mul(&pv[i].scale(&c_int(2)).sub(&bc, limits).ok()?, limits)
                .ok()?
                .to_expr(),
        ));
        let t12 = builder.push_step(L0Rule::AddNonNeg(t1, sq_2a));
        let base_s = builder.push_step(L0Rule::MulNonNeg(a3_pos, t12));

        let s2_r = s2.mul(&r_p, limits).ok()?;
        let v2 = pv[i].pow(2, limits).ok()?;
        let sq_diff_p = s2_r
            .pow(2, limits)
            .ok()?
            .sub(&v2.pow(2, limits).ok()?, limits)
            .ok()?;
        let four_den = den_p.scale(&c_int(4));
        let c4 = builder.push_step(L0Rule::ConstPos(c_int(4)));
        let four_den_pos = builder.push_step(L0Rule::MulPos(c4, den_pos));
        let prod_sq = builder.push_step(L0Rule::PolyIdentity {
            target: four_den.mul(&sq_diff_p, limits).ok()?.to_expr(),
            base: Some(base_s),
            ideal_terms: vec![(s2.pow(2, limits).ok()?.scale(&c_int(4)).to_expr(), re)],
        });
        let sq_diff_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_sq,
            pos_factor_step: four_den_pos,
            quotient: sq_diff_p.to_expr(),
        });
        let s2_r_pos = builder.push_step(L0Rule::MulPos(s2_pos, rp));
        let v2_pos = builder.prove_pos(&v2.to_expr())?;
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: s2_r_pos,
            rhs_nonneg: v2_pos,
            sq_diff: sq_diff_s,
        });
        r_polys.push(r_p);
        local_ge.push(lin_ge);
    }

    let s01 = builder.push_step(L0Rule::AddNonNeg(local_ge[0], local_ge[1]));
    let s012 = builder.push_step(L0Rule::AddNonNeg(s01, local_ge[2]));
    let goal_diff = r_polys[0]
        .add(&r_polys[1], limits)
        .ok()?
        .add(&r_polys[2], limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let pid = builder.push_step(L0Rule::PolyIdentity {
        target: s2.mul(&goal_diff, limits).ok()?.to_expr(),
        base: Some(s012),
        ideal_terms: vec![],
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid,
        pos_factor_step: s2_pos,
        quotient: goal_diff.to_expr(),
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `a+b+c = 1 |- a^2 + b^2 + c^2 + 2*sqrt(3*a*b*c) <= 1` Engine:
/// Uses `1 - (a^2+b^2+c^2) = 2*(ab+bc+ca) - (a+b+c+1)*(a+b+c-1)` and
/// `(ab+bc+ca)^2 - 3*abc = (1/2)*sum(ab-bc)^2 - 3*abc*(a+b+c-1) >= 0` -> `NonNegSquareDiff`!
pub fn prove_unit_sum_sqrt3_abc(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (rad_side, rhs_side) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs)
        }
        _ => return None,
    };
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    if rhs_side
        .eval_rational(&std::collections::BTreeMap::new())
        .ok()
        != Some(c_int(1))
    {
        return None;
    }

    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s1_m_1 = s1.sub(&Poly::one(), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s1_m_1 {
                Some((idx, 1i64))
            } else if n == s1_m_1.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let three_abc = abc.scale(&c_int(3));
    let rads = rad_side.sqrt_radicands();
    if rads.len() != 1 || Poly::from_expr(&rads[0], limits).ok()? != three_abc {
        return None;
    }
    let lifted = rad_side.replace_frac_power(&rads[0], 2, "__u3abc");
    if lifted.has_radicals() {
        return None;
    }
    let pr = Poly::var("__u3abc");
    let s2 = pv[0]
        .pow(2, limits)
        .ok()?
        .add(&pv[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&pv[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let exp_lhs = s2.add(&pr.scale(&c_int(2)), limits).ok()?;
    if Poly::from_expr(&lifted, limits).ok()? != exp_lhs {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(eq_idx));
    let three_abc_pos = builder.prove_pos(&three_abc.to_expr())?;
    builder.radical_lifts.push(RadicalLift {
        var: "__u3abc".into(),
        radicand: rads[0].clone(),
        nonneg_step: three_abc_pos,
        degree: 2,
    });
    let r_pos = builder.push_step(L0Rule::RadicalNonNeg(0));
    let r_eq = builder.push_step(L0Rule::RadicalEq(0));

    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let sq1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
    let sq_all = builder.push_step(L0Rule::AddNonNeg(sq12, sq3));
    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_all));
    let sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: e2
            .pow(2, limits)
            .ok()?
            .sub(&pr.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(half_sq),
        ideal_terms: vec![
            (three_abc.scale(&c_int(eq_sign)).to_expr(), eq_step),
            (Expr::int(-1), r_eq),
        ],
    });
    let e2_ge_r = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: e2_pos,
        rhs_nonneg: r_pos,
        sq_diff,
    });
    let c2 = builder.push_step(L0Rule::ConstPos(c_int(2)));
    let two_diff = builder.push_step(L0Rule::MulNonNeg(c2, e2_ge_r));
    let goal_target = Poly::one().sub(&exp_lhs, limits).ok()?;
    let q_s1 = s1.add(&Poly::one(), limits).ok()?.scale(&c_int(-eq_sign));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(two_diff),
        ideal_terms: vec![(q_s1.to_expr(), eq_step)],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
