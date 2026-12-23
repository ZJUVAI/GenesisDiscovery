//! Stage 5C.2: Subterm-Level Local Bounding & Composition with Deterministic Numerical Pruning.
//!
//! For multi-term sums `sum_i w_i * f_i >= T` (or `<= T`) whose cleared-denominator degree
//! exceeds the SOS cap, generates bounded local bounds `b_i` per term, prunes false
//! intermediate candidates with a deterministic 64-evaluation numerical check (never marking
//! the original goal `disproved`), proves each low-degree local bound and residual without
//! homogenization, and composes them in pure L0 via `AddNonNeg`, `MulNonNeg`/`MulPos`,
//! and `PolyIdentity` with explicit denominator guards and strictness preservation.

use crate::sos::{prove_domain_obligation, prove_inequality_sos_no_homog};
use crate::sparse_sos::{prove_via_chordal_sos, prove_via_symmetry_sos};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use proof::CertBuilder;
use proof::relocate::shift_rule;
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, verify_proof};

const MAX_CANDIDATES_PER_TERM: usize = 8;
const MAX_CANDIDATES_PER_PROBLEM: usize = 64;
const MAX_RESIDUAL_SOS_ATTEMPTS: usize = 8;
const PRUNE_EVAL_CAP: usize = 64;

fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        other => out.push(other),
    }
}

/// Deterministic PRNG for admissible domain sampling (never produces a `Disproved` verdict).
struct DetRng(u64);
impl DetRng {
    fn next_f64(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        (x as f64) / (u64::MAX as f64)
    }
}

/// Deterministic 64-evaluation numerical pre-filter for a candidate intermediate inequality
/// `lhs >= rhs` (or `lhs <= rhs`). Returns `false` if a sample in the admissible domain
/// violates the candidate by more than `1e-7`. Never establishes `Disproved` on the parent.
pub(crate) fn passes_numerical_prune(problem: &Problem, lhs: &Expr, op: RelOp, rhs: &Expr) -> bool {
    let n = problem.variables.len();
    if n == 0 || n > 8 {
        return true;
    }
    let mut rng = DetRng(0x9E37_79B9_7F4A_7C15);
    let mut evaluated = 0usize;
    let mut attempts = 0usize;
    while evaluated < PRUNE_EVAL_CAP && attempts < PRUNE_EVAL_CAP * 4 {
        attempts += 1;
        let mut env = BTreeMap::new();
        for v in &problem.variables {
            let val = 0.05 + 3.0 * rng.next_f64();
            env.insert(v.clone(), val);
        }
        // Check if sample satisfies all inequality assumptions (skip equality-constrained samples).
        let mut admissible = true;
        let mut has_eq = false;
        for a in &problem.assumptions {
            if a.op == RelOp::Eq {
                has_eq = true;
                break;
            }
            let (Some(lv), Some(rv)) = (a.lhs.eval_f64(&env), a.rhs.eval_f64(&env)) else {
                admissible = false;
                break;
            };
            let ok = match a.op {
                RelOp::Ge => lv >= rv - 1e-9,
                RelOp::Gt => lv > rv + 1e-9,
                RelOp::Le => lv <= rv + 1e-9,
                RelOp::Lt => lv < rv - 1e-9,
                RelOp::Ne => (lv - rv).abs() > 1e-9,
                RelOp::Eq => true,
            };
            if !ok {
                admissible = false;
                break;
            }
        }
        if has_eq {
            // Do not prune blindly when nonlinear equality constraints restrict the manifold.
            return true;
        }
        if !admissible {
            continue;
        }
        let (Some(lv), Some(rv)) = (lhs.eval_f64(&env), rhs.eval_f64(&env)) else {
            continue;
        };
        if !lv.is_finite() || !rv.is_finite() {
            continue;
        }
        evaluated += 1;
        let violated = match op {
            RelOp::Ge | RelOp::Gt => lv < rv - 1e-7 * (1.0 + lv.abs() + rv.abs()),
            RelOp::Le | RelOp::Lt => lv > rv + 1e-7 * (1.0 + lv.abs() + rv.abs()),
            _ => false,
        };
        if violated {
            return false;
        }
    }
    true
}

/// Prove a single child inequality without homogenization so it can be safely composed.
fn solve_child_no_homog(child: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if let Some(c) = prove_inequality_sos_no_homog(child, 1, 6, 6, limits)
        && c.homogenization.is_none()
        && c.case_split.is_none()
        && c.radical_lifts.is_empty()
    {
        return Some(c);
    }
    if let Some(c) = prove_via_symmetry_sos(child, limits)
        && c.homogenization.is_none()
        && c.case_split.is_none()
        && c.radical_lifts.is_empty()
    {
        return Some(c);
    }
    if let Some(c) = prove_via_chordal_sos(child, limits)
        && c.homogenization.is_none()
        && c.case_split.is_none()
        && c.radical_lifts.is_empty()
    {
        return Some(c);
    }
    None
}

/// Compose verified local bounds `w_i * (f_i - b_i) >= 0` (with sign-aware direction for
/// negative weights `w_i < 0`) plus residual `sum_i w_i * b_i - T >= 0` (or `> 0`) into a
/// single pure-L0 `ProofCert` independently verified against `problem`.
pub fn compose_weighted_local_bounds(
    problem: &Problem,
    weights: &[Expr],
    terms: &[Expr],
    bounds: &[Expr],
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    if k == 0 || weights.len() != k || bounds.len() != k || k > MAX_RESIDUAL_SOS_ATTEMPTS {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let flip_goal = matches!(problem.goal.op, RelOp::Le | RelOp::Lt);

    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut guard_helper)
    {
        return None;
    }

    let (gl_n, gl_d) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gr_n, gr_d) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let goal_neg = builder.negative_product(&gl_d, &gr_d).unwrap_or(false);
    let raw_goal = gl_n
        .mul(&gr_d, limits)
        .ok()?
        .sub(&gr_n.mul(&gl_d, limits).ok()?, limits)
        .ok()?;
    let goal_target = if flip_goal ^ goal_neg {
        raw_goal.neg()
    } else {
        raw_goal
    };

    // Determine exact sign of each weight `w_i` and required local bound direction.
    // For goal `sum w_i f_i >= T`:
    //   - if `w_i > 0`: require `f_i >= b_i` so `w_i * (f_i - b_i) >= 0`
    //   - if `w_i < 0`: require `f_i <= b_i` so `(-w_i) * (b_i - f_i) = w_i * (f_i - b_i) >= 0`
    // For goal `sum w_i f_i <= T`: directions reverse!
    let mut local_steps: Vec<(Poly, Poly, Poly, usize)> = Vec::with_capacity(k);
    let mut any_strict = false;
    let mut weighted_bounds_sum: Option<Expr> = None;

    for i in 0..k {
        let w = &weights[i];
        let f = &terms[i];
        let b = &bounds[i];
        if !builder.guard_all_denominators_with(problem, b, &mut guard_helper) {
            return None;
        }
        let (w_neg, w_pos_step) = if let Some(pid) =
            builder.resolve_sign_with(problem, w, proof::Sign::Positive, &mut guard_helper)
        {
            (false, pid)
        } else {
            let nid =
                builder.resolve_sign_with(problem, w, proof::Sign::Negative, &mut guard_helper)?;
            (true, nid)
        };
        let need_le = flip_goal ^ w_neg;
        let child_op = if need_le { RelOp::Le } else { RelOp::Ge };
        if !passes_numerical_prune(problem, f, child_op, b) {
            return None;
        }
        let child_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: f.clone(),
                op: child_op,
                rhs: b.clone(),
            },
        };
        let child_cert = solve_child_no_homog(&child_prob, limits)?;
        child_prob.check_proof(&child_cert, limits).ok()?;

        // Splice child proof steps and multiply by `|w_i| > 0`!
        let offset = builder.steps.len();
        for r in &child_cert.steps {
            builder.push_step(shift_rule(r, offset));
        }
        let child_concl = offset + child_cert.conclusion;
        let (fn_p, fd_p) = Poly::rational_from_expr(f, limits).ok()?;
        let (bn_p, bd_p) = Poly::rational_from_expr(b, limits).ok()?;
        let (wn_p, wd_p) = Poly::rational_from_expr(w, limits).ok()?;
        if wd_p != Poly::one() {
            return None;
        }
        let diff_num = if need_le {
            bn_p.mul(&fd_p, limits)
                .ok()?
                .sub(&fn_p.mul(&bd_p, limits).ok()?, limits)
                .ok()?
        } else {
            fn_p.mul(&bd_p, limits)
                .ok()?
                .sub(&bn_p.mul(&fd_p, limits).ok()?, limits)
                .ok()?
        };
        let abs_w = if w_neg { wn_p.neg() } else { wn_p };
        let weighted_step = if abs_w == Poly::one() {
            child_concl
        } else {
            builder.push_step(L0Rule::MulNonNeg(w_pos_step, child_concl))
        };
        let weighted_num = abs_w.mul(&diff_num, limits).ok()?;
        local_steps.push((weighted_num, fd_p, bd_p, weighted_step));

        let wb = Expr::mk_mul(w.clone(), b.clone());
        weighted_bounds_sum = Some(match weighted_bounds_sum {
            None => wb,
            Some(prev) => Expr::mk_add(prev, wb),
        });
    }

    // Residual: `sum w_i b_i >= T` (or `<= T`, preserving strictness!).
    let residual_lhs = weighted_bounds_sum?;
    let residual_rhs = if flip_goal {
        &problem.goal.lhs
    } else {
        &problem.goal.rhs
    };
    let residual_op = if is_strict {
        if flip_goal { RelOp::Lt } else { RelOp::Gt }
    } else if flip_goal {
        RelOp::Le
    } else {
        RelOp::Ge
    };
    let (rn_l, rd_l) = Poly::rational_from_expr(&residual_lhs, limits).ok()?;
    let (rn_r, rd_r) = Poly::rational_from_expr(residual_rhs, limits).ok()?;
    let res_diff = rn_l
        .mul(&rd_r, limits)
        .ok()?
        .sub(&rn_r.mul(&rd_l, limits).ok()?, limits)
        .ok()?;
    let res_diff = if flip_goal { res_diff.neg() } else { res_diff };

    let mut res_step_opt: Option<(Poly, Poly, Poly, usize)> = None;
    if !res_diff.is_zero() {
        let res_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: residual_lhs,
                op: residual_op,
                rhs: residual_rhs.clone(),
            },
        };
        let res_cert = solve_child_no_homog(&res_prob, limits)?;
        res_prob.check_proof(&res_cert, limits).ok()?;
        let offset = builder.steps.len();
        for r in &res_cert.steps {
            builder.push_step(shift_rule(r, offset));
        }
        let res_concl = offset + res_cert.conclusion;
        if is_strict {
            any_strict = true;
        }
        res_step_opt = Some((res_diff, rd_r, rd_l, res_concl));
    } else if is_strict {
        // Strict goal with zero residual cannot be proved from weak local bounds alone!
        return None;
    }

    if is_strict && !any_strict {
        return None;
    }

    // Deduplicate shared bound denominators (e.g. `S = sum x_j^p`) so `common_den = goal_den * S`
    // without blowing up to `S^n`.
    let shared_b_den = if local_steps
        .iter()
        .all(|(_, _, bd, _)| *bd == local_steps[0].2)
    {
        Some(local_steps[0].2.clone())
    } else {
        None
    };

    let mut acc_step: Option<usize> = None;
    let mut acc_poly = Poly::zero();
    let f_dens: Vec<Poly> = local_steps.iter().map(|(_, fd, _, _)| fd.clone()).collect();
    let b_dens: Vec<Poly> = local_steps.iter().map(|(_, _, bd, _)| bd.clone()).collect();
    let mut extra_mult = Poly::one();
    if let Some(ref sd) = shared_b_den {
        extra_mult = sd.clone();
    } else {
        for bd in &b_dens {
            if *bd != Poly::one() {
                extra_mult = extra_mult.mul(bd, limits).ok()?;
            }
        }
    }
    let rhs_den = if flip_goal { &gl_d } else { &gr_d };

    for (i, (num, _, _, step)) in local_steps.iter().enumerate() {
        let mut cofactor = rhs_den.clone();
        for (j, fd) in f_dens.iter().enumerate() {
            if j != i && *fd != Poly::one() {
                cofactor = cofactor.mul(fd, limits).ok()?;
            }
        }
        if shared_b_den.is_none() {
            for (j, bd) in b_dens.iter().enumerate() {
                if j != i && *bd != Poly::one() {
                    cofactor = cofactor.mul(bd, limits).ok()?;
                }
            }
        }
        let lifted_step = if cofactor == Poly::one() {
            *step
        } else {
            let cof_pos = builder.resolve_sign_with(
                problem,
                &cofactor.to_expr(),
                proof::Sign::Positive,
                &mut guard_helper,
            )?;
            builder.push_step(L0Rule::MulNonNeg(cof_pos, *step))
        };
        let lifted_poly = num.mul(&cofactor, limits).ok()?;
        acc_poly = acc_poly.add(&lifted_poly, limits).ok()?;
        acc_step = Some(match acc_step {
            None => lifted_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, lifted_step)),
        });
    }

    if let Some((r_num, _, _, r_step)) = res_step_opt {
        let mut cofactor = Poly::one();
        for fd in &f_dens {
            if *fd != Poly::one() {
                cofactor = cofactor.mul(fd, limits).ok()?;
            }
        }
        let lifted_step = if cofactor == Poly::one() {
            r_step
        } else {
            let cof_pos = builder.resolve_sign_with(
                problem,
                &cofactor.to_expr(),
                proof::Sign::Positive,
                &mut guard_helper,
            )?;
            builder.push_step(L0Rule::MulNonNeg(cof_pos, r_step))
        };
        let lifted_poly = r_num.mul(&cofactor, limits).ok()?;
        acc_poly = acc_poly.add(&lifted_poly, limits).ok()?;
        acc_step = Some(match acc_step {
            None => lifted_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, lifted_step)),
        });
    }

    let sum_step = acc_step?;
    let concl = if acc_poly == goal_target {
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(sum_step),
            ideal_terms: vec![],
        })
    } else if extra_mult != Poly::one()
        && let Ok(expected) = goal_target.mul(&extra_mult, limits)
        && expected == acc_poly
    {
        let m_pos = builder.resolve_sign_with(
            problem,
            &extra_mult.to_expr(),
            proof::Sign::Positive,
            &mut guard_helper,
        )?;
        builder.push_step(L0Rule::DivPosFactor {
            product_step: sum_step,
            pos_factor_step: m_pos,
            quotient: goal_target.to_expr(),
        })
    } else {
        return None;
    };

    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Stage 5C.2 entry point for `BaselineStrategy`:
/// Proves high-degree multi-term rational sums `sum_{i=1}^n f_i >= c` (or `<= c`) using
/// common-denominator power-ratio local bounds `b_i = c * x_i^p / (sum x_j^p)` for `p in 1..=4`,
/// pruned deterministically (<= 64 evals) before any symbolic child SOS attempt.
pub fn prove_via_local_bounds(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let n = problem.variables.len();
    if !(3..=5).contains(&n) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }

    let (sum_side, const_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    let c_val = const_side.eval_rational(&BTreeMap::new()).ok()?;
    if !c_val.is_positive() {
        return None;
    }
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() != n || raw_terms.iter().any(|t| t.denominators().is_empty()) {
        return None;
    }

    // Require all variables nonnegative/positive so `sum x_j^p > 0` is provable.
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    if !problem
        .variables
        .iter()
        .all(|v| probe.prove_pos(&Expr::var(v)).is_some())
    {
        return None;
    }

    let terms: Vec<Expr> = raw_terms.into_iter().cloned().collect();
    let weights = vec![Expr::int(1); n];
    let mut total_candidates = 0usize;

    // Candidate family: `b_i = c * x_i^p / (sum x_j^p)` for `p in 1..=4` (up to MAX_CANDIDATES_PER_TERM).
    for p in 1..=4u32.min(MAX_CANDIDATES_PER_TERM as u32) {
        total_candidates += n;
        if total_candidates > MAX_CANDIDATES_PER_PROBLEM {
            break;
        }
        let mut denom = Expr::mk_pow(Expr::var(&problem.variables[0]), Expr::int(p as i64));
        for v in problem.variables.iter().skip(1) {
            denom = Expr::mk_add(denom, Expr::mk_pow(Expr::var(v), Expr::int(p as i64)));
        }
        let bounds: Vec<Expr> = problem
            .variables
            .iter()
            .map(|v| {
                let num = Expr::mk_mul(
                    Expr::Num(c_val.clone()),
                    Expr::mk_pow(Expr::var(v), Expr::int(p as i64)),
                );
                Expr::mk_div(num, denom.clone())
            })
            .collect();

        // Check fast deterministic numerical prune on all `n` terms before attempting any child SOS.
        let child_op = match problem.goal.op {
            RelOp::Ge => RelOp::Ge,
            RelOp::Le => RelOp::Le,
            _ => unreachable!(),
        };
        if !(0..n).all(|i| passes_numerical_prune(problem, &terms[i], child_op, &bounds[i])) {
            continue;
        }
        if let Some(cert) =
            compose_weighted_local_bounds(problem, &weights, &terms, &bounds, limits)
        {
            return Some(cert);
        }
    }

    // Also try constant uniform split `b_i = c / n` for degree reduction when terms are individually bounded.
    let c_over_n = &c_val / BigRational::from_integer(BigInt::from(n));
    if c_over_n.to_f64().is_some() {
        let bounds = vec![Expr::Num(c_over_n); n];
        let child_op = problem.goal.op;
        if (0..n).all(|i| passes_numerical_prune(problem, &terms[i], child_op, &bounds[i]))
            && let Some(cert) =
                compose_weighted_local_bounds(problem, &weights, &terms, &bounds, limits)
        {
            return Some(cert);
        }
    }

    None
}
