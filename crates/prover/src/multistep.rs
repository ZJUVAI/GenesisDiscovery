//! Checked reductions and reconstruction of arithmetic proofs.
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use std::collections::{BTreeMap, BTreeSet};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Entry point for budgeted multi-step pure-L0 reasoning.
pub fn prove_multistep(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if config.max_multistep_depth == 0 {
        return None;
    }
    let mut sub_config = config.clone();
    sub_config.max_multistep_depth = config.max_multistep_depth - 1;

    // Step A: Square-root variable substitution `v_i = u_i^2` (`u_i > 0`) for problems containing
    // monomial square roots `sqrt(v_i)`, `sqrt(v_i*v_j)`, `sqrt(v_i/v_j)`.
    if let Some(cert) = prove_via_sqrt_var_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step A2: Cube-root variable substitution `v_i = u_i^3` (`u_i > 0`) for problems containing
    // monomial cube roots `v_i^(1/3)` or `(v_0 * v_1 * v_2)^(1/3)`.
    if let Some(cert) = prove_via_cbrt_var_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step B: General reciprocal substitution `v_i = 1 / u_i` (`u_i > 0`) for reciprocal-sum
    // constraints (`1/a + 1/b + ... = K`, `a+b+c = abc`, `ab+bc+ca = K*abc`).
    if let Some(cert) = prove_via_general_recip_subst(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step C: Linear inequality shift (`v_k >= E(other vars)` -> `v_k = E + t`, `t >= 0`),
    // e.g., `a >= b + c` -> `a = b + c + t`.
    if let Some(cert) = prove_via_linear_ineq_shift(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step D: Pure-L0 Goal Splitting (`sum_1 + sum_2 >= C_1 + C_2`, e.g., 4-var dual Nesbitt sums).
    if let Some(cert) = prove_via_goal_split(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step E: Pure-L0 4-var Subset Decomposition (`sum_{3 of 4} f(S) >= c * sum x_i^d`).
    if let Some(cert) = prove_via_subset_decomp(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step F: Pure-L0 Homogeneous Inequality-Assumption Relaxation (`A >= B > 0` with `deg(A) != deg(B)`).
    if let Some(cert) = prove_via_homog_ineq_relax(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step G: Pure-L0 Signed / Odd-Degree Square Lift (`B > 0 && B^2 - A^2 >= 0 => A <= B`).
    if let Some(cert) = prove_via_abs_square_lift(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    // Step H: Pure-L0 Positive Variable Rescaling (`v_i = r_i * u_i`, centering rational equality point to `(1,...,1)`).
    if let Some(cert) = prove_via_pos_rescale(problem, strategy, &sub_config, limits) {
        return Some(cert);
    }

    None
}

#[derive(Clone, Copy)]
pub(crate) enum SqrtAssumpBackMap {
    RadNonNeg(usize),               // u_i > 0 -> RadicalNonNeg(i)
    ProdOneFromSq(usize),           // prod(u_i) - 1 = 0 derived from prod(v_i) - 1 = 0
    OrigAssump(usize),              // original assumption index `orig_idx`
    DiffSplit(usize, usize, usize), // `Assume(orig_idx)` is `v_hi - v_lo >= 0` -> `u_hi - u_lo >= 0` via `DivPosFactor` on `u_hi + u_lo > 0`
}

/// Detect if `e` is `u_hi - u_lo` (exact difference of two variables in `u_vars`).
fn match_var_diff(e: &Expr, u_vars: &[String], limits: PolyLimits) -> Option<(usize, usize)> {
    let p = Poly::from_expr(e, limits).ok()?;
    if p.terms().len() != 2 {
        return None;
    }
    let mut hi: Option<usize> = None;
    let mut lo: Option<usize> = None;
    for (m, c) in p.terms() {
        if m.degree() != 1 {
            return None;
        }
        let v = m.powers().keys().next()?;
        let idx = u_vars.iter().position(|u| u == v)?;
        if c.is_one() {
            hi = Some(idx);
        } else if *c == -BigRational::one() {
            lo = Some(idx);
        } else {
            return None;
        }
    }
    Some((hi?, lo?))
}

/// Reduce `poly` modulo `extra_rad_eqs` (eliminating `r_var` linear terms) and then `u_i^2 - v_i = 0`.
fn reduce_mod_all_eqs(
    poly: &Poly,
    vars: &[String],
    u_vars: &[String],
    u_eq_steps: &[usize],
    extra_rad_eqs: &[(String, Poly, usize)],
    limits: PolyLimits,
) -> Option<(Vec<(Expr, usize)>, Poly)> {
    let mut rem = poly.clone();
    let mut ideal: Vec<(Expr, usize)> = Vec::new();
    // First eliminate each `r_var` using `diff_p = du * r_var - nu` (when `du == 1` or divides cleanly).
    for (r_var, diff_p, eq_step) in extra_rad_eqs {
        // Extract coefficient of `r_var` in `diff_p` (which is `du`, a monomial in `u_vars`).
        let mut du_poly = Poly::zero();
        for (m, c) in diff_p.terms() {
            if m.powers().get(r_var).copied().unwrap_or(0) == 1 {
                let mut rest = Poly::constant(c.clone());
                for (v, &e) in m.powers() {
                    if v != r_var {
                        rest = rest.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
                    }
                }
                du_poly = du_poly.add(&rest, limits).ok()?;
            }
        }
        if du_poly.num_terms() != 1 {
            continue;
        }
        let (du_m, du_c) = du_poly.terms().iter().next()?;
        let mut q_total = Poly::zero();
        for _ in 0..8 {
            let mut q_step = Poly::zero();
            for (m, c) in rem.terms() {
                let er = m.powers().get(r_var).copied().unwrap_or(0);
                if er >= 1 {
                    // Check if `du_m` divides `m / r_var`.
                    let mut ok_div = true;
                    let mut rest = Poly::constant(c / du_c);
                    for (dv, &de) in du_m.powers() {
                        if m.powers().get(dv).copied().unwrap_or(0) < de {
                            ok_div = false;
                            break;
                        }
                    }
                    if !ok_div {
                        continue;
                    }
                    for (v, &e) in m.powers() {
                        let sub_e = if v == r_var {
                            1
                        } else {
                            du_m.powers().get(v).copied().unwrap_or(0)
                        };
                        let ne = e - sub_e;
                        if ne > 0 {
                            rest = rest.mul(&Poly::var(v).pow(ne, limits).ok()?, limits).ok()?;
                        }
                    }
                    q_step = q_step.add(&rest, limits).ok()?;
                }
            }
            if q_step.is_zero() {
                break;
            }
            q_total = q_total.add(&q_step, limits).ok()?;
            rem = rem.sub(&q_step.mul(diff_p, limits).ok()?, limits).ok()?;
        }
        if !q_total.is_zero() {
            ideal.push((q_total.to_expr(), *eq_step));
        }
    }

    let (qs, final_rem) = reduce_mod_u_sq_eqs(&rem, vars, u_vars, limits)?;
    for (i, q) in qs.into_iter().enumerate() {
        if !q.is_zero() {
            ideal.push((q.to_expr(), u_eq_steps[i]));
        }
    }
    Some((ideal, final_rem))
}

pub(crate) type RootVarStepPlan = (
    Problem,
    Vec<String>,
    BTreeMap<String, String>,
    Vec<SqrtAssumpBackMap>,
);

pub(crate) type RecipStepPlan = (Problem, Vec<String>, Vec<Option<usize>>, Vec<usize>);

mod square_roots;
use square_roots::{prove_via_sqrt_var_subst, reduce_mod_u_sq_eqs};
pub(crate) use square_roots::{step_build_sqrt_var, step_compose_sqrt_var};

mod reciprocal;
use reciprocal::prove_via_general_recip_subst;
pub(crate) use reciprocal::{step_build_recip, step_compose_recip};

mod cube_roots;
use cube_roots::prove_via_cbrt_var_subst;
pub(crate) use cube_roots::{step_build_cbrt_var, step_compose_cbrt_var};

mod shift;
use shift::prove_via_linear_ineq_shift;
pub(crate) use shift::{step_build_linear_shift, step_compose_linear_shift};

mod decompose;
use decompose::{prove_via_goal_split, prove_via_subset_decomp};

mod homogeneous;
use homogeneous::prove_via_homog_ineq_relax;

mod square;
use square::prove_via_abs_square_lift;

mod rescale;
use rescale::prove_via_pos_rescale;
