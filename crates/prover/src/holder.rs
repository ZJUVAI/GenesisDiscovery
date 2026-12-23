//! Pure-L0 Hölder and Cauchy-Schwarz engines for reciprocal-radical sums `sum_i (P_i / sqrt(D_i))`:
//!
//! 1. **Lower Bound (`prove_recip_radical_via_holder`)**:
//!    Proves `sum_i (P_i / sqrt(D_i)) >= R` (or `> R`, including `R = c_R * sqrt(B)`) via the
//!    zero-cube-root pure-L0 polynomial identity:
//!    `sum_i P_i' * (prod_{j!=i} r_j') * (N_L*r_i' + 2*S*P) * (N_L*r_i' - S*P)^2 == N_L * P * (N_L^2 * M_r - S^3 * P^2)`
//!    reducing to the radical-free inequality `S^3 >= R^2 * M` (solves IMO 2001 P2, etc.!).
//!
//! 2. **Upper Bound (`prove_recip_radical_upper_via_cauchy`)**:
//!    Proves `sum_i (P_i / sqrt(D_i)) <= R` (or `< R`, including `R = c_R * sqrt(B)`) via
//!    weighted Cauchy-Schwarz:
//!    `(sum P_i / sqrt(D_i))^2 <= (sum w_i) * (sum P_i^2 / (w_i * D_i))`
//!    reducing to the radical-free rational inequality `(sum w_i) * (sum P_i^2 / (w_i * D_i)) <= R^2`.

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use proof::relocate::shift_rule;
use verify::{Homogenization, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

use crate::terms::normalized_summands as flatten_add;

/// Extract `(P, D)` from a term `P / sqrt(D)` or `(c * P) / sqrt(D)` where `P` and `D` are radical-free.
fn extract_recip_sqrt_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr)> {
    match e {
        Expr::Div(num, den) => {
            if num.has_radicals() {
                return None;
            }
            if let Expr::Call(name, args) = den.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && !args[0].has_radicals()
            {
                let p = Poly::from_expr(num, limits).ok()?;
                return Some((p, args[0].clone()));
            }
            // Also handle `P / (c * sqrt(D))` where `c` is a positive rational.
            if let Expr::Mul(a, b) = den.as_ref() {
                if let Ok(c) = a.eval_rational(&std::collections::BTreeMap::new())
                    && c.is_positive()
                    && let Expr::Call(name, args) = b.as_ref()
                    && name == "sqrt"
                    && args.len() == 1
                    && !args[0].has_radicals()
                {
                    let p = Poly::from_expr(num, limits)
                        .ok()?
                        .scale(&(BigRational::one() / c));
                    return Some((p, args[0].clone()));
                }
                if let Ok(c) = b.eval_rational(&std::collections::BTreeMap::new())
                    && c.is_positive()
                    && let Expr::Call(name, args) = a.as_ref()
                    && name == "sqrt"
                    && args.len() == 1
                    && !args[0].has_radicals()
                {
                    let p = Poly::from_expr(num, limits)
                        .ok()?
                        .scale(&(BigRational::one() / c));
                    return Some((p, args[0].clone()));
                }
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some((p, d)) = extract_recip_sqrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, d));
            }
            if !b.has_radicals()
                && let Some((p, d)) = extract_recip_sqrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, d));
            }
            None
        }
        _ => None,
    }
}

/// Recursively compute exact square `e^2` eliminating `sqrt(...)` in products/quotients
/// (e.g. `3*sqrt(3)/4 -> 27/16`, `sqrt(3)*sqrt(a*b*c*(a+b+c)) -> 3*a*b*c*(a+b+c)`, `1/sqrt(10) -> 1/10`).
fn square_expr_elim_sqrt(e: &Expr) -> Option<Expr> {
    if !e.has_radicals() {
        return Some(Expr::mk_pow(e.clone(), Expr::int(2)));
    }
    match e {
        Expr::Neg(a) => square_expr_elim_sqrt(a),
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some(args[0].clone())
        }
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            square_expr_elim_sqrt(a)?,
            square_expr_elim_sqrt(b)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            square_expr_elim_sqrt(a)?,
            square_expr_elim_sqrt(b)?,
        )),
        _ => None,
    }
}

/// Extract `(R_sq_expr, opt_rhs_sqrt_radicand)` from `other_side`.
fn extract_rhs_sq(other: &Expr) -> Option<(Expr, Option<(Expr, Expr)>)> {
    let sq = square_expr_elim_sqrt(other)?;
    if sq.has_radicals() {
        return None;
    }
    Some((sq, None))
}
use proof::branches::lift_case_split_cert;

// ---------------------------------------------------------------------------
// StepEnv Composable Subgoal & Pure-L0 Replay Exports
// ---------------------------------------------------------------------------

fn parse_optional_weights(
    weights: Option<&[String]>,
    k: usize,
    limits: PolyLimits,
) -> Option<Option<Vec<Poly>>> {
    match weights {
        None => Some(None),
        Some(ws) => {
            if ws.len() != k {
                return None;
            }
            let mut out = Vec::with_capacity(k);
            for w_str in ws {
                let e = expr::parse(w_str).ok()?;
                let p = Poly::from_expr(&e, limits).ok()?;
                if p.is_zero() {
                    return None;
                }
                out.push(p);
            }
            Some(Some(out))
        }
    }
}

mod lower;
pub use lower::prove_recip_radical_via_holder;
pub(crate) use lower::{step_build_recip_radical_holder, step_compose_recip_radical_holder};

mod upper;
pub use upper::prove_recip_radical_upper_via_cauchy;
pub(crate) use upper::{step_build_recip_radical_cauchy, step_compose_recip_radical_cauchy};

mod square;
pub use square::prove_via_square_lift;
pub(crate) use square::{step_build_square_lift, step_compose_square_lift};

mod sixth;
pub use sixth::prove_via_sixth_power_lift;
pub(crate) use sixth::{step_build_sixth_power_lift, step_compose_sixth_power_lift};

mod cube;
pub use cube::prove_recip_cuberoot_via_holder;
