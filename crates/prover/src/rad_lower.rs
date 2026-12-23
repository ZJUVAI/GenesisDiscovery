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
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use proof::CertBuilder;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

use crate::terms::summands as flatten_add;
use proof::branches::lift_case_split_cert;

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

mod linear;
pub use linear::prove_sqrt_sum_via_linear_lower;

mod constraints;
pub use constraints::{prove_mixed_denom_sqrt_cauchy, prove_via_assump_sqrt_amgm};

mod factor;
pub use factor::prove_via_e2_sqrt_factor;

mod amgm;
pub use amgm::prove_radical_sum_via_amgm;

mod ratio;
pub use ratio::{prove_sqrt_ratio_strict_amgm, prove_via_sqrt3_e2_bound};

mod powers;
use powers::div_rem_by_monic_r_pow;
pub use powers::{prove_carleman_mixed_root, prove_cbrt_avg_upper_bound};

mod products;
pub use products::{prove_holder_e2_ge_3_sqrt, prove_strict_2var_sqrt_amgm};

mod pairs;
pub use pairs::{prove_sqrt_pair_sum_ge, prove_sqrt_sum_xy_lower, prove_unit_sum_xy_sqrt_third};

mod normalized;
pub use normalized::{prove_sqrt_ratio_cube_lower, prove_unit_sum_sqrt3_abc};
