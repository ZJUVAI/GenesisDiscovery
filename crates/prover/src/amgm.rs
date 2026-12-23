//! Pure-L0 Factorwise Weighted AM-GM Engine (`prove_via_factor_amgm`).
//!
//! Proves positive-orthant inequalities of the form
//!   `prod_{j=1}^m (A_j + B_j) >= C * M`  (or `<=` reversed, and strict `>` / `<`)
//! where each `A_j, B_j` is a positive monomial and `M` is a monomial, by finding exact
//! integer weights `(p_j, q_j)` with `p_j + q_j = L` (`L in 2..=8`) such that:
//!   `(A_j + B_j)^L >= (L^L / (p_j^{p_j} q_j^{q_j})) * A_j^{p_j} * B_j^{q_j}`
//! holds via the exact pure-L0 polynomial identity
//!   `(A_j + B_j)^L - K_j * A_j^{p_j} * B_j^{q_j} = (q_j * A_j - p_j * B_j)^2 * Q_pos(A_j, B_j)`
//! (every coefficient of `Q_pos` is strictly positive!).
//!
//! Runs in < 1 ms with zero SDP. Uses direct power multiplication when `m * L <= 20`, and a
//! low-degree pairwise `RadicalLift` binary tree when `m * L > 20` (staying well within `max_degree = 24`).

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

#[derive(Clone)]
struct BinomialFactor {
    c1: BigRational,
    m1: Monomial,
    c2: BigRational,
    m2: Monomial,
    poly: Poly,
}

mod factors;
pub use factors::prove_via_factor_amgm;
use factors::{extract_factors, pow_bigrat};

mod univariate;
pub use univariate::prove_via_univar_factor_bound;
use univariate::{geom_sum_poly, prove_geom_sum_pos};

mod weighted;
pub use weighted::{prove_e2_weighted_recip_amgm, prove_s_p_ge_e2_recip_bound};

mod cyclic;
pub use cyclic::{
    prove_4var_cyclic_cube_prod, prove_abc_ge_1_cyclic_linear_shift, prove_unit_sum_deg5_factor_sos,
};

mod products;
pub use products::{prove_2var_quad_shift_prod, prove_abc_ge_1_recip_prod_27_8};
