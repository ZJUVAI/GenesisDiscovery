//! Automatic Local Tangent-Line Discovery & Additive Decomposition Prover (100% pure L0).
//!
//! For separable/symmetric constrained inequalities `sum_i f(x_i) >= C` (or `<= C`) under
//! `sum_i x_i = S` (or `sum_i x_i^2 = S`), discovers the exact rational tangent line
//! `a * x + b` (or `a * x^2 + b`) at the equality point `x_0`, proves the TINY 1-variable
//! inequality `f(t) >= a*t + b` via pure-L0 SOS, instantiates it for each variable `x_i`,
//! sums them via `AddNonNeg`, and cancels `sum_i (a*x_i + b) - C` via `PolyIdentity`.
//! Works for high-degree rational & radical expressions in 3, 4, 5+ variables!

use crate::counterexample::snap_rational;
use crate::sos::prove_inequality_sos;
use crate::terms::flatten_add;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

mod linear;
pub use linear::prove_via_tangent_line;

mod symmetric;
use symmetric::{prove_via_e2_tangent_line, prove_via_prod_one_pairwise};

mod cyclic;
pub use cyclic::prove_via_cyclic_telescoping;

mod pairwise;
pub use pairwise::prove_via_abcd_pairwise_collapse;

mod constrained;
pub use constrained::prove_via_constrained_pairwise_tangent;
