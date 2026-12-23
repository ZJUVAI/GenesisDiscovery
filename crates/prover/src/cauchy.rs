//! Pure-L0 Titu's Lemma (Cauchy-Schwarz in Engel Form) Rational Sum Reduction.
//!
//! For any rational sum inequality `sum_{i=1}^k (N_i / D_i) >= R` (or `R <= sum_i (N_i / D_i)`)
//! with `D_i > 0` and `N_i >= 0` (or `> 0`), rewrites each term as `P_i^2 / Q_i` (`Q_i > 0`),
//! reduces the `k`-denominator sum to the single-denominator inequality
//! `(sum_i P_i)^2 / (sum_i Q_i) >= R`, solves the reduced inequality via pure-L0 SOS,
//! and inline-expands the exact Lagrange / Titu identity:
//!   `(sum Q_i) * (sum P_i^2 * prod_{m!=i} Q_m) - (sum P_i)^2 * prod Q_i`
//!   `= sum_{i<j} (P_i Q_j - P_j Q_i)^2 * prod_{m!=i,j} Q_m >= 0`
//! into a 100% pure-L0 `verify::ProofCert` verified by `verify::verify_proof`.

use crate::buffalo::prove_via_buffalo_way;
use crate::sos::prove_inequality_sos;
use crate::subst::prove_via_prod_one_param;
use crate::terms::flatten_add;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{One, Signed};
use proof::CertBuilder;
use proof::branches::lift_case_split_cert;
use proof::relocate::remap_rule;
use proof::relocate::shift_rule;
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

/// Fast numerical falsification check on `reduced_prob` to avoid wasting SDP calls on false reductions.
fn quick_numeric_check(problem: &Problem) -> bool {
    crate::counterexample::find_counterexample(problem, 64).is_none()
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;

    #[test]
    fn test_weighted_radical_cauchy_targets() -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        let p137 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("sqrt((2*a)/(a+b))+sqrt((2*b)/(b+c))+sqrt((2*c)/(c+a)) <= 3")?,
        };
        let c137 = prove_radical_sum_via_cauchy(&p137, 2, 8, 4, limits);
        assert!(c137.is_some());

        let p52 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("a < 1")?,
                parse_relation("b > 0")?,
                parse_relation("b < 1")?,
                parse_relation("c > 0")?,
                parse_relation("c < 1")?,
            ],
            goal: parse_relation("sqrt(a*b*c)+sqrt((1-a)*(1-b)*(1-c)) < 1")?,
        };
        let c52 = prove_radical_sum_via_cauchy(&p52, 2, 8, 4, limits);
        assert!(c52.is_some());
        Ok(())
    }
}

mod titu;
pub use titu::{prove_via_complement_titu, prove_via_titu_cauchy};
pub(crate) use titu::{step_build_titu, step_compose_titu};

mod radical;
pub use radical::prove_radical_sum_via_cauchy;
pub(crate) use radical::{step_build_radical_cauchy, step_compose_radical_cauchy};

mod factors;
use factors::{
    exact_mul_quotient, exact_poly_sqrt, extract_poly_sqrt_term, flatten_mul,
    minimal_monomial_square_factor,
};

mod reverse;
pub use reverse::prove_via_reverse_am_gm;
pub(crate) use reverse::{step_build_reverse_amgm, step_compose_reverse_amgm};

mod denominator;
pub use denominator::prove_via_denom_pow_amgm;

mod reciprocal;
pub use reciprocal::{prove_denom_quad_lower_cauchy, prove_via_cyclic_recip_pair};

mod shifted;
pub use shifted::{prove_recip_sum_ge_1_cauchy, prove_shifted_weighted_nesbitt};

mod cyclic;
pub use cyclic::{prove_4var_cyclic_cubic_denom, prove_5var_cyclic_unit_prod_cauchy};

mod products;
pub use products::{prove_abc_ge_1_recip_pow432, prove_e2_3_recip_quad_sum};
