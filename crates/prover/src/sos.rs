//! Pure-L0 exact rational SOS prover backed by untrusted `clarabel` SDP +
//! exact rational projection + pivoted square-root-free rational LDL^T decomposition +
//! automatic homogenization (`sum(x_i) = k` & non-strict `HomogUnit`) +
//! radical lifting with conjugate positive multipliers +
//! positive-orthant product SOS and `(sum x_i)^k` multipliers.
//! Every generated certificate is independently verified by `verify::verify_proof`.

use crate::counterexample::snap_rational;
use clarabel::solver::SupportedConeT;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use verify::{Homogenization, L0Rule, Problem, ProofCert, verify_proof};

mod sdp;
pub(crate) use sdp::solve_sdp;
pub use sdp::{Clarabel, SdpBackend};

fn repair_modes(sol: &[f64], facial: bool) -> impl Iterator<Item = i64> {
    let defaults: &[i64] = if facial {
        &[120, 1000, 10000]
    } else {
        &[-8, -12, -16, 120, 2520, 10000]
    };
    let extra = sol.len() <= 96 && crate::planner::Options::from_env().enabled("repair");
    defaults.iter().copied().chain(
        [-20, -24, 65536]
            .into_iter()
            .take(if extra { 3 } else { 0 }),
    )
}

type SosBlocks = Vec<(Option<usize>, Vec<(BigRational, Poly)>)>;

#[derive(Clone)]
pub(crate) struct WeightBlock {
    pub(crate) poly: Poly,
    /// `None` means weight `1`; `Some(step_id)` is a verified `Ge`/`Gt` step for `poly`.
    pub(crate) step_id: Option<usize>,
    pub(crate) basis: Vec<Monomial>,
}
use algebra::rational_ldlt_polys;
use algebra::rational_nullspace_basis;

mod basis;
use basis::{build_weight_blocks, eval_poly_at_ones, monomial_to_poly};
pub(crate) use basis::{gen_monomials, prune_monomial_weights_newton, rational_ldlt};

mod reduction;
pub(crate) use reduction::strip_lcm_excess_factor;
use reduction::{detect_homog_sum_eq, homogenize_with_homog_eq, reduce_mod_monomial_eqs};

mod weighted;
pub(crate) use weighted::solve_weighted_sos;

mod reconstruction;
pub(crate) use reconstruction::extract_exact_rational_sos;
use reconstruction::{exact_linear_repair_residual, snap_gram_entry};

mod facial;
use facial::{eval_poly_at_const, solve_weighted_sos_facial};

mod multipoint;
use multipoint::{
    refine_poly_bases_via_rref, solve_weighted_sos_dynamic_facial,
    solve_weighted_sos_irrational_facial, solve_weighted_sos_multipoint_facial,
    solve_weighted_sos_rref_nullspace_facial,
};

mod certificate;
pub(crate) use certificate::emit_sos_steps;

mod search;
pub(crate) use search::{
    guard_all_denominators_nested, prove_domain_obligation, try_prove_linear_farkas_in_builder,
};
pub use search::{
    prove_inequality_sos, prove_inequality_sos_no_homog, prove_via_conic_product_lp,
    prove_via_sparse_newton_sos,
};
