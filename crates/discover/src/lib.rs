//! Leak-free mathematical knowledge discovery engine (equations, constants, and inequalities).
//!
//! Strictly separated from `verify` (the sole trusted L0 kernel) and `prover`:
//! - `l1`: L1 reusable lemma discovery from L0 axioms (`library/l1_lemmas.jsonl`).
//! - `parametric`: Parametric sharp-constant inequality family discovery.
//! - `evo`: Conjecture-Refutation evolutionary search (Pipeline 4.1) & multi-zero SOS
//!   certificate-first synthesis (Pipeline 4.2) with multi-dimensional interestingness scoring.

pub mod evo;
pub mod l1;
pub mod parametric;
pub mod synth_data;

pub use evo::{
    EvoDiscoveryBudget, EvoDiscoveryStats, EvoInequality, discover_evo_inequalities,
    save_evo_inequalities,
};
pub use l1::{
    DiscoveryBudget, DiscoveryStats, L1Lemma, discover_l1_lemmas, discover_l1_lemmas_with_stats,
    save_l1_lemmas,
};
pub use parametric::{ParametricCandidate, ParametricDiscoveryBudget, discover_parametric_bounds};
pub use synth_data::{SynthStats, SynthTrace, generate_synth_dataset};

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
