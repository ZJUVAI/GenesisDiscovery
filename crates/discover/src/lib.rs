//! Symbolic discovery with independent evidence replay.
//!
//! Search can use the prover. Only the verifier can accept mathematical evidence.
//! The discovery crate has no dependency on the benchmark runner.
//! The engine schedules proposals against an immutable knowledge snapshot.
//! Generalization produces scoped claims and independent certificates.

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

pub mod classes;
pub mod compose;
pub mod engine;
pub mod evaluate;
pub mod evidence;
pub mod generalize;
pub mod generate;
pub mod knowledge;
pub mod migration;
pub mod pslq;
pub mod registry;
pub mod relations;
pub mod retrieve;
pub mod sparse;

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
