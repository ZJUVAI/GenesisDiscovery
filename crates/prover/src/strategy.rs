//! Prover strategy trait (future AI hook) and structured outcome types.

use expr::Expr;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use verify::{CounterexampleCert, EvidenceLevel, Problem, ProofCert};

fn default_multistep_depth() -> u8 {
    2
}

fn default_solve_time_ms() -> u64 {
    60_000
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProverConfig {
    pub max_counterexample_samples: usize,
    pub max_multiplier_degree: u32,
    pub max_sos_degree: u32,
    pub max_sos_vars: usize,
    #[serde(default = "default_multistep_depth")]
    pub max_multistep_depth: u8,
    /// Cooperative per-problem total time budget in milliseconds (`0` disables the budget).
    /// When exceeded, remaining tactics are skipped cleanly without hard interruption.
    #[serde(default = "default_solve_time_ms")]
    pub max_solve_time_ms: u64,
}

impl Default for ProverConfig {
    fn default() -> Self {
        Self {
            max_counterexample_samples: 2048,
            max_multiplier_degree: 2,
            max_sos_degree: 8,
            max_sos_vars: 6,
            max_multistep_depth: 2,
            max_solve_time_ms: default_solve_time_ms(),
        }
    }
}

#[derive(Debug, Clone)]
pub enum SolveOutcome {
    Proved(ProofCert),
    Disproved(CounterexampleCert),
    Unknown { reason: String },
}

impl SolveOutcome {
    pub fn evidence(&self) -> EvidenceLevel {
        match self {
            Self::Proved(_) => EvidenceLevel::Proved,
            Self::Disproved(_) => EvidenceLevel::Disproved,
            Self::Unknown { .. } => EvidenceLevel::Unknown,
        }
    }
}

#[derive(Debug, Clone)]
pub struct BoundOutcome {
    pub constant: Option<Expr>,
    pub proof: Option<ProofCert>,
    pub witness: Option<BTreeMap<String, BigRational>>,
    pub evidence: EvidenceLevel,
    pub reason: Option<String>,
}

#[derive(Debug, Clone)]
pub struct RelationOutcome {
    pub relation: Option<String>,
    pub evidence: EvidenceLevel,
    pub proofs: Vec<ProofCert>,
    pub counterexamples: Vec<CounterexampleCert>,
    pub reason: Option<String>,
}

/// Strategy hook for plugging in deterministic heuristics today and AI (MCTS/GNN/LLM) later.
pub trait Strategy: Send + Sync {
    fn name(&self) -> &'static str;
    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome;
}
