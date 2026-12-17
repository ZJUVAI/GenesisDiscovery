//! Unified JSONL benchmark schema shared across deterministic baseline and future AI.

use expr::parse_relation;
use serde::{Deserialize, Serialize};
use verify::{EvidenceLevel, Problem};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Domain {
    Algebraic,
    Inequality,
    Constants,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TaskKind {
    Prove,
    Disprove,
    Relation,
    Bound,
    Equiv,
    Discover,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BenchItem {
    pub id: String,
    pub domain: Domain,
    pub task: TaskKind,
    pub variables: Vec<String>,
    pub assumptions: Vec<String>,
    pub goal: String,
    pub expected: String,
    #[serde(default)]
    pub tags: Vec<String>,
    pub source: String,
}

impl BenchItem {
    pub fn to_problem(&self) -> Result<Problem, String> {
        let mut assumptions = Vec::with_capacity(self.assumptions.len());
        for a in &self.assumptions {
            assumptions.push(
                parse_relation(a).map_err(|e| format!("item {} assumption '{a}': {e}", self.id))?,
            );
        }
        let goal = parse_relation(&self.goal)
            .map_err(|e| format!("item {} goal '{}': {e}", self.id, self.goal))?;
        Ok(Problem {
            variables: self.variables.clone(),
            assumptions,
            goal,
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ItemOutcome {
    pub id: String,
    pub domain: Domain,
    pub task: TaskKind,
    pub tags: Vec<String>,
    pub expected: String,
    pub evidence: EvidenceLevel,
    pub predicted: Option<String>,
    pub false_proof: bool,
    pub reason: Option<String>,
    pub elapsed_ms: u64,
    pub cert_steps: Option<usize>,
}
