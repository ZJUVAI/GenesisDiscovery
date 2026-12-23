//! A search session owns verified facts. Scope includes variable declarations
//! and ordered assumptions because L0 certificates refer to their indices.
use crate::{ProverConfig, SolveOutcome, Strategy};
use expr::{PolyLimits, Relation};
use std::sync::Mutex;
use verify::{Problem, ProofCert, VerifiedProof};

#[derive(Default)]
pub struct FactStore {
    entries: Vec<(Problem, ProofCert)>,
    steps: usize,
}
impl FactStore {
    pub fn get(&self, problem: &Problem) -> Option<&ProofCert> {
        self.entries
            .iter()
            .rev()
            .find(|(p, _)| p == problem)
            .map(|(_, c)| c)
    }
    pub fn in_scope<'a>(
        &'a self,
        p: &'a Problem,
    ) -> impl Iterator<Item = (&'a Relation, &'a ProofCert)> {
        self.entries
            .iter()
            .filter(move |(q, _)| q.variables == p.variables && q.assumptions == p.assumptions)
            .map(|(q, c)| (&q.goal, c))
    }
    fn derive(&self, p: &Problem) -> Option<ProofCert> {
        let lim = PolyLimits::default();
        for (goal, cert) in self.in_scope(p).take(4) {
            if !cert.radical_lifts.is_empty() || cert.homogenization.is_some() {
                continue;
            }
            let action = crate::step_env::StepAction::AddLemma {
                lemma: goal.to_string(),
            };
            let Ok(plan) = crate::step_env::Reduction::plan(p, &action) else {
                continue;
            };
            let [lemma, child] = plan.subgoals() else {
                continue;
            };
            if lemma.goal != *goal {
                continue;
            }
            let Some(next) = proof::prove_order_cert(child, lim) else {
                continue;
            };
            if let Ok(result) = plan.compose(&[cert.clone(), next], lim)
                && p.check_proof(&result, lim).is_ok()
            {
                return Some(result);
            }
        }
        None
    }

    pub fn insert(&mut self, verified: VerifiedProof<'_>) -> bool {
        let (p, c) = (verified.goal(), verified.certificate());
        if self.entries.len() >= 128
            || c.case_split.is_some()
            || self.steps + c.steps.len() > 16384
            || self.get(p).is_some()
        {
            return false;
        }
        self.steps += c.steps.len();
        self.entries.push((p.clone(), c.clone()));
        true
    }
}
#[derive(Default)]
pub struct SearchSession {
    facts: Mutex<FactStore>,
    hits: std::sync::atomic::AtomicUsize,
}
impl SearchSession {
    pub(crate) fn cached(&self, p: &Problem) -> Option<ProofCert> {
        let facts = self.facts.lock().ok()?;
        let c = facts.get(p).cloned().or_else(|| facts.derive(p))?;
        self.hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Some(c)
    }
    pub(crate) fn remember(&self, p: &Problem, c: &ProofCert) {
        if let Ok(v) = p.check_proof(c, PolyLimits::default())
            && let Ok(mut f) = self.facts.lock()
        {
            f.insert(v);
        }
    }
    pub fn hits(&self) -> usize {
        self.hits.load(std::sync::atomic::Ordering::Relaxed)
    }
    pub(crate) fn run(
        &self,
        p: &Problem,
        config: &ProverConfig,
        trace: Option<&mut Vec<crate::search::Attempt>>,
    ) -> SolveOutcome {
        if let Some(c) = self.cached(p) {
            return SolveOutcome::Proved(c);
        }
        let out = crate::engine::arithmetic(self, p, config, false, false, trace);
        if let SolveOutcome::Proved(c) = &out {
            self.remember(p, c)
        }
        out
    }
}
impl Strategy for SearchSession {
    fn name(&self) -> &'static str {
        "v6"
    }
    fn solve(&self, p: &Problem, config: &ProverConfig) -> SolveOutcome {
        self.run(p, config, None)
    }
}

impl SearchSession {
    /// Solve a checked decomposition. Each child has its own ordered scope.
    pub fn solve_action(
        &self,
        p: &Problem,
        action: &crate::step_env::StepAction,
        cfg: &ProverConfig,
    ) -> Result<ProofCert, String> {
        let cert =
            crate::engine::solve_action(self, p, action, cfg).ok_or("reduction did not close")?;
        self.remember(p, &cert);
        Ok(cert)
    }
}
