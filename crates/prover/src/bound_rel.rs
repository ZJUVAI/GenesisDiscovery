//! Discovery engines for POC v0.1:
//! - `bound`: estimate tightest constant `C*` in `lhs >= C` (or `lhs <= C`), snap to exact
//!   `BigRational`, prove via L0 SOS, and verify tightness witness.
//! - `relation`: determine exact relation (`=`, `>=`, `<=`, `>`, `<`, or `incomparable`)
//!   backed by L0 proofs or exact counterexamples.

use crate::counterexample::{find_counterexample, snap_rational};
use crate::strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};
use expr::{Expr, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::collections::BTreeMap;
use verify::{EvidenceLevel, Problem};

/// Solve a `bound` discovery problem where `goal` has unknown symbol `C` on the RHS
/// (e.g., `a/(b+c) + b/(c+a) + c/(a+b) >= C`).
pub fn solve_bound(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> BoundOutcome {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return BoundOutcome {
            constant: None,
            proof: None,
            witness: None,
            evidence: EvidenceLevel::Unknown,
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    // Collect candidate exact constants `C*` by evaluating `lhs` at canonical symmetric/witness points.
    let n = problem.variables.len();
    let mut candidates: Vec<(BigRational, BTreeMap<String, BigRational>)> = Vec::new();
    let sym_val = if problem
        .assumptions
        .iter()
        .any(|a| a.op == RelOp::Eq && a.to_string().contains("+"))
    {
        BigRational::new(BigInt::from(1), BigInt::from(n.max(1) as i64))
    } else {
        BigRational::from_integer(BigInt::from(1))
    };
    let sym_pt: BTreeMap<String, BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), sym_val.clone()))
        .collect();
    if let Ok(val) = problem.goal.lhs.eval_rational(&sym_pt) {
        candidates.push((val, sym_pt));
    }

    // Also evaluate at a few f64 samples to catch non-symmetric infimums.
    let mut f64_best: Option<f64> = None;
    for k in 1..=20 {
        let mut env = BTreeMap::new();
        for (i, v) in problem.variables.iter().enumerate() {
            let x = if i == 0 { k as f64 } else { 1.0 };
            env.insert(v.clone(), x);
        }
        if let Some(val) = problem.goal.lhs.eval_f64(&env) {
            f64_best = Some(match (f64_best, problem.goal.op) {
                (None, _) => val,
                (Some(b), RelOp::Ge | RelOp::Gt) => b.min(val),
                (Some(b), _) => b.max(val),
            });
        }
    }
    if let Some(b) = f64_best
        && let Some(r) = snap_rational(b, 100)
        && !candidates.iter().any(|(c, _)| c == &r)
    {
        candidates.push((r, BTreeMap::new()));
    }

    for (cand, witness) in candidates {
        let mut sub = BTreeMap::new();
        sub.insert("C".to_string(), Expr::Num(cand.clone()));
        let inst_problem = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: problem.goal.lhs.substitute(&sub),
                op: problem.goal.op,
                rhs: problem.goal.rhs.substitute(&sub),
            },
        };
        if let SolveOutcome::Proved(cert) = strategy.solve(&inst_problem, config) {
            return BoundOutcome {
                constant: Some(cand),
                proof: Some(cert),
                witness: (!witness.is_empty()).then_some(witness),
                evidence: EvidenceLevel::Proved,
                reason: None,
            };
        }
    }

    BoundOutcome {
        constant: None,
        proof: None,
        witness: None,
        evidence: EvidenceLevel::Unknown,
        reason: Some("bound_not_proved".to_string()),
    }
}

/// Solve a `relation` prediction task between `problem.goal.lhs` and `problem.goal.rhs`.
pub fn solve_relation(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> RelationOutcome {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return RelationOutcome {
            relation: None,
            evidence: EvidenceLevel::Unknown,
            proofs: vec![],
            counterexamples: vec![],
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    let make_prob = |op: RelOp| Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: problem.goal.lhs.clone(),
            op,
            rhs: problem.goal.rhs.clone(),
        },
    };

    // 1. Test equality `=`.
    if let SolveOutcome::Proved(cert) = strategy.solve(&make_prob(RelOp::Eq), config) {
        return RelationOutcome {
            relation: Some("=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 2. Test `>=` and `<=` via prover + counterexamples.
    let ge_prob = make_prob(RelOp::Ge);
    let le_prob = make_prob(RelOp::Le);

    if let SolveOutcome::Proved(cert) = strategy.solve(&ge_prob, config) {
        return RelationOutcome {
            relation: Some(">=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![cert],
            counterexamples: vec![],
            reason: None,
        };
    }
    if let SolveOutcome::Proved(cert) = strategy.solve(&le_prob, config) {
        return RelationOutcome {
            relation: Some("<=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 3. If both `>=` and `<=` have exact counterexamples, then `lhs` and `rhs` are provably incomparable!
    if let (Some(ce_ge), Some(ce_le)) = (
        find_counterexample(&ge_prob, config.max_counterexample_samples),
        find_counterexample(&le_prob, config.max_counterexample_samples),
    ) {
        return RelationOutcome {
            relation: Some("incomparable".to_string()),
            evidence: EvidenceLevel::Disproved,
            proofs: vec![],
            counterexamples: vec![ce_ge, ce_le],
            reason: None,
        };
    }

    RelationOutcome {
        relation: None,
        evidence: EvidenceLevel::Unknown,
        proofs: vec![],
        counterexamples: vec![],
        reason: Some("relation_undetermined".to_string()),
    }
}
