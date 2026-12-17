//! Discovery engines for POC v0.1:
//! - `bound`: estimate tightest constant `C*` in `lhs >= C` (or `lhs <= C`), snap to exact
//!   `BigRational`, prove via L0 SOS, and verify tightness witness.
//! - `relation`: determine exact relation (`=`, `>=`, `<=`, `>`, `<`, or `incomparable`)
//!   backed by L0 proofs or exact counterexamples.

use crate::counterexample::find_counterexample;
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

    // Collect candidate exact constants `C*` by evaluating `lhs` at canonical symmetric & boundary witness points.
    let n = problem.variables.len();
    let mut trial_points: Vec<Vec<BigRational>> = Vec::new();
    let r = |num: i64, den: i64| BigRational::new(BigInt::from(num), BigInt::from(den));
    let n_i = n.max(1) as i64;
    // 1. Symmetric points: (k/n, ..., k/n) and (k, ..., k).
    for k in [1i64, 2, 3, 4, n_i, 2 * n_i] {
        trial_points.push(vec![r(k, n_i); n]);
    }
    for k in [0i64, -1, 1, 2] {
        trial_points.push(vec![r(k, 1); n]);
    }
    // 2. Boundary points: (c, 0, ..., 0) and (c, c, 0, ..., 0) for common constraint scales.
    for c in [1i64, 2, 3, 4] {
        let mut p1 = vec![r(0, 1); n];
        if n >= 1 {
            p1[0] = r(c, 1);
            trial_points.push(p1);
        }
        if n >= 2 {
            let mut p2 = vec![r(0, 1); n];
            p2[0] = r(c, 2);
            p2[1] = r(c, 2);
            trial_points.push(p2);
            let mut p3 = vec![r(0, 1); n];
            p3[0] = r(c, 1);
            p3[1] = r(c, 1);
            trial_points.push(p3);
        }
    }

    let mut candidates: Vec<(BigRational, BTreeMap<String, BigRational>)> = Vec::new();
    for raw in trial_points {
        let pt: BTreeMap<String, BigRational> =
            problem.variables.iter().cloned().zip(raw).collect();
        // Check that `pt` satisfies all assumptions exactly!
        let feasible = problem.assumptions.iter().all(|a| {
            let (Ok(lv), Ok(rv)) = (a.lhs.eval_rational(&pt), a.rhs.eval_rational(&pt)) else {
                return false;
            };
            match a.op {
                RelOp::Eq => lv == rv,
                RelOp::Ge => lv >= rv,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv,
                RelOp::Lt => lv < rv,
                RelOp::Ne => lv != rv,
            }
        });
        if feasible
            && let Ok(c_val) = problem.goal.lhs.eval_rational(&pt)
            && !candidates.iter().any(|(c, _)| c == &c_val)
        {
            candidates.push((c_val, pt));
        }
    }
    // Sort candidates so tightest (smallest for `>=`, largest for `<=`) is tried first, and cap to top 2!
    match problem.goal.op {
        RelOp::Ge | RelOp::Gt => candidates.sort_by(|a, b| a.0.cmp(&b.0)),
        RelOp::Le | RelOp::Lt => candidates.sort_by(|a, b| b.0.cmp(&a.0)),
        _ => {}
    }
    candidates.truncate(2);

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
                witness: Some(witness),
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
