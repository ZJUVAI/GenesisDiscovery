//! Untrusted baseline prover and Strategy trait (future AI hook).
//! Every `Proved` or `Disproved` result is independently verified by `verify`.

pub mod bound_rel;
pub mod counterexample;
pub mod sos;
pub mod strategy;

pub use bound_rel::{solve_bound, solve_relation};
pub use counterexample::find_counterexample;
pub use strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};

use egraph::prove_equality_cert;
use expr::{PolyLimits, RelOp};
use verify::Problem;

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

/// Deterministic POC v0.1 baseline strategy:
/// 1. Reject transcendental expressions cleanly.
/// 2. Fast exact-verified counterexample search.
/// 3. Equality proving via `egraph` + exact polynomial ideal reduction.
/// 4. Inequality proving via pure-L0 SOS (`clarabel` SDP + rational LDL^T + positive-orthant weights).
#[derive(Debug, Default, Clone, Copy)]
pub struct BaselineStrategy;

impl Strategy for BaselineStrategy {
    fn name(&self) -> &'static str {
        "baseline_l0_v0"
    }

    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
            return SolveOutcome::Unknown {
                reason: "transcendental_unsupported".to_string(),
            };
        }

        // Step 1: fast numerical counterexample search (verified by `verify::verify_counterexample`).
        if let Some(ce) = find_counterexample(problem, config.max_counterexample_samples) {
            return SolveOutcome::Disproved(ce);
        }

        let limits = PolyLimits::default();

        // Step 2: equality proving via `egraph` / exact polynomial ideal reduction.
        if problem.goal.op == RelOp::Eq {
            if let Some(cert) = prove_equality_cert(problem, limits) {
                return SolveOutcome::Proved(cert);
            }
            return SolveOutcome::Unknown {
                reason: "equality_not_proved".to_string(),
            };
        }

        // Step 3: pure-L0 SOS proving (with radical lift, denominator guards, positive-orthant
        // product weights, and `(sum x_i)^k` multipliers).
        if let Some(cert) = sos::prove_inequality_sos(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }

        let reason = if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
            "radical_not_sos".to_string()
        } else {
            "non_sos_or_high_degree".to_string()
        };
        SolveOutcome::Unknown { reason }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    use verify::{verify_counterexample, verify_proof};

    #[test]
    fn prove_nesbitt_pure_l0() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a/(b + c) + b/(c + a) + c/(a + b) >= 3/2")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Proved(cert) => {
                verify_proof(&problem, &cert, PolyLimits::default())?;
            }
            other => panic!("expected Nesbitt to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_schur_deg3_pure_l0() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a*(a - b)*(a - c) + b*(b - c)*(b - a) + c*(c - a)*(c - b) >= 0")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Proved(cert) => {
                verify_proof(&problem, &cert, PolyLimits::default())?;
            }
            other => panic!("expected Schur deg 3 to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn disprove_near_true_nesbitt() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a/(b + c) + b/(c + a) + c/(a + b) >= 151/100")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Disproved(ce) => {
                verify_counterexample(&problem, &ce)?;
            }
            other => panic!("expected false Nesbitt to be disproved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_constrained_cubic_via_auto_homog() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("a^3 + b^3 + c^3 >= 1/9")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected constrained cubic to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_nonstrict_schur_via_homog_origin() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
            ],
            goal: parse_relation("a*(a - b)*(a - c) + b*(b - c)*(b - a) + c*(c - a)*(c - b) >= 0")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected non-strict Schur to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_radical_am_gm_via_conjugate_multiplier() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a >= 0")?, parse_relation("b >= 0")?],
            goal: parse_relation("(a + b)/2 >= sqrt(a*b)")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected radical AM-GM to be proved, got {other:?}"),
        }
        Ok(())
    }
}
