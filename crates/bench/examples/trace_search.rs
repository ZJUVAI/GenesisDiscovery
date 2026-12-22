//! Read real proof goals from JSONL on standard input. Ignore reference answers.
//! Bound and relation selection tasks need their own outer search.
use expr::{PolyLimits, parse_relation};
use prover::{BaselineStrategy, ProverConfig, SolveOutcome};
use serde::Deserialize;
use serde_json::json;
use std::io::{self, BufRead};
use verify::Problem;

#[derive(Deserialize)]
struct Input {
    id: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
    task: Option<String>,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let row: Input = serde_json::from_str(&line?)?;
        if !matches!(
            row.task.as_deref(),
            None | Some("prove" | "equiv" | "disprove")
        ) {
            return Err("expected a real proof or disproof goal".into());
        }
        let p = Problem {
            variables: row.variables,
            assumptions: row
                .assumptions
                .iter()
                .map(|r| parse_relation(r))
                .collect::<Result<_, _>>()?,
            goal: parse_relation(&row.goal)?,
        };
        let (out, trace) = BaselineStrategy.solve_traced(&p, &ProverConfig::default());
        let mut reason = None;
        match &out {
            SolveOutcome::Proved(c) => {
                p.check_proof(c, PolyLimits::default())?;
            }
            SolveOutcome::Disproved(c) => {
                p.check_counterexample(c)?;
            }
            SolveOutcome::Unknown { reason: r } => reason = Some(r),
        }
        let steps: Vec<_> = trace
            .iter()
            .map(|t| {
                let e = t.sos_events;
                json!({"tactic":t.tactic,"elapsed_us":t.elapsed.as_micros(),"accepted":t.accepted,
                "rejected_candidate":t.rejected_candidate,"sos":{"size_limit":e.size_limit,
                "missing_guard":e.missing_guard,"numerical_failure":e.numerical_failure,
                "exact_reconstruction_failure":e.exact_reconstruction_failure}})
            })
            .collect();
        println!(
            "{}",
            json!({"id":row.id,"evidence":out.evidence(),"reason":reason,"attempts":steps})
        );
    }
    Ok(())
}
