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
    let planner_only = match std::env::args().nth(1).as_deref() {
        Some("--planner-only") => true,
        None => false,
        _ => return Err("usage: trace_search [--planner-only]".into()),
    };
    let options = prover::planner::Options::from_env();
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
        if planner_only {
            let start = std::time::Instant::now();
            let (cert, stats) = prover::planner::prove(&p, &ProverConfig::default(), &options);
            let elapsed = start.elapsed().as_micros();
            if let Some(c) = &cert {
                p.check_proof(c, PolyLimits::default())?;
            }
            println!(
                "{}",
                json!({"id":row.id,"stats":stats,"elapsed_us":elapsed,
                "evidence":if cert.is_some(){"proved"}else{"unknown"}})
            );
            continue;
        }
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
                "rejected_candidate":t.rejected_candidate,"sos":e})
            })
            .collect();
        println!(
            "{}",
            json!({"id":row.id,"evidence":out.evidence(),"reason":reason,"attempts":steps})
        );
    }
    Ok(())
}
