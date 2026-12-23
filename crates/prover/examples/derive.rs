//! Write a certificate to stdout and search statistics to stderr.
use expr::{
    analysis::Limit,
    logic::Statement,
    objects::{Gram, Identity},
};
use prover::{
    ProverConfig,
    engine::{self, Standard},
    partition,
    planner::SearchBudget,
};
use std::{env, fs, io};
use verify::{Problem, optimum::Witness};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let mode = args.next().ok_or("missing derivation mode")?;
    let bytes = fs::read(args.next().ok_or("missing statement")?)?;
    let config = ProverConfig::default();
    let budget = SearchBudget {
        depth: 24,
        ..Default::default()
    };
    match mode.as_str() {
        "identity" => {
            let s: Identity = serde_json::from_slice(&bytes)?;
            let c = engine::derive(&s, &Standard::default(), &config, &budget).ok_or("unknown")?;
            serde_json::to_writer(io::stdout(), &c)?;
        }
        "gram" => {
            let m: Gram = serde_json::from_slice(&bytes)?;
            serde_json::to_writer(
                io::stdout(),
                &prover::gram::prove(&m, &config, &budget).ok_or("unknown")?,
            )?;
        }
        "limit" => {
            let s: Limit = serde_json::from_slice(&bytes)?;
            serde_json::to_writer(
                io::stdout(),
                &prover::theory::limit(&s, &config, &budget).ok_or("unknown")?,
            )?;
        }
        "eliminate" | "real" => {
            let s: Statement = serde_json::from_slice(&bytes)?;
            let g = verify::logic::Goal::new(&s).ok_or("invalid statement")?;
            if mode == "eliminate" {
                serde_json::to_writer(
                    io::stdout(),
                    &verify::real::eliminate(&g).ok_or("unknown")?,
                )?;
            } else {
                let policy = engine::Registry {
                    modules: vec![&prover::theory::RealClosedField],
                    fallback: &Standard::default(),
                };
                serde_json::to_writer(
                    io::stdout(),
                    &engine::derive(&s, &policy, &config, &budget).ok_or("unknown")?,
                )?;
            }
        }
        "logic" => {
            let s: Statement = serde_json::from_slice(&bytes)?;
            let witnesses = args.map(|x| expr::parse(&x)).collect::<Result<_, _>>()?;
            let (c, stats) = engine::prove(&s, &Standard { witnesses }, &config, &budget);
            eprintln!("{}", serde_json::to_string(&stats)?);
            serde_json::to_writer(io::stdout(), &c.ok_or("unknown")?)?;
        }
        "optimum" => {
            let p: Problem = serde_json::from_slice(&bytes)?;
            let cert = if let Some(path) = args.next() {
                let w: Witness = serde_json::from_slice(&fs::read(path)?)?;
                engine::optimum(&p, w, &config, &budget)
            } else {
                engine::sharp(&p, &config, &budget)
            };
            serde_json::to_writer(io::stdout(), &cert.ok_or("unknown")?)?;
        }
        "cells" => {
            let p: Problem = serde_json::from_slice(&bytes)?;
            let (c, v) = partition::decide(&p).ok_or("unknown")?;
            eprintln!("{v:?}");
            serde_json::to_writer(io::stdout(), &c)?;
        }
        _ => return Err("invalid derivation mode".into()),
    }
    Ok(())
}
