//! CLI and parallel competition-level benchmark runner.

mod runner;
mod schema;

use clap::{Parser, Subcommand};
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Parser)]
#[command(name = "bench", about = "GenesisDiscovery v2 benchmark runner")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Print crate versions and exit.
    Doctor,
    /// Validate that all JSONL benchmark files parse cleanly into ASTs.
    Validate { path: PathBuf },
    /// Run a benchmark suite in parallel (capped at 48 threads).
    Run {
        path: PathBuf,
        #[arg(long, default_value_t = 16)]
        threads: usize,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        traces: Option<PathBuf>,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Commands::Doctor => {
            println!(
                "expr={} verify={} prover={}",
                expr::version(),
                verify::version(),
                prover::version()
            );
            ExitCode::SUCCESS
        }
        Commands::Validate { path } => match runner::load_items(&path) {
            Ok(items) => match runner::validate_items(&items) {
                Ok(()) => {
                    println!("Validated {} items in {}", items.len(), path.display());
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("Validation error: {e}");
                    ExitCode::FAILURE
                }
            },
            Err(e) => {
                eprintln!("Load error: {e}");
                ExitCode::FAILURE
            }
        },
        Commands::Run {
            path,
            threads,
            out,
            traces,
        } => {
            let items = match runner::load_items(&path) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("Load error: {e}");
                    return ExitCode::FAILURE;
                }
            };
            if let Err(e) = runner::validate_items(&items) {
                eprintln!("Validation error: {e}");
                return ExitCode::FAILURE;
            }
            let outcomes = match runner::run_benchmark(&items, threads, runner::baseline_solve) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("Run error: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let report = runner::render_scoreboard(&outcomes);
            print!("{report}");
            if let Some(out_path) = out {
                if let Some(parent) = out_path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                if let Err(e) = fs::write(&out_path, &report) {
                    eprintln!("Failed to write scoreboard {}: {e}", out_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(trace_path) = traces {
                if let Some(parent) = trace_path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let mut buf = String::new();
                for o in &outcomes {
                    if let Ok(line) = serde_json::to_string(o) {
                        buf.push_str(&line);
                        buf.push('\n');
                    }
                }
                if let Err(e) = fs::write(&trace_path, buf) {
                    eprintln!("Failed to write traces {}: {e}", trace_path.display());
                    return ExitCode::FAILURE;
                }
            }
            let false_proofs = outcomes.iter().filter(|o| o.false_proof).count();
            if false_proofs > 0 {
                eprintln!("SOUNDNESS FAILURE: {false_proofs} false proofs detected!");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
    }
}
