//! CLI and parallel competition-level benchmark runner.

mod coverage;
mod pcf_runner;
mod runner;
mod schema;
mod suites;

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
    /// Inspect all seven suites. With --out-dir, solve all tasks and replay each certificate.
    Suites {
        path: PathBuf,
        #[arg(long)]
        out_dir: Option<PathBuf>,
        #[arg(long, default_value_t = 16)]
        threads: usize,
        /// Per-problem cooperative time budget in seconds (`0` disables the budget).
        #[arg(long, default_value_t = 60)]
        timeout: u64,
    },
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
        /// Write solved items with full replayable certificates to `<dir>/<suite>_solution.jsonl.gz`.
        #[arg(long)]
        solutions_dir: Option<PathBuf>,
        #[arg(long)]
        minimal_leaf: bool,
        /// Per-problem cooperative time budget in seconds (`0` disables the budget).
        #[arg(long, default_value_t = 60)]
        timeout: u64,
    },
    /// Independently replay every saved certificate in a `<suite>_solution.jsonl[.gz]` file through `verify`.
    Replay { solution_file: PathBuf },
    /// Run leak-free L1 lemma discovery (zero benchmark access) and save L0-verified lemmas.
    Discover {
        #[arg(long, default_value = "library/l1_lemmas.jsonl")]
        out: PathBuf,
    },
    /// Run Suite 3 (Constants & PCF) symbolic benchmark in parallel.
    PcfRun {
        path: PathBuf,
        #[arg(long, default_value_t = 16)]
        threads: usize,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        solutions: Option<PathBuf>,
    },
    /// Independently replay every saved Suite 3 PCF solution through `verify::pcf`.
    PcfReplay { solution_file: PathBuf },
    /// Run leak-free PCF constant discovery (zero benchmark access).
    PcfDiscover {
        #[arg(long, default_value = "library/discovered_pcfs.jsonl")]
        out: PathBuf,
    },
    /// Run leak-free parametric sharp-constant inequality discovery (3-5 vars, literature-check-ready).
    NovelDiscover {
        #[arg(long, default_value = "library/parametric_candidates.jsonl")]
        out: PathBuf,
        #[arg(long, default_value_t = 40)]
        max_candidates: usize,
    },
    /// Run leak-free evolutionary Conjecture-Refutation + Multi-Zero SOS Certificate-First discovery.
    EvoDiscover {
        #[arg(long, default_value = "library/evo_inequalities.jsonl")]
        out: PathBuf,
        #[arg(long, default_value_t = 6)]
        generations: usize,
        #[arg(long, default_value_t = 48)]
        population: usize,
        #[arg(long, default_value_t = 90)]
        max_prove: usize,
        #[arg(long, default_value_t = 40)]
        max_results: usize,
        #[arg(long, default_value_t = 3)]
        max_per_family: usize,
        #[arg(long, default_value_t = 40)]
        cert_first: usize,
        #[arg(long, default_value_t = 16)]
        threads: usize,
        #[arg(long, default_value_t = 20261218)]
        seed: u64,
    },
    /// Run stateless JSON-RPC stdio server for interactive pure-L0 neuro-symbolic search & RL.
    StepEnv,
    /// Generate zero-leakage L0-verified synthetic multi-step & counterexample-correction SFT data.
    SynthData {
        #[arg(long, default_value = "benchmarks")]
        bench_dir: PathBuf,
        #[arg(long, default_value = "data")]
        out_dir: PathBuf,
        #[arg(long, default_value_t = 42000)]
        target: usize,
        #[arg(long, default_value_t = 1000)]
        val_size: usize,
        #[arg(long, default_value_t = 32)]
        threads: usize,
        #[arg(long, default_value_t = 20261219)]
        seed: u64,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Commands::Suites {
            path,
            out_dir,
            threads,
            timeout,
        } => match suites::run(&path, out_dir.as_deref(), threads, timeout) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("Suites: {e}");
                ExitCode::FAILURE
            }
        },
        Commands::Doctor => {
            println!(
                "expr={} verify={} prover={} discover={}",
                expr::version(),
                verify::version(),
                prover::version(),
                discover::version()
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
        Commands::Replay { solution_file } => match runner::replay_solutions(&solution_file) {
            Ok((passed, total)) => {
                println!(
                    "Replayed {passed}/{total} solutions in {} (100% independently verified)",
                    solution_file.display()
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("Replay error: {e}");
                ExitCode::FAILURE
            }
        },
        Commands::Discover { out } => {
            let budget = discover::DiscoveryBudget::default();
            let (lemmas, stats) =
                discover::discover_l1_lemmas_with_stats(&prover::ProverConfig::default(), &budget);
            match discover::save_l1_lemmas(&lemmas, &out) {
                Ok(()) => {
                    println!(
                        "Discovered and L0-verified {} reusable L1 lemmas -> {} (grammar candidates={}, pruned_canonical={}, pruned_numeric={}, pruned_subsumed={})",
                        lemmas.len(),
                        out.display(),
                        stats.candidates_generated,
                        stats.pruned_canonical,
                        stats.pruned_numeric,
                        stats.pruned_subsumed
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("Discovery error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        Commands::Run {
            path,
            threads,
            out,
            traces,
            solutions_dir,
            minimal_leaf,
            timeout,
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
            let cfg = prover::ProverConfig {
                timeout,
                ..Default::default()
            };
            let outcomes = match runner::run_benchmark(&items, threads, |item| {
                if minimal_leaf {
                    runner::solve_with_strategy_config(item, &prover::MinimalLeafStrategy, &cfg)
                } else {
                    runner::solve_with_strategy_config(item, &prover::BaselineStrategy, &cfg)
                }
            }) {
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
            if let Some(sol_dir) = solutions_dir {
                match runner::write_solutions_by_suite(&outcomes, &sol_dir) {
                    Ok(written) => {
                        for (p, count) in written {
                            println!("Wrote {count} verified solutions to {}", p.display());
                        }
                    }
                    Err(e) => {
                        eprintln!("Failed to write solutions: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            let false_proofs = outcomes.iter().filter(|o| o.false_proof).count();
            if false_proofs > 0 {
                eprintln!("SOUNDNESS FAILURE: {false_proofs} false proofs detected!");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        Commands::PcfRun {
            path,
            threads,
            out,
            solutions,
        } => {
            let items = match pcf_runner::load_pcf_items(&path) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("PCF load error: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let outcomes = match pcf_runner::run_pcf_benchmark(&items, threads) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("PCF run error: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let report = pcf_runner::render_pcf_scoreboard(&outcomes);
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
            if let Some(sol_path) = solutions {
                match pcf_runner::write_pcf_solutions(&outcomes, &sol_path) {
                    Ok(count) => {
                        println!(
                            "Wrote {count} verified PCF solutions to {}",
                            sol_path.display()
                        );
                    }
                    Err(e) => {
                        eprintln!("Failed to write PCF solutions: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            let false_proofs = outcomes.iter().filter(|o| o.false_proof).count();
            if false_proofs > 0 {
                eprintln!("PCF SOUNDNESS FAILURE: {false_proofs} false proofs detected!");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        Commands::PcfReplay { solution_file } => {
            match pcf_runner::replay_pcf_solutions(&solution_file) {
                Ok((passed, total)) => {
                    println!(
                        "Replayed {passed}/{total} PCF solutions in {} (100% verified by L0 PCF kernel)",
                        solution_file.display()
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("PCF replay error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        Commands::PcfDiscover { out } => match pcf_runner::run_pcf_discover(&out) {
            Ok((proved, numeric)) => {
                println!(
                    "Discovered {} proved + {} numeric PCFs -> {}",
                    proved,
                    numeric,
                    out.display()
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("PCF discovery error: {e}");
                ExitCode::FAILURE
            }
        },
        Commands::NovelDiscover {
            out,
            max_candidates,
        } => {
            let budget = discover::ParametricDiscoveryBudget { max_candidates };
            let cands = discover::discover_parametric_bounds(&budget);
            if let Some(parent) = out.parent()
                && let Err(e) = std::fs::create_dir_all(parent)
            {
                eprintln!("Failed to create dir: {e}");
                return ExitCode::FAILURE;
            }
            let mut buf = String::new();
            for c in &cands {
                match serde_json::to_string(c) {
                    Ok(line) => {
                        buf.push_str(&line);
                        buf.push('\n');
                    }
                    Err(e) => {
                        eprintln!("Serialize error: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            if let Err(e) = std::fs::write(&out, buf) {
                eprintln!("Failed to write {}: {e}", out.display());
                return ExitCode::FAILURE;
            }
            println!(
                "Discovered and L0-verified {} parametric sharp-constant candidates (literature_checked=false) -> {}",
                cands.len(),
                out.display()
            );
            ExitCode::SUCCESS
        }
        Commands::EvoDiscover {
            out,
            generations,
            population,
            max_prove,
            max_results,
            max_per_family,
            cert_first,
            threads,
            seed,
        } => {
            let budget = discover::EvoDiscoveryBudget {
                seed,
                generations,
                population_size: population,
                max_prove_attempts: max_prove,
                max_results,
                max_per_family,
                cert_first_samples: cert_first,
                threads: threads.min(runner::MAX_THREADS),
            };
            let (items, stats) = discover::discover_evo_inequalities(&budget);
            if let Err(e) = discover::save_evo_inequalities(&items, &out) {
                eprintln!("Evo discovery write error: {e}");
                return ExitCode::FAILURE;
            }
            println!(
                "Evo-Discover finished -> {} ({} ranked L0-proved inequalities across {} distinct families, literature_checked=false)",
                out.display(),
                items.len(),
                stats.distinct_families
            );
            println!(
                "Stats: evaluated={}, ce_filtered={}, multi_point_balanced={}, prove_attempts={}, evo_proved={}, cert_first_proved={}, dup_dropped={}, dominated_pruned={}, family_capped={}",
                stats.candidates_evaluated,
                stats.counterexample_filtered,
                stats.balanced_multi_point,
                stats.prove_attempts,
                stats.l0_proved,
                stats.cert_first_proved,
                stats.duplicates_dropped,
                stats.dominated_pruned,
                stats.family_capped
            );
            for (rank, item) in items.iter().take(25).enumerate() {
                let constraint_tag = item
                    .assumptions
                    .iter()
                    .find(|a| a.contains('='))
                    .map(|c| format!(" [{c}]"))
                    .unwrap_or_default();
                println!(
                    "  #{:02} [score={:5.2} | steps={:3} | ast={:3} | {} | eq={:?}]{} {}",
                    rank + 1,
                    item.interestingness,
                    item.cert_steps,
                    item.ast_nodes,
                    item.family,
                    item.equality_points,
                    constraint_tag,
                    item.goal
                );
            }
            ExitCode::SUCCESS
        }
        Commands::StepEnv => {
            use std::io::{BufRead, Write};
            let stdin = std::io::stdin();
            let stdout = std::io::stdout();
            let mut out = std::io::BufWriter::new(stdout.lock());
            for line in stdin.lock().lines() {
                let line = match line {
                    Ok(l) => l,
                    Err(e) => {
                        eprintln!("StepEnv stdin read error: {e}");
                        break;
                    }
                };
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let resp = match serde_json::from_str::<prover::StepRequest>(trimmed) {
                    Ok(req) => prover::handle_step_request(req),
                    Err(e) => prover::StepResponse {
                        ok: false,
                        status: "invalid".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: None,
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: 0,
                        error: Some(format!("JSON parse error: {e}")),
                    },
                };
                if let Ok(json) = serde_json::to_string(&resp) {
                    let _ = writeln!(out, "{json}");
                    let _ = out.flush();
                }
            }
            ExitCode::SUCCESS
        }
        Commands::SynthData {
            bench_dir,
            out_dir,
            target,
            val_size,
            threads,
            seed,
        } => {
            match discover::generate_synth_dataset(
                &bench_dir, &out_dir, target, val_size, threads, seed,
            ) {
                Ok(stats) => {
                    println!(
                        "Generated {} zero-leakage L0-verified traces -> {} (train={}, val={}, sft_train={}, sft_val={}, A={}, B={}, min_rej_roots={}, base_rej_roots={}/{}, bench_keys={}, bench_collisions_rejected={}, l0_replay={}/{})",
                        stats.total_traces,
                        out_dir.display(),
                        stats.train_traces,
                        stats.val_traces,
                        stats.sft_train_samples,
                        stats.sft_val_samples,
                        stats.pipeline_a_traces,
                        stats.pipeline_b_traces,
                        stats.minimal_rejected_roots,
                        stats.baseline_rejected_roots,
                        stats.baseline_audited_roots,
                        stats.benchmark_keys_loaded,
                        stats.benchmark_collisions_rejected,
                        stats.l0_replay_passed,
                        stats.l0_replay_checked
                    );
                    for (k, v) in &stats.by_family {
                        println!("  family {k}: {v}");
                    }
                    for (k, v) in &stats.by_action {
                        println!("  action {k}: {v}");
                    }
                    for (d, v) in &stats.by_depth {
                        println!("  depth {d}: {v}");
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("SynthData error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
    }
}
