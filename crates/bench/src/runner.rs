//! Parallel benchmark loader, validator, runner (<= 48 threads), and scoreboard generator.

use crate::schema::{BenchItem, ItemOutcome, TaskKind};
use expr::PolyLimits;
use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy, solve_bound, solve_relation};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;
use verify::{EvidenceLevel, verify_counterexample, verify_proof};

pub const MAX_THREADS: usize = 48;

pub fn collect_jsonl_files(path: &Path) -> Result<Vec<PathBuf>, String> {
    if path.is_file() {
        return Ok(vec![path.to_path_buf()]);
    }
    if !path.is_dir() {
        return Err(format!("path does not exist: {}", path.display()));
    }
    let mut files = Vec::new();
    let entries = fs::read_dir(path).map_err(|e| format!("read_dir {}: {e}", path.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let p = entry.path();
        if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("jsonl") {
            files.push(p);
        }
    }
    files.sort();
    Ok(files)
}

pub fn load_items(path: &Path) -> Result<Vec<BenchItem>, String> {
    let files = collect_jsonl_files(path)?;
    if files.is_empty() {
        return Err(format!("no .jsonl files found in {}", path.display()));
    }
    let mut items = Vec::new();
    for file in files {
        let text =
            fs::read_to_string(&file).map_err(|e| format!("read {}: {e}", file.display()))?;
        for (line_no, line) in text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let item: BenchItem = serde_json::from_str(trimmed)
                .map_err(|e| format!("{}:{}: invalid JSON: {e}", file.display(), line_no + 1))?;
            items.push(item);
        }
    }
    Ok(items)
}

pub fn validate_items(items: &[BenchItem]) -> Result<(), String> {
    let mut seen = std::collections::BTreeSet::new();
    for item in items {
        if !seen.insert(&item.id) {
            return Err(format!("duplicate benchmark id: {}", item.id));
        }
        item.to_problem()?;
    }
    Ok(())
}

pub fn run_benchmark<F>(
    items: &[BenchItem],
    threads: usize,
    solve_fn: F,
) -> Result<Vec<ItemOutcome>, String>
where
    F: Fn(&BenchItem) -> ItemOutcome + Sync + Send,
{
    let n_threads = threads.clamp(1, MAX_THREADS);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(n_threads)
        .build()
        .map_err(|e| format!("failed to build rayon thread pool: {e}"))?;
    let outcomes = pool.install(|| items.par_iter().map(solve_fn).collect());
    Ok(outcomes)
}

/// Solve a benchmark item using `BaselineStrategy` and independently re-verify every
/// `Proved` / `Disproved` certificate through `verify`.
pub fn baseline_solve(item: &BenchItem) -> ItemOutcome {
    let started = Instant::now();
    let problem = match item.to_problem() {
        Ok(p) => p,
        Err(e) => {
            return ItemOutcome {
                id: item.id.clone(),
                domain: item.domain,
                task: item.task,
                tags: item.tags.clone(),
                expected: item.expected.clone(),
                evidence: EvidenceLevel::Unknown,
                predicted: None,
                false_proof: false,
                reason: Some(format!("parse_error: {e}")),
                elapsed_ms: started.elapsed().as_millis() as u64,
                cert_steps: None,
            };
        }
    };

    let config = ProverConfig::default();
    let limits = PolyLimits::default();
    let strategy = BaselineStrategy;

    match item.task {
        TaskKind::Bound => {
            let res = solve_bound(&problem, &strategy, &config);
            let predicted = res.constant.as_ref().map(|c| c.to_string());
            let expected_rat = expr::parse(&item.expected)
                .ok()
                .and_then(|e| e.eval_rational(&BTreeMap::new()).ok());
            let matches_expected = match (&res.constant, &expected_rat) {
                (Some(p), Some(e)) => p == e,
                _ => predicted.as_deref() == Some(item.expected.as_str()),
            };
            let false_proof = res.evidence == EvidenceLevel::Proved && !matches_expected;
            ItemOutcome {
                id: item.id.clone(),
                domain: item.domain,
                task: item.task,
                tags: item.tags.clone(),
                expected: item.expected.clone(),
                evidence: res.evidence,
                predicted,
                false_proof,
                reason: res.reason,
                elapsed_ms: started.elapsed().as_millis() as u64,
                cert_steps: res.proof.as_ref().map(|p| p.steps.len()),
            }
        }
        TaskKind::Relation => {
            let res = solve_relation(&problem, &strategy, &config);
            let is_weaker_valid = matches!(
                (res.relation.as_deref(), item.expected.as_str()),
                (Some(">="), ">") | (Some("<="), "<")
            );
            let exact_match = res.relation.as_deref() == Some(item.expected.as_str());
            let false_proof = matches!(
                res.evidence,
                EvidenceLevel::Proved | EvidenceLevel::Disproved
            ) && !exact_match
                && !is_weaker_valid;
            ItemOutcome {
                id: item.id.clone(),
                domain: item.domain,
                task: item.task,
                tags: item.tags.clone(),
                expected: item.expected.clone(),
                evidence: if is_weaker_valid {
                    EvidenceLevel::Unknown
                } else {
                    res.evidence
                },
                predicted: res.relation,
                false_proof,
                reason: if is_weaker_valid {
                    Some("proved_nonstrict_only".to_string())
                } else {
                    res.reason
                },
                elapsed_ms: started.elapsed().as_millis() as u64,
                cert_steps: res.proofs.first().map(|p| p.steps.len()),
            }
        }
        TaskKind::Prove | TaskKind::Disprove | TaskKind::Equiv | TaskKind::Discover => {
            match strategy.solve(&problem, &config) {
                SolveOutcome::Proved(cert) => {
                    let verified_ok = verify_proof(&problem, &cert, limits).is_ok();
                    let false_proof = !verified_ok
                        || item.expected == "disproved"
                        || item.expected == "unknown_or_disproved";
                    ItemOutcome {
                        id: item.id.clone(),
                        domain: item.domain,
                        task: item.task,
                        tags: item.tags.clone(),
                        expected: item.expected.clone(),
                        evidence: if verified_ok {
                            EvidenceLevel::Proved
                        } else {
                            EvidenceLevel::Unknown
                        },
                        predicted: Some("proved".to_string()),
                        false_proof,
                        reason: if verified_ok {
                            None
                        } else {
                            Some("verify_rejected".to_string())
                        },
                        elapsed_ms: started.elapsed().as_millis() as u64,
                        cert_steps: Some(cert.steps.len()),
                    }
                }
                SolveOutcome::Disproved(ce) => {
                    let verified_ok = verify_counterexample(&problem, &ce).is_ok();
                    let false_proof = !verified_ok || item.expected == "proved";
                    ItemOutcome {
                        id: item.id.clone(),
                        domain: item.domain,
                        task: item.task,
                        tags: item.tags.clone(),
                        expected: item.expected.clone(),
                        evidence: if verified_ok {
                            EvidenceLevel::Disproved
                        } else {
                            EvidenceLevel::Unknown
                        },
                        predicted: Some("disproved".to_string()),
                        false_proof,
                        reason: if verified_ok {
                            None
                        } else {
                            Some("counterexample_rejected".to_string())
                        },
                        elapsed_ms: started.elapsed().as_millis() as u64,
                        cert_steps: None,
                    }
                }
                SolveOutcome::Unknown { reason } => ItemOutcome {
                    id: item.id.clone(),
                    domain: item.domain,
                    task: item.task,
                    tags: item.tags.clone(),
                    expected: item.expected.clone(),
                    evidence: EvidenceLevel::Unknown,
                    predicted: None,
                    false_proof: false,
                    reason: Some(reason),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                    cert_steps: None,
                },
            }
        }
    }
}

pub fn render_scoreboard(outcomes: &[ItemOutcome]) -> String {
    let total = outcomes.len();
    let mut proved = 0usize;
    let mut disproved = 0usize;
    let mut unknown = 0usize;
    let mut false_proofs = 0usize;
    let mut times: Vec<u64> = Vec::with_capacity(total);
    let mut by_task: BTreeMap<String, (usize, usize, usize, usize)> = BTreeMap::new();
    let mut by_tag: BTreeMap<String, (usize, usize, usize)> = BTreeMap::new();
    let mut failure_reasons: BTreeMap<String, usize> = BTreeMap::new();

    for o in outcomes {
        times.push(o.elapsed_ms);
        if o.false_proof {
            false_proofs += 1;
        }
        let t_entry = by_task
            .entry(format!("{:?}", o.task))
            .or_insert((0, 0, 0, 0));
        t_entry.0 += 1;
        match o.evidence {
            EvidenceLevel::Proved => {
                proved += 1;
                t_entry.1 += 1;
            }
            EvidenceLevel::Disproved => {
                disproved += 1;
                t_entry.2 += 1;
            }
            _ => {
                unknown += 1;
                t_entry.3 += 1;
                let reason = o
                    .reason
                    .clone()
                    .unwrap_or_else(|| "unspecified".to_string());
                *failure_reasons.entry(reason).or_insert(0) += 1;
            }
        }
        for tag in &o.tags {
            let entry = by_tag.entry(tag.clone()).or_insert((0, 0, 0));
            entry.0 += 1;
            match o.evidence {
                EvidenceLevel::Proved => entry.1 += 1,
                EvidenceLevel::Disproved => entry.2 += 1,
                _ => {}
            }
        }
    }

    times.sort_unstable();
    let p50 = times.get(total / 2).copied().unwrap_or(0);
    let p95 = times.get((total * 95) / 100).copied().unwrap_or(0);

    let mut out = String::new();
    out.push_str("# GenesisDiscovery Benchmark Scoreboard\n\n");
    out.push_str(&format!("- **Total**: {total}\n"));
    out.push_str(&format!(
        "- **False Proofs (Red Line = 0)**: {false_proofs}\n"
    ));
    out.push_str(&format!(
        "- **Proved**: {proved} ({:.1}%)\n",
        if total > 0 {
            100.0 * proved as f64 / total as f64
        } else {
            0.0
        }
    ));
    out.push_str(&format!(
        "- **Disproved**: {disproved} ({:.1}%)\n",
        if total > 0 {
            100.0 * disproved as f64 / total as f64
        } else {
            0.0
        }
    ));
    out.push_str(&format!(
        "- **Unknown**: {unknown} ({:.1}%)\n",
        if total > 0 {
            100.0 * unknown as f64 / total as f64
        } else {
            0.0
        }
    ));
    out.push_str(&format!(
        "- **Latency**: P50 = {p50} ms, P95 = {p95} ms\n\n"
    ));

    out.push_str("## By Task\n\n| Task | Total | Proved | Disproved | Unknown |\n| --- | ---: | ---: | ---: | ---: |\n");
    for (task, (tot, p, d, u)) in &by_task {
        out.push_str(&format!("| {task} | {tot} | {p} | {d} | {u} |\n"));
    }

    out.push_str(
        "\n## By Tag\n\n| Tag | Total | Proved | Disproved |\n| --- | ---: | ---: | ---: |\n",
    );
    for (tag, (tot, p, d)) in &by_tag {
        out.push_str(&format!("| {tag} | {tot} | {p} | {d} |\n"));
    }

    if !failure_reasons.is_empty() {
        out.push_str("\n## Failure Taxonomy (Unknown)\n\n| Reason | Count |\n| --- | ---: |\n");
        for (r, c) in &failure_reasons {
            out.push_str(&format!("| `{r}` | {c} |\n"));
        }
    }
    out
}
