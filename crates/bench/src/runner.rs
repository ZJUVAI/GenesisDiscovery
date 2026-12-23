//! Parallel benchmark loader, validator, runner (<= 48 threads), solution exporter, and scoreboard.

use crate::schema::{BenchItem, ItemOutcome, SolutionRecord, TaskKind};
use expr::{Expr, PolyLimits, Relation};
use flate2::Compression;
use flate2::read::GzDecoder;
use flate2::write::GzEncoder;
use prover::{ProverConfig, SolveOutcome, Strategy, solve_bound, solve_relation};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use verify::{EvidenceLevel, Problem, verify_counterexample, verify_proof};

pub const MAX_THREADS: usize = 48;

fn is_gzip_path(path: &Path) -> bool {
    path.extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("gz"))
}

/// Read UTF-8 text from a plain or `.gz` compressed file.
pub fn read_text_auto(path: &Path) -> Result<String, String> {
    if is_gzip_path(path) {
        let file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
        let mut decoder = GzDecoder::new(file);
        let mut text = String::new();
        decoder
            .read_to_string(&mut text)
            .map_err(|e| format!("decompress {}: {e}", path.display()))?;
        Ok(text)
    } else {
        fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))
    }
}

/// Write UTF-8 text to a plain or `.gz` compressed file based on extension.
pub fn write_text_auto(path: &Path, content: &str) -> Result<(), String> {
    if is_gzip_path(path) {
        let file = File::create(path).map_err(|e| format!("create {}: {e}", path.display()))?;
        let mut encoder = GzEncoder::new(file, Compression::default());
        encoder
            .write_all(content.as_bytes())
            .map_err(|e| format!("compress {}: {e}", path.display()))?;
        encoder
            .finish()
            .map_err(|e| format!("finish gzip {}: {e}", path.display()))?;
        Ok(())
    } else {
        fs::write(path, content).map_err(|e| format!("write {}: {e}", path.display()))
    }
}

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
        if p.is_file()
            && p.extension().and_then(|s| s.to_str()) == Some("jsonl")
            && !p.file_name().and_then(|s| s.to_str()).is_some_and(|name| {
                name.ends_with("_solution.jsonl") || name.starts_with("suite3_")
            })
        {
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
        let suite = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("suite")
            .to_string();
        let text =
            fs::read_to_string(&file).map_err(|e| format!("read {}: {e}", file.display()))?;
        for (line_no, line) in text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let mut item: BenchItem = serde_json::from_str(trimmed)
                .map_err(|e| format!("{}:{}: invalid JSON: {e}", file.display(), line_no + 1))?;
            item.suite = suite.clone();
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

fn bound_constants_equal(
    predicted: &Expr,
    expected: &Expr,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> bool {
    let empty = BTreeMap::new();
    if let (Ok(pr), Ok(er)) = (
        predicted.eval_rational(&empty),
        expected.eval_rational(&empty),
    ) {
        return pr == er;
    }
    // 128-bit exact rational interval check: disjoint intervals => definitely unequal.
    let empty_iv = BTreeMap::new();
    let Ok(pi) = predicted.eval_interval(&empty_iv, 128) else {
        return false;
    };
    let Ok(ei) = expected.eval_interval(&empty_iv, 128) else {
        return false;
    };
    if predicted == expected || (pi.lo() == pi.hi() && pi == ei) {
        return true;
    }
    let diff = pi.sub(&ei);
    if diff.is_strictly_pos() || diff.is_strictly_neg() {
        return false;
    }
    // Try L0 equality proof first.
    let eq_prob = Problem {
        variables: vec![],
        assumptions: vec![],
        goal: Relation {
            lhs: predicted.clone(),
            op: expr::RelOp::Eq,
            rhs: expected.clone(),
        },
    };
    if let SolveOutcome::Proved(cert) = strategy.solve(&eq_prob, config)
        && verify_proof(&eq_prob, &cert, limits).is_ok()
    {
        return true;
    }
    // Intersecting enclosures cannot establish equality.
    false
}

pub fn solve_with_strategy_config<S: Strategy>(
    item: &BenchItem,
    strategy: &S,
    config: &ProverConfig,
) -> ItemOutcome {
    let started = Instant::now();
    let problem = match item.to_problem() {
        Ok(p) => p,
        Err(e) => {
            return ItemOutcome {
                id: item.id.clone(),
                suite: item.suite.clone(),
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
                solution: None,
            };
        }
    };

    let config = config.clone();
    let limits = PolyLimits::default();

    match item.task {
        TaskKind::Bound => {
            let res = solve_bound(&problem, strategy, &config);
            let elapsed_ms = started.elapsed().as_millis() as u64;
            let predicted = res.constant.as_ref().map(|c| c.to_string());
            let expected_expr = expr::parse(&item.expected).ok();
            let matches_expected = match (&res.constant, &expected_expr) {
                (Some(p), Some(e)) => bound_constants_equal(p, e, strategy, &config, limits),
                _ => predicted.as_deref() == Some(item.expected.as_str()),
            };
            let (evidence, false_proof, reason, write_sol) = if res.evidence
                == EvidenceLevel::Proved
            {
                if matches_expected {
                    (EvidenceLevel::Proved, false, res.reason, true)
                } else if let (Some(p), Some(cert)) = (&res.constant, &res.proof) {
                    // Independently verify `cert` on the concrete bound problem and check for
                    // counterexamples. If valid, this is a verified bound differing from the
                    // dataset label (e.g., tighter than a loose label): report Unknown, not
                    // False Proof, and do not inflate the Proved count.
                    let mut sub = BTreeMap::new();
                    sub.insert("C".to_string(), p.clone());
                    let concrete_prob = Problem {
                        variables: problem
                            .variables
                            .iter()
                            .filter(|v| v.as_str() != "C")
                            .cloned()
                            .collect(),
                        assumptions: problem.assumptions.clone(),
                        goal: expr::Relation {
                            lhs: problem.goal.lhs.substitute(&sub),
                            op: problem.goal.op,
                            rhs: problem.goal.rhs.substitute(&sub),
                        },
                    };
                    let verified = verify_proof(&concrete_prob, cert, limits).is_ok();
                    let has_ce =
                        prover::counterexample::find_counterexample(&concrete_prob, 256).is_some();
                    if verified && !has_ce {
                        (
                            EvidenceLevel::Unknown,
                            false,
                            Some("bound_differs_from_label".to_string()),
                            false,
                        )
                    } else {
                        (
                            EvidenceLevel::Unknown,
                            true,
                            Some("bound_rejected".into()),
                            false,
                        )
                    }
                } else {
                    (
                        EvidenceLevel::Unknown,
                        true,
                        Some("bound_rejected".into()),
                        false,
                    )
                }
            } else {
                (res.evidence, false, res.reason, false)
            };
            let cert_steps = res.proof.as_ref().map(|p| p.step_count());
            let solution = if write_sol {
                Some(SolutionRecord {
                    partition: None,
                    id: item.id.clone(),
                    suite: item.suite.clone(),
                    task: item.task,
                    variables: item.variables.clone(),
                    assumptions: item.assumptions.clone(),
                    goal: item.goal.clone(),
                    evidence,
                    predicted: predicted.clone(),
                    proofs: res.proof.into_iter().collect(),
                    counterexamples: vec![],
                    witness: res
                        .witness
                        .map(|w| w.into_iter().map(|(k, v)| (k, v.to_string())).collect()),
                    elapsed_ms,
                })
            } else {
                None
            };
            ItemOutcome {
                id: item.id.clone(),
                suite: item.suite.clone(),
                domain: item.domain,
                task: item.task,
                tags: item.tags.clone(),
                expected: item.expected.clone(),
                evidence,
                predicted,
                false_proof,
                reason,
                elapsed_ms,
                cert_steps,
                solution,
            }
        }
        TaskKind::Relation => {
            let res = solve_relation(&problem, strategy, &config);
            let elapsed_ms = started.elapsed().as_millis() as u64;
            let is_weaker_valid = matches!(
                (res.relation.as_deref(), item.expected.as_str()),
                (Some(">="), ">") | (Some("<="), "<")
            );
            // Upstream dataset label bug guard (e.g., `ineqmath_train_680` has `x,y,z > 0, x+y+z=1`
            // where equality is only attained on the excluded boundary `z = 0`, so `<` is strictly
            // proved by the L0 kernel even though the dataset label says `<=`). Never inflate score:
            // report `Unknown` with `relation_stricter_than_label`, and `false_proof = false` only
            // when the strict proof is independently verified by `verify_proof`.
            let is_stricter_valid = matches!(
                (res.relation.as_deref(), item.expected.as_str()),
                (Some(">"), ">=") | (Some("<"), "<=")
            ) && res.evidence == EvidenceLevel::Proved
                && res.proofs.first().is_some_and(|cert| {
                    let strict_op = if res.relation.as_deref() == Some(">") {
                        expr::RelOp::Gt
                    } else {
                        expr::RelOp::Lt
                    };
                    let mut sp = problem.clone();
                    sp.goal.op = strict_op;
                    verify_proof(&sp, cert, limits).is_ok()
                });
            let exact_match = res.relation.as_deref() == Some(item.expected.as_str());
            let false_proof = matches!(
                res.evidence,
                EvidenceLevel::Proved | EvidenceLevel::Disproved
            ) && !exact_match
                && !is_weaker_valid
                && !is_stricter_valid;
            let evidence = if is_weaker_valid || is_stricter_valid {
                EvidenceLevel::Unknown
            } else {
                res.evidence
            };
            let cert_steps = res.proofs.first().map(|p| p.step_count());
            let solution = if matches!(evidence, EvidenceLevel::Proved | EvidenceLevel::Disproved) {
                Some(SolutionRecord {
                    partition: None,
                    id: item.id.clone(),
                    suite: item.suite.clone(),
                    task: item.task,
                    variables: item.variables.clone(),
                    assumptions: item.assumptions.clone(),
                    goal: item.goal.clone(),
                    evidence,
                    predicted: res.relation.clone(),
                    proofs: res.proofs,
                    counterexamples: res.counterexamples,
                    witness: None,
                    elapsed_ms,
                })
            } else {
                None
            };
            ItemOutcome {
                id: item.id.clone(),
                suite: item.suite.clone(),
                domain: item.domain,
                task: item.task,
                tags: item.tags.clone(),
                expected: item.expected.clone(),
                evidence,
                predicted: res.relation,
                false_proof,
                reason: if is_weaker_valid {
                    Some("proved_nonstrict_only".to_string())
                } else if is_stricter_valid {
                    Some("relation_stricter_than_label".to_string())
                } else {
                    res.reason
                },
                elapsed_ms,
                cert_steps,
                solution,
            }
        }
        TaskKind::Prove | TaskKind::Disprove | TaskKind::Equiv | TaskKind::Discover => {
            use prover::strategy::Decision;
            use verify::partition::Verdict;
            match strategy.decide(&problem, &config) {
                Decision::Cells(c, v) => {
                    let elapsed_ms = started.elapsed().as_millis() as u64;
                    let valid = c.check(&problem).as_ref() == Some(&v);
                    let (evidence, predicted, false_proof) = match v {
                        Verdict::Valid => (
                            EvidenceLevel::Proved,
                            Some("proved".to_string()),
                            matches!(item.expected.as_str(), "disproved" | "unknown_or_disproved"),
                        ),
                        Verdict::Refuted(_) => (
                            EvidenceLevel::Disproved,
                            Some("disproved".to_string()),
                            item.expected == "proved",
                        ),
                        Verdict::Undefined(_) => (EvidenceLevel::Unknown, None, false),
                    };
                    let solution =
                        (valid && evidence != EvidenceLevel::Unknown).then(|| SolutionRecord {
                            id: item.id.clone(),
                            suite: item.suite.clone(),
                            task: item.task,
                            variables: item.variables.clone(),
                            assumptions: item.assumptions.clone(),
                            goal: item.goal.clone(),
                            evidence,
                            predicted: predicted.clone(),
                            proofs: vec![],
                            partition: Some(c),
                            counterexamples: vec![],
                            witness: None,
                            elapsed_ms,
                        });
                    ItemOutcome {
                        id: item.id.clone(),
                        suite: item.suite.clone(),
                        domain: item.domain,
                        task: item.task,
                        tags: item.tags.clone(),
                        expected: item.expected.clone(),
                        evidence: if valid {
                            evidence
                        } else {
                            EvidenceLevel::Unknown
                        },
                        predicted,
                        false_proof: false_proof || !valid,
                        reason: if !valid {
                            Some("verify_rejected".into())
                        } else if evidence == EvidenceLevel::Unknown {
                            Some("undefined_on_cell".into())
                        } else {
                            None
                        },
                        elapsed_ms,
                        cert_steps: None,
                        solution,
                    }
                }
                Decision::Arithmetic(SolveOutcome::Proved(cert)) => {
                    let elapsed_ms = started.elapsed().as_millis() as u64;
                    let verified_ok = problem.check_proof(&cert, limits).is_ok();
                    let false_proof = !verified_ok
                        || item.expected == "disproved"
                        || item.expected == "unknown_or_disproved";
                    let steps = cert.step_count();
                    let solution = verified_ok.then(|| SolutionRecord {
                        partition: None,
                        id: item.id.clone(),
                        suite: item.suite.clone(),
                        task: item.task,
                        variables: item.variables.clone(),
                        assumptions: item.assumptions.clone(),
                        goal: item.goal.clone(),
                        evidence: EvidenceLevel::Proved,
                        predicted: Some("proved".to_string()),
                        proofs: vec![cert],
                        counterexamples: vec![],
                        witness: None,
                        elapsed_ms,
                    });
                    ItemOutcome {
                        id: item.id.clone(),
                        suite: item.suite.clone(),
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
                        elapsed_ms,
                        cert_steps: Some(steps),
                        solution,
                    }
                }
                Decision::Arithmetic(SolveOutcome::Disproved(ce)) => {
                    let elapsed_ms = started.elapsed().as_millis() as u64;
                    let verified_ok = problem.check_counterexample(&ce).is_ok();
                    let false_proof = !verified_ok || item.expected == "proved";
                    let solution = verified_ok.then(|| SolutionRecord {
                        partition: None,
                        id: item.id.clone(),
                        suite: item.suite.clone(),
                        task: item.task,
                        variables: item.variables.clone(),
                        assumptions: item.assumptions.clone(),
                        goal: item.goal.clone(),
                        evidence: EvidenceLevel::Disproved,
                        predicted: Some("disproved".to_string()),
                        proofs: vec![],
                        counterexamples: vec![ce],
                        witness: None,
                        elapsed_ms,
                    });
                    ItemOutcome {
                        id: item.id.clone(),
                        suite: item.suite.clone(),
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
                        elapsed_ms,
                        cert_steps: None,
                        solution,
                    }
                }
                Decision::Arithmetic(SolveOutcome::Unknown { reason }) => ItemOutcome {
                    id: item.id.clone(),
                    suite: item.suite.clone(),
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
                    solution: None,
                },
            }
        }
    }
}

/// Write solved items grouped by suite into `<solutions_dir>/<suite>_solution.jsonl.gz`.
pub fn write_solutions_by_suite(
    outcomes: &[ItemOutcome],
    solutions_dir: &Path,
) -> Result<Vec<(PathBuf, usize)>, String> {
    fs::create_dir_all(solutions_dir)
        .map_err(|e| format!("create_dir_all {}: {e}", solutions_dir.display()))?;
    let mut by_suite: BTreeMap<&str, Vec<&SolutionRecord>> = BTreeMap::new();
    for o in outcomes {
        if let Some(ref sol) = o.solution {
            by_suite.entry(o.suite.as_str()).or_default().push(sol);
        }
    }
    let mut written = Vec::new();
    for (suite, sols) in by_suite {
        let out_path = solutions_dir.join(format!("{suite}_solution.jsonl.gz"));
        let mut buf = String::new();
        for sol in &sols {
            let line = serde_json::to_string(sol)
                .map_err(|e| format!("serialize solution {}: {e}", sol.id))?;
            buf.push_str(&line);
            buf.push('\n');
        }
        write_text_auto(&out_path, &buf)?;
        written.push((out_path, sols.len()));
    }
    Ok(written)
}

/// Independently replay every saved `SolutionRecord` in a `xxx_solution.jsonl[.gz]` file through `verify`.
pub fn replay_solutions(solution_path: &Path) -> Result<(usize, usize), String> {
    let text = read_text_auto(solution_path)?;

    let mut total = 0usize;
    let mut passed = 0usize;
    for (line_no, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        total += 1;
        let rec: SolutionRecord = serde_json::from_str(trimmed).map_err(|e| {
            format!(
                "{}:{}: invalid JSON: {e}",
                solution_path.display(),
                line_no + 1
            )
        })?;
        let mut assumptions = Vec::with_capacity(rec.assumptions.len());
        for a in &rec.assumptions {
            assumptions.push(
                expr::parse_relation(a)
                    .map_err(|e| format!("{}: assumption '{a}': {e}", rec.id))?,
            );
        }
        let raw_goal = expr::parse_relation(&rec.goal)
            .map_err(|e| format!("{}: goal '{}': {e}", rec.id, rec.goal))?;
        let problem = match rec.task {
            TaskKind::Bound => {
                let c_str = rec
                    .predicted
                    .as_deref()
                    .ok_or_else(|| format!("{}: bound solution missing predicted C", rec.id))?;
                let c_expr = expr::parse(c_str)
                    .map_err(|e| format!("{}: invalid C '{c_str}': {e}", rec.id))?;
                if !c_expr.free_vars().is_empty() {
                    return Err(format!("{}: bound must be a closed constant", rec.id));
                }
                let c_val = c_expr
                    .eval_rational(&BTreeMap::new())
                    .map(Expr::Num)
                    .unwrap_or(c_expr);
                let mut sub = BTreeMap::new();
                sub.insert("C".to_string(), c_val);
                Problem {
                    variables: rec.variables.clone(),
                    assumptions,
                    goal: Relation {
                        lhs: raw_goal.lhs.substitute(&sub),
                        op: raw_goal.op,
                        rhs: raw_goal.rhs.substitute(&sub),
                    },
                }
            }
            TaskKind::Relation => {
                let op = match rec.predicted.as_deref() {
                    Some("=") => expr::RelOp::Eq,
                    Some(">=") => expr::RelOp::Ge,
                    Some("<=") => expr::RelOp::Le,
                    Some(">") => expr::RelOp::Gt,
                    Some("<") => expr::RelOp::Lt,
                    Some("incomparable") if rec.evidence == EvidenceLevel::Disproved => raw_goal.op,
                    _ => return Err(format!("{}: invalid predicted relation", rec.id)),
                };
                Problem {
                    variables: rec.variables.clone(),
                    assumptions,
                    goal: Relation {
                        lhs: raw_goal.lhs,
                        op,
                        rhs: raw_goal.rhs,
                    },
                }
            }
            _ => Problem {
                variables: rec.variables.clone(),
                assumptions,
                goal: raw_goal,
            },
        };

        if let Some(c) = &rec.partition {
            use verify::partition::Verdict;
            if !matches!(
                rec.task,
                TaskKind::Prove | TaskKind::Equiv | TaskKind::Disprove | TaskKind::Discover
            ) || !rec.proofs.is_empty()
                || !rec.counterexamples.is_empty()
                || rec.witness.is_some()
                || !matches!(
                    (rec.evidence, c.check(&problem), rec.predicted.as_deref()),
                    (EvidenceLevel::Proved, Some(Verdict::Valid), Some("proved"))
                        | (
                            EvidenceLevel::Disproved,
                            Some(Verdict::Refuted(_)),
                            Some("disproved")
                        )
                )
            {
                return Err(format!("invalid partition for {}", rec.id));
            }
            passed += 1;
            continue;
        }
        if let Some(witness) = &rec.witness {
            let values = witness
                .iter()
                .map(|(k, v)| {
                    v.parse::<num_rational::BigRational>()
                        .map(|q| (k.clone(), q))
                        .map_err(|_| format!("{}: invalid witness", rec.id))
                })
                .collect::<Result<BTreeMap<_, _>, _>>()?;
            if rec.task != TaskKind::Bound || !verify::verify_attainment(&problem, &values) {
                return Err(format!("{}: invalid attainment", rec.id));
            }
        }
        let ok = match rec.evidence {
            EvidenceLevel::Proved => {
                let statement = expr::logic::Statement::from(&problem);
                !rec.proofs.is_empty()
                    && rec.proofs.into_iter().all(|cert| {
                        verify::logic::Certificate::from(cert)
                            .check(&statement)
                            .is_some()
                    })
            }
            EvidenceLevel::Disproved => {
                if rec.task == TaskKind::Relation
                    && rec.predicted.as_deref() == Some("incomparable")
                {
                    rec.counterexamples.len() == 2
                        && verify_counterexample(
                            &Problem {
                                variables: problem.variables.clone(),
                                assumptions: problem.assumptions.clone(),
                                goal: Relation {
                                    lhs: problem.goal.lhs.clone(),
                                    op: expr::RelOp::Ge,
                                    rhs: problem.goal.rhs.clone(),
                                },
                            },
                            &rec.counterexamples[0],
                        )
                        .is_ok()
                        && verify_counterexample(
                            &Problem {
                                variables: problem.variables.clone(),
                                assumptions: problem.assumptions.clone(),
                                goal: Relation {
                                    lhs: problem.goal.lhs.clone(),
                                    op: expr::RelOp::Le,
                                    rhs: problem.goal.rhs.clone(),
                                },
                            },
                            &rec.counterexamples[1],
                        )
                        .is_ok()
                } else {
                    !rec.counterexamples.is_empty()
                        && rec
                            .counterexamples
                            .iter()
                            .all(|ce| problem.check_counterexample(ce).is_ok())
                }
            }
            _ => false,
        };
        if !ok {
            return Err(format!("replay FAILED for {}", rec.id));
        }
        // Keep `Expr` imported cleanly even if not used directly above.
        let _ = Expr::int(0);
        passed += 1;
    }
    Ok((passed, total))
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

#[cfg(test)]
mod tests {
    use super::{read_text_auto, write_text_auto};
    #[test]
    fn overlapping_intervals_do_not_prove_equality() -> Result<(), Box<dyn std::error::Error>> {
        let a = expr::parse("sqrt(2)")?;
        let b = expr::parse("sqrt(2)+1/2^180")?;
        assert!(!super::bound_constants_equal(
            &a,
            &b,
            &prover::MinimalLeafStrategy,
            &super::ProverConfig::default(),
            expr::PolyLimits::default()
        ));
        Ok(())
    }

    #[test]
    fn partition_archives_bind_the_verdict_and_goal() -> Result<(), Box<dyn std::error::Error>> {
        use super::{EvidenceLevel, SolutionRecord, TaskKind, replay_solutions};
        use crate::schema::{BenchItem, Domain};
        let path =
            std::env::temp_dir().join(format!("genesis_cells_{}.jsonl.gz", std::process::id()));
        let mut item = BenchItem {
            id: "partition".into(),
            domain: Domain::Inequality,
            task: TaskKind::Prove,
            variables: vec!["x".into()],
            assumptions: vec![],
            goal: "(x^2-2)^2>0".into(),
            expected: "disproved".into(),
            tags: vec![],
            source: "test".into(),
            suite: "cells".into(),
        };
        let mut rec = SolutionRecord {
            id: item.id.clone(),
            suite: item.suite.clone(),
            task: item.task,
            variables: item.variables.clone(),
            assumptions: vec![],
            goal: item.goal.clone(),
            evidence: EvidenceLevel::Disproved,
            predicted: Some("disproved".into()),
            proofs: vec![],
            partition: Some(
                prover::partition::decide(&item.to_problem()?)
                    .ok_or("no table")?
                    .0,
            ),
            counterexamples: vec![],
            witness: None,
            elapsed_ms: 0,
        };
        let check = |rec: &SolutionRecord| -> Result<bool, Box<dyn std::error::Error>> {
            write_text_auto(&path, &serde_json::to_string(rec)?)?;
            Ok(replay_solutions(&path) == Ok((1, 1)))
        };
        assert!(check(&rec)?);
        rec.evidence = EvidenceLevel::Proved;
        rec.predicted = Some("proved".into());
        assert!(!check(&rec)?);
        rec.goal = "(x^2-2)^2>=0".into();
        assert!(check(&rec)?);
        rec.partition.as_mut().ok_or("missing table")?.0.pop();
        assert!(!check(&rec)?);
        item.goal = "x/x=1".into();
        rec.goal = item.goal.clone();
        rec.partition = Some(
            prover::partition::decide(&item.to_problem()?)
                .ok_or("missing pole")?
                .0,
        );
        assert!(!check(&rec)?);
        std::fs::remove_file(path)?;
        Ok(())
    }

    #[test]
    fn gzip_and_plain_round_trip() -> Result<(), String> {
        let tmp_dir = std::env::temp_dir();
        let pid = std::process::id();
        let plain_path = tmp_dir.join(format!("genesis_bench_test_{pid}.jsonl"));
        let gz_path = tmp_dir.join(format!("genesis_bench_test_{pid}.jsonl.gz"));
        let payload = "{\"id\":\"t1\",\"ok\":true}\n{\"id\":\"t2\",\"ok\":false}\n";

        write_text_auto(&plain_path, payload)?;
        assert_eq!(read_text_auto(&plain_path)?, payload);

        write_text_auto(&gz_path, payload)?;
        let raw_bytes = std::fs::read(&gz_path).map_err(|e| e.to_string())?;
        assert!(raw_bytes.len() >= 2 && raw_bytes[0] == 0x1f && raw_bytes[1] == 0x8b);
        assert_eq!(read_text_auto(&gz_path)?, payload);

        let _ = std::fs::remove_file(&plain_path);
        let _ = std::fs::remove_file(&gz_path);
        Ok(())
    }
}
