//! Serial reference scheduler. Each immutable journal segment is one completed attempt.
use crate::{Result, evidence::*, knowledge::Library};
use expr::logic::Statement;
use prover::{
    ProverConfig,
    engine::{Action, Outcome, Policy, Standard, evaluate},
    planner::SearchBudget,
};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, File},
    path::Path,
    time::Instant,
};
use verify::logic::Goal;

#[derive(Clone, Serialize, Deserialize)]
pub struct Job {
    pub source: Source,
    pub generator: String,
    pub parents: Vec<String>,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Run {
    pub revision: String,
    pub seed: u64,
    pub config: ProverConfig,
    pub max_states: usize,
    pub max_bytes: usize,
    pub queue: Vec<Job>,
    pub snapshot: Vec<Record>,
    #[serde(default)]
    pub retrieve: bool,
    #[serde(default = "use_classes")]
    pub classes: bool,
    #[serde(default)]
    pub reuse_points: bool,
    /// Worker count for bounded deterministic batch execution (`0` or `1` runs serially; capped at 48).
    #[serde(default)]
    pub workers: usize,
}
fn use_classes() -> bool {
    true
}
impl Run {
    pub fn new(revision: String, seed: u64, queue: Vec<Job>) -> Self {
        Self {
            revision,
            seed,
            config: ProverConfig {
                timeout: 0,
                ..Default::default()
            },
            max_states: 128,
            max_bytes: 65536,
            queue,
            snapshot: vec![],
            retrieve: false,
            classes: true,
            reuse_points: false,
            workers: 0,
        }
    }
}
pub struct DefaultPolicy;
impl Policy for DefaultPolicy {
    fn actions(&self, g: &Goal) -> Vec<Action> {
        let mut actions = Standard::default().actions(g);
        actions.push(Action::Refute);
        actions
    }
}
pub fn solve(
    s: &Statement,
    policy: &dyn Policy,
    cfg: &ProverConfig,
    max_states: usize,
) -> (Evidence, usize) {
    let budget = SearchBudget {
        states: max_states,
        ..Default::default()
    };
    let (result, stats) = evaluate(s, policy, cfg, &budget);
    let e = match result {
        Outcome::Proved(c) => Evidence::Proof(c),
        Outcome::Disproved(c) => Evidence::Counterexample(Box::new(c)),
        Outcome::Partition(c, _) => Evidence::Cells(c),
        Outcome::Unknown => Evidence::Unknown("no checked conclusion within budget".into()),
    };
    (e, stats.states)
}

fn commit(path: &Path, bytes: &[u8]) -> Result<()> {
    use std::io::Write;
    let tmp = path.with_extension(format!("pending-{}", std::process::id()));
    let mut f = File::create(&tmp)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    // Publish without replacing a completed segment from a concurrent run.
    fs::hard_link(&tmp, path)?;
    fs::remove_file(tmp)?;
    if let Some(p) = path.parent() {
        File::open(p)?.sync_all()?
    }
    Ok(())
}
pub fn start(path: &Path, run: &Run) -> Result<()> {
    fs::create_dir(path)?;
    let bytes = serde_json::to_vec(run)?;
    commit(&path.join("manifest.json"), &bytes)?;
    commit(&path.join("manifest.key"), &manifest_key(&bytes))
}

// Detect accidental changes to search settings between attempts.
fn manifest_key(bytes: &[u8]) -> [u8; 8] {
    bytes
        .iter()
        .fold(0xcbf29ce484222325u64, |n, b| {
            (n ^ u64::from(*b)).wrapping_mul(0x100000001b3)
        })
        .to_le_bytes()
}
fn evaluate_job(
    i: usize,
    j: Job,
    run: &Run,
    lib: &Library,
    index: &crate::classes::Index,
    theory: &crate::retrieve::LibraryTheory,
    registry: &prover::engine::Registry<'_>,
) -> Result<Record> {
    let now = Instant::now();
    let mut attempt = Attempt {
        generator: j.generator,
        source_id: i.to_string(),
        parents: j.parents,
        seed: run.seed.wrapping_add(i as u64),
        budget: run.max_states,
        ..Default::default()
    };
    let mut dependencies = vec![];
    let evidence = if serde_json::to_vec(&j.source)?.len() > run.max_bytes {
        Evidence::Unknown("expression size limit".into())
    } else if run.classes
        && let Some((e, map)) = index.lookup(lib, &j.source, &attempt.generator)
    {
        attempt.observations.push(format!("class transport {map}"));
        e
    } else {
        match &j.source.claim {
            Claim::Formula(s) => {
                let cached = run.reuse_points.then(|| theory.refute(s)).flatten();
                let (e, states) = if let Some(c) = cached {
                    attempt.observations.push("reused counterexample".into());
                    (Evidence::Counterexample(Box::new(c)), 0)
                } else if attempt.generator == "square"
                    && let Some(c) = arithmetic(s).and_then(|p| crate::generate::square(&p))
                {
                    (Evidence::Proof(c), 0)
                } else if let Some(p) = arithmetic(s)
                    && let Some(c) = prover::find_counterexample(
                        &p,
                        run.config.max_counterexample_samples.min(32),
                    )
                {
                    attempt.observations.push("exact screening".into());
                    (Evidence::Counterexample(Box::new(c)), 0)
                } else {
                    solve(s, registry, &run.config, run.max_states)
                };
                if run.retrieve
                    && let Evidence::Proof(c) = &e
                {
                    dependencies = theory.used(s, c).ok_or("cannot replay dependency")?;
                    let id = j.source.id()?;
                    dependencies.retain(|k| *k != id);
                }
                attempt.states = states;
                e
            }
            Claim::Equality(p, x) if verify::verify_attainment(p, x) => Evidence::Equality,
            Claim::Optimum(p, status) => prover::engine::sharp(
                p,
                &run.config,
                &SearchBudget {
                    states: run.max_states,
                    ..Default::default()
                },
            )
            .filter(|c| c.check(p) == Some(*status))
            .map(|c| Evidence::Optimum(Box::new(c)))
            .unwrap_or_else(|| Evidence::Unknown("optimality open".into())),
            Claim::Distance(g) => {
                crate::generalize::distance::solve(*g, lib, run.retrieve, &mut attempt)
            }
            Claim::Moments(a) => theory.moments.solve(*a, run.retrieve, &mut attempt),
            Claim::Pcf(p) => match prover::solve_pcf(p) {
                prover::PcfSolveOutcome::Proved(c) => Evidence::Pcf(Box::new(c)),
                prover::PcfSolveOutcome::Disproved(c) => Evidence::NegativePcf(Box::new(c)),
                prover::PcfSolveOutcome::Unknown { reason } => Evidence::Unknown(reason),
            },
            _ => Evidence::Unknown("unverified witness".into()),
        }
    };
    attempt.reason = match &evidence {
        Evidence::Unknown(s) => s.clone(),
        Evidence::Cells(_) => "sign partition".into(),
        _ => "exact replay".into(),
    };
    attempt.elapsed_us = now.elapsed().as_micros() as u64;
    let mut row = Record::checked(j.source, evidence, attempt)?;
    row.dependencies = dependencies;
    Ok(row)
}

pub fn resume(path: &Path, limit: usize) -> Result<Library> {
    use rayon::prelude::*;
    let bytes = fs::read(path.join("manifest.json"))?;
    if fs::read(path.join("manifest.key"))? != manifest_key(&bytes) {
        return Err("changed manifest".into());
    }
    let mut run: Run = serde_json::from_slice(&bytes)?;
    let mut lib = Library::default();
    for r in std::mem::take(&mut run.snapshot) {
        lib.insert(r)?
    }
    let theory = crate::retrieve::LibraryTheory::build(&lib)?;
    let registry = prover::engine::Registry {
        modules: if run.retrieve { vec![&theory] } else { vec![] },
        fallback: &DefaultPolicy,
    };
    let mut index = crate::classes::Index::default();
    if run.classes {
        for i in 0..lib.records.len() {
            index.add(&lib, i, false);
        }
    }
    let workers = run.workers.min(48);
    let queue = std::mem::take(&mut run.queue);
    let mut pending = vec![];
    for (i, j) in queue.into_iter().enumerate() {
        let file = path.join(format!("{i:08}.jsonl"));
        if file.try_exists()? {
            let saved: Record = serde_json::from_slice(&fs::read(file)?)?;
            saved.check(&j.source)?;
            if saved.attempt.generator != j.generator
                || saved.attempt.source_id != i.to_string()
                || saved.attempt.parents != j.parents
                || saved.attempt.seed != run.seed.wrapping_add(i as u64)
                || saved.attempt.budget != run.max_states
            {
                return Err("wrong checkpoint provenance".into());
            }
            lib.insert(saved)?;
            if run.classes {
                index.add(&lib, lib.records.len() - 1, true);
            }
            continue;
        }
        if pending.len() < limit {
            pending.push((i, j));
        }
    }
    if workers <= 1 {
        for (i, j) in pending {
            let row = evaluate_job(i, j, &run, &lib, &index, &theory, &registry)?;
            let mut data = serde_json::to_vec(&row)?;
            data.push(b'\n');
            lib.insert(row)?;
            if run.classes {
                index.add(&lib, lib.records.len() - 1, true);
            }
            commit(&path.join(format!("{i:08}.jsonl")), &data)?;
        }
    } else {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()?;
        let mut iter = pending.into_iter();
        loop {
            let batch: Vec<(usize, Job)> = iter.by_ref().take(workers).collect();
            if batch.is_empty() {
                break;
            }
            let results: Vec<std::result::Result<(usize, Record), String>> = pool.install(|| {
                batch
                    .into_par_iter()
                    .map(|(i, j)| {
                        evaluate_job(i, j, &run, &lib, &index, &theory, &registry)
                            .map(|row| (i, row))
                            .map_err(|e| e.to_string())
                    })
                    .collect()
            });
            for item in results {
                let (i, row) = item?;
                let mut data = serde_json::to_vec(&row)?;
                data.push(b'\n');
                lib.insert(row)?;
                if run.classes {
                    index.add(&lib, lib.records.len() - 1, true);
                }
                commit(&path.join(format!("{i:08}.jsonl")), &data)?;
            }
        }
    }
    Ok(lib)
}
