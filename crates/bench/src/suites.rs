//! One entry point for real statements and structured PCF goals.
//! Keep proof types separate and count each evidence level independently.
use crate::{pcf_runner, runner};
use expr::Forms;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufWriter, Write},
    path::Path,
};
use verify::{EvidenceLevel, PcfGoal};

#[derive(Default, Serialize)]
struct Summary {
    items: usize,
    tasks: BTreeMap<String, usize>,
    forms: BTreeMap<String, usize>,
    interval_probes: usize,
    probe_failures: BTreeMap<String, String>,
    evidence: BTreeMap<String, usize>,
    false_proofs: usize,
    replayed: usize,
    kernel_profiles: BTreeMap<&'static str, usize>,
    domain_violations: usize,
    attained_bounds: usize,
}

impl Summary {
    fn profile(&mut self, profile: Option<&'static str>) {
        if let Some(kind) = profile {
            *self.kernel_profiles.entry(kind).or_default() += 1;
        }
    }
    fn task(&mut self, name: &str) {
        self.items += 1;
        *self.tasks.entry(name.into()).or_default() += 1;
    }
    fn record(&mut self, level: EvidenceLevel, failure: bool) {
        *self
            .evidence
            .entry(format!("{level:?}").to_lowercase())
            .or_default() += 1;
        self.false_proofs += usize::from(failure);
    }
    fn form(&mut self, name: &str) {
        *self.forms.entry(name.into()).or_default() += 1;
    }
}

fn write_rows(
    dir: &Path,
    input: &Path,
    rows: impl Iterator<Item = serde_json::Value>,
) -> Result<(), String> {
    let name = input
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or("invalid suite name")?;
    let file =
        fs::File::create(dir.join(format!("{name}_rows.jsonl"))).map_err(|e| e.to_string())?;
    let mut out = BufWriter::new(file);
    for row in rows {
        writeln!(out, "{row}").map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

// Derive the label from the archived evidence. A label never grants acceptance.
fn profile(row: &crate::schema::ItemOutcome) -> Option<&'static str> {
    let record = row.solution.as_ref()?;
    Some(if record.partition.is_some() {
        "real_closed_field"
    } else if !record.counterexamples.is_empty() {
        "exact_counterexample"
    } else {
        "minimal_l0"
    })
}

fn real(path: &Path, out: Option<&Path>, threads: usize, timeout: u64) -> Result<Summary, String> {
    let items = runner::load_items(path)?;
    runner::validate_items(&items)?;
    let mut summary = Summary::default();
    let mut powers = BTreeMap::new();
    for item in &items {
        summary.task(&format!("{:?}", item.task).to_lowercase());
        let p = item.to_problem()?;
        match crate::coverage::probe(&p, item.task) {
            Ok(()) => summary.interval_probes += 1,
            Err(err) => {
                summary.probe_failures.insert(item.id.clone(), err);
            }
        }
        let mut forms = Forms::default();
        for r in p.assumptions.iter().chain([&p.goal]) {
            forms.include(&r.lhs);
            forms.include(&r.rhs);
        }
        if forms.variable_power {
            let kind = if p.fixed_power_goal().is_some() {
                "fixed by equality"
            } else {
                "symbolic"
            };
            powers.insert(item.id.as_str(), kind);
            summary.form(&format!("power {kind}"));
        }
        summary.form(&format!("goal {}", p.goal.op));
        for (flag, name) in [
            (forms.division, "division"),
            (forms.integer_power, "integer power"),
            (forms.negative_power, "negative power"),
            (forms.fractional_power, "fractional power"),
            (forms.variable_power, "nonconstant exponent"),
        ] {
            if flag {
                summary.form(name);
            }
        }
        for name in forms.functions {
            summary.form(&format!("call {name}"));
        }
    }
    if let Some(dir) = out {
        let cfg = prover::ProverConfig {
            timeout,
            ..Default::default()
        };
        let events = std::sync::Mutex::new(BTreeMap::new());
        let rows = runner::run_benchmark(&items, threads, |item| {
            let before = prover::diagnostics::snapshot();
            let row = runner::solve_with_strategy_config(item, &prover::BaselineStrategy, &cfg);
            let counts = before.elapsed();
            events
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(row.id.clone(), counts);
            row
        })?;
        for r in &rows {
            summary.record(r.evidence, r.false_proof);
            summary.profile(profile(r));
        }
        let events = events.into_inner().map_err(|_| "diagnostic lock failed")?;
        let mut domains = BTreeMap::new();
        for (item, row) in items.iter().zip(&rows) {
            if row.evidence == verify::EvidenceLevel::Unknown
                && matches!(
                    item.task,
                    crate::schema::TaskKind::Prove
                        | crate::schema::TaskKind::Disprove
                        | crate::schema::TaskKind::Equiv
                )
                && let Some(c) = prover::counterexample::domain_violation(&item.to_problem()?)
            {
                domains.insert(row.id.as_str(), c);
            }
        }
        summary.domain_violations = domains.len();
        summary.attained_bounds = rows
            .iter()
            .filter(|r| {
                r.solution.as_ref().is_some_and(|s| {
                    s.task == crate::schema::TaskKind::Bound && s.witness.is_some()
                })
            })
            .count();
        write_rows(dir,path,rows.iter().map(|r|serde_json::json!({
            "id":r.id, "task":r.task, "evidence":r.evidence, "reason":if domains.contains_key(r.id.as_str()){Some("undefined_at_witness")}else{r.reason.as_deref()},
            "kernel_profile":profile(r),
            "events":events.get(&r.id),"domain_violation":domains.get(r.id.as_str()),"certificate_steps":r.cert_steps,
            "attained":r.solution.as_ref().filter(|s|s.task==crate::schema::TaskKind::Bound).map(|s|s.witness.is_some()),
            "elapsed_ms":r.elapsed_ms, "power":powers.get(r.id.as_str()),
            "interval_probe":!summary.probe_failures.contains_key(&r.id), "false_proof":r.false_proof,
        })))?;
        for (file, n) in runner::write_solutions_by_suite(&rows, dir)? {
            let (passed, total) = runner::replay_solutions(&file)?;
            if (passed, total) != (n, n) {
                return Err("incomplete real replay".into());
            }
            summary.replayed += passed;
        }
    }
    Ok(summary)
}

fn constants(path: &Path, out: Option<&Path>, threads: usize) -> Result<Summary, String> {
    let items = pcf_runner::load_pcf_items(path)?;
    let mut ids = BTreeSet::new();
    let mut summary = Summary::default();
    for item in &items {
        if !ids.insert(&item.id) {
            return Err(format!("duplicate PCF id {}", item.id));
        }
        summary.task("pcf");
        summary.form(match item.goal {
            PcfGoal::EqualsExpr { .. } => "constant",
            PcfGoal::EqualsEulerSeries { .. } => "Euler series",
            PcfGoal::MobiusEquiv { .. } => "Mobius",
            PcfGoal::CmfCocycle { .. } => "CMF 2x2",
            PcfGoal::CmfCocycle3 { .. } => "CMF 3x3",
        });
    }
    if let Some(dir) = out {
        let rows = pcf_runner::run_pcf_benchmark(&items, threads)?;
        for r in &rows {
            summary.record(r.evidence, r.false_proof);
            summary.profile(r.solution.as_ref().map(|_| "pcf"));
        }
        write_rows(
            dir,
            path,
            items.iter().zip(&rows).map(|(item, r)| {
                serde_json::json!({
                    "id":item.id,"task":"pcf","category":r.category,"evidence":r.evidence,
                    "kernel_profile":r.solution.as_ref().map(|_| "pcf"),
                    "elapsed_ms":r.elapsed_ms,"false_proof":r.false_proof,
                })
            }),
        )?;
        let file = dir.join("suite3_constants_solution.jsonl.gz");
        let n = pcf_runner::write_pcf_solutions(&rows, &file)?;
        let (passed, total) = pcf_runner::replay_pcf_solutions(&file)?;
        if (passed, total) != (n, n) {
            return Err("incomplete PCF replay".into());
        }
        summary.replayed = passed;
    }
    Ok(summary)
}

pub fn run(path: &Path, out: Option<&Path>, threads: usize, timeout: u64) -> Result<(), String> {
    let mut report = BTreeMap::new();
    if let Some(dir) = out {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        if dir.canonicalize().map_err(|e| e.to_string())?
            == path.canonicalize().map_err(|e| e.to_string())?
        {
            return Err("use a separate output directory".into());
        }
    }
    for i in 0..=6 {
        let prefix = format!("suite{i}_");
        let mut files = Vec::new();
        for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
            let f = entry.map_err(|e| e.to_string())?.path();
            if f.file_name().and_then(|x| x.to_str()).is_some_and(|n| {
                n.starts_with(&prefix) && n.ends_with(".jsonl") && !n.ends_with("_solution.jsonl")
            }) {
                files.push(f);
            }
        }
        let [file] = files.as_slice() else {
            return Err(format!("expected one input for Suite {i}"));
        };
        let summary = if i == 3 {
            constants(file, out, threads)?
        } else {
            real(file, out, threads, timeout)?
        };
        if summary.items == 0 {
            return Err(format!("empty suite {i}"));
        }
        if out.is_some()
            && summary.replayed
                != summary.evidence.get("proved").copied().unwrap_or(0)
                    + summary.evidence.get("disproved").copied().unwrap_or(0)
        {
            return Err(format!("missing certificates in suite {i}"));
        }
        report.insert(i, summary);
    }
    let text = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    println!("{text}");
    if let Some(dir) = out {
        fs::write(dir.join("summary.json"), text).map_err(|e| e.to_string())?;
    }
    if report.values().any(|s| s.false_proofs > 0) {
        return Err("suite reported a soundness failure".into());
    }
    if report.values().any(|s| !s.probe_failures.is_empty()) {
        return Err("some expressions failed the interval probe, see probe_failures".into());
    }
    Ok(())
}

#[cfg(test)]
mod compatibility {
    use super::*;
    use expr::logic::{Sort, Statement};
    #[test]
    fn round_trip_all_sources() -> Result<(), Box<dyn std::error::Error>> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../benchmarks");
        let mut count = 0;
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.extension().and_then(|s| s.to_str()) != Some("jsonl") {
                continue;
            }
            if path.file_stem().is_some_and(|s| s == "suite3_constants") {
                for item in crate::pcf_runner::load_pcf_items(&path)? {
                    let bytes = serde_json::to_vec(&item.goal)?;
                    let goal: verify::PcfGoal = serde_json::from_slice(&bytes)?;
                    assert_eq!(serde_json::to_vec(&goal)?, bytes);
                    count += 1;
                }
                continue;
            }
            for item in runner::load_items(&path)? {
                let p = item.to_problem()?;
                let mut s = Statement::from(&p);
                if item.task == crate::schema::TaskKind::Bound
                    && !p.variables.iter().any(|x| x == "C")
                {
                    s.variables.push(("C".into(), Sort::Real));
                }
                let bytes = serde_json::to_vec(&s)?;
                let copy: Statement =
                    serde_json::from_slice(&bytes).map_err(|e| format!("{} {e}", item.id))?;
                assert_eq!(s, copy);
                let g = verify::logic::Goal::new(&copy)
                    .ok_or_else(|| format!("invalid scope {} {:?}", item.id, p.variables))?;
                let q = g.arithmetic().ok_or("lost arithmetic goal")?;
                assert_eq!(p.goal, q.goal);
                assert_eq!(p.assumptions, q.assumptions);
                count += 1;
            }
        }
        assert_eq!(count, 5000);
        Ok(())
    }
}
