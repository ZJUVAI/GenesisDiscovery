//! Compare search costs independently of the evidence level.
use crate::{
    Result,
    engine::{self, Job, Run},
    evidence::*,
    generate::{Generator, Method, Spec, size},
    knowledge::Library,
};
use expr::logic::Formula;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use verify::{EvidenceLevel as Level, logic::Rule};

#[derive(Default, Serialize)]
struct Counts {
    generated: usize,
    duplicates: usize,
    screened: usize,
    transported: usize,
    refuted: usize,
    unresolved: usize,
    verified: usize,
}
#[derive(Serialize)]
pub struct Quality {
    pub id: String,
    pub family: String,
    pub expression_size: usize,
    pub proof_steps: usize,
    pub variables: usize,
    pub assumptions: usize,
    pub optimum: bool,
    pub uses: usize,
    pub selection: String,
}
impl Quality {
    fn dominates(&self, b: &Self) -> bool {
        let benefit = self.variables >= b.variables
            && self.assumptions <= b.assumptions
            && self.uses >= b.uses
            && self.optimum >= b.optimum;
        benefit
            && self.expression_size <= b.expression_size
            && self.proof_steps <= b.proof_steps
            && (self.expression_size < b.expression_size
                || self.proof_steps < b.proof_steps
                || self.variables > b.variables
                || self.assumptions < b.assumptions
                || self.uses > b.uses
                || (self.optimum && !b.optimum))
    }
}
pub fn steps(e: &Evidence) -> usize {
    match e {
        Evidence::Proof(c) => c
            .nodes
            .iter()
            .map(|n| {
                if let Rule::L0(l) = &n.rule {
                    l.step_count()
                } else {
                    1
                }
            })
            .sum(),
        Evidence::Optimum(c) => c.global.nodes.len() + c.local.nodes.len(),
        _ => 0,
    }
}
pub fn rank(lib: &Library) -> Vec<Quality> {
    let mut uses = BTreeMap::new();
    for r in &lib.records {
        for dep in &r.dependencies {
            *uses.entry(dep).or_insert(0usize) += 1
        }
    }
    let mut rows = vec![];
    for r in &lib.records {
        if r.level != Level::Proved {
            continue;
        }
        let (expression_size, variables, assumptions, family) = match &r.source.claim {
            Claim::Formula(s) => match &s.goal {
                Formula::Atom(a) => (
                    size(&a.lhs) + size(&a.rhs),
                    s.variables.len(),
                    s.assumptions.len(),
                    format!("{:?}/{:?}", a.op, std::mem::discriminant(&a.lhs)),
                ),
                _ => (1, s.variables.len(), s.assumptions.len(), "logic".into()),
            },
            Claim::Optimum(p, _) => (
                size(&p.goal.lhs) + size(&p.goal.rhs),
                p.variables.len(),
                p.assumptions.len(),
                "optimum".into(),
            ),
            _ => continue,
        };
        rows.push(Quality {
            id: r.id.clone(),
            family,
            expression_size,
            proof_steps: steps(&r.evidence),
            variables,
            assumptions,
            optimum: matches!(r.source.claim, Claim::Optimum(..)),
            uses: *uses.get(&r.id).unwrap_or(&0),
            selection: String::new(),
        })
    }
    let mut families = BTreeSet::new();
    for i in 0..rows.len() {
        let diverse = families.insert(rows[i].family.clone());
        let dominated = rows
            .iter()
            .any(|x| x.family == rows[i].family && x.dominates(&rows[i]));
        rows[i].selection = if diverse {
            "family representative"
        } else if dominated {
            "deferred"
        } else {
            "non-dominated"
        }
        .into()
    }
    rows
}
pub fn round(path: &Path, mut run: Run) -> Result<()> {
    let mut counts = BTreeMap::<String, Counts>::new();
    let mut seen = BTreeMap::<String, Source>::new();
    let mut jobs = vec![];
    for j in run.queue {
        let count = counts.entry(j.generator.clone()).or_default();
        count.generated += 1;
        if let Some(other) = seen.insert(j.source.id()?, j.source.clone()) {
            if other != j.source {
                return Err("source collision".into());
            }
            count.duplicates += 1;
            // Retain alternate derivations, including proof-first constructions.
        }
        jobs.push(j)
    }
    run.queue = jobs;
    engine::start(path, &run)?;
    let lib = engine::resume(path, run.queue.len())?;
    for r in &lib.records[run.snapshot.len()..] {
        let c = counts
            .get_mut(&r.attempt.generator)
            .ok_or("unregistered generator")?;
        if r.attempt
            .observations
            .iter()
            .any(|s| s.starts_with("class transport"))
        {
            c.transported += 1;
        } else if !r.attempt.observations.is_empty() {
            c.screened += 1
        }
        match r.level {
            Level::Proved => c.verified += 1,
            Level::Disproved => c.refuted += 1,
            _ => c.unresolved += 1,
        }
    }
    lib.export(&path.join("archive.jsonl"))?;
    fs::write(
        path.join("statistics.json"),
        serde_json::to_vec_pretty(&counts)?,
    )?;
    fs::write(
        path.join("selection.json"),
        serde_json::to_vec_pretty(&rank(&lib))?,
    )?;
    Ok(())
}
pub fn generate(spec: &Spec, lib: &Library) -> Result<Vec<Job>> {
    let mut jobs = Vec::new();
    for method in [
        Method::Enumerate,
        Method::Squares,
        Method::Identities,
        Method::Mutate,
    ] {
        jobs.extend(method.generate(spec, lib)?)
    }
    Ok(jobs)
}
