//! Append-only journals. Indexes are disposable. Proof dependencies precede consumers.
use crate::{Result, evidence::Record};
use std::{
    collections::BTreeMap,
    fs::{File, OpenOptions},
    io::{BufRead, BufReader, Write},
    path::Path,
};
use verify::EvidenceLevel;

#[derive(Default)]
pub struct Library {
    pub records: Vec<Record>,
    by_id: BTreeMap<String, Vec<usize>>,
}
impl Library {
    pub fn load(path: &Path) -> Result<Self> {
        let mut lib = Self::default();
        for line in BufReader::new(File::open(path)?).lines() {
            lib.insert(serde_json::from_str(&line?)?)?;
        }
        Ok(lib)
    }
    pub fn contains(&self, id: &str) -> bool {
        self.by_id.contains_key(id)
    }
    pub fn insert(&mut self, r: Record) -> Result<()> {
        r.check(&r.source)?;
        if let Some(ids) = self.by_id.get(&r.id) {
            let old = &self.records[ids[0]];
            if old.source != r.source {
                return Err("claim ID collision".into());
            }
            if ids.iter().any(|i| {
                matches!(
                    (self.records[*i].level, r.level),
                    (EvidenceLevel::Proved, EvidenceLevel::Disproved)
                        | (EvidenceLevel::Disproved, EvidenceLevel::Proved)
                )
            }) {
                return Err("contradictory results".into());
            }
        }
        for dep in &r.dependencies {
            if dep == &r.id
                || !self.by_id.get(dep).is_some_and(|ids| {
                    ids.iter()
                        .any(|i| self.records[*i].level == EvidenceLevel::Proved)
                })
            {
                return Err(format!("missing or circular proof dependency {dep}").into());
            }
            // A second derivation can add edges to an existing claim.
            let mut stack = vec![dep];
            let mut seen = std::collections::BTreeSet::new();
            while let Some(id) = stack.pop() {
                if *id == r.id {
                    return Err("proof cycle".into());
                }
                if seen.insert(id) {
                    for i in &self.by_id[id] {
                        stack.extend(&self.records[*i].dependencies)
                    }
                }
            }
        }
        self.by_id
            .entry(r.id.clone())
            .or_default()
            .push(self.records.len());
        self.records.push(r);
        Ok(())
    }
    pub fn export(&self, path: &Path) -> Result<()> {
        let mut f = OpenOptions::new().write(true).create_new(true).open(path)?;
        for r in &self.records {
            r.check(&r.source)?;
            append(&mut f, r)?;
        }
        f.sync_all()?;
        Ok(())
    }
}
pub fn append(f: &mut File, r: &Record) -> Result<()> {
    let mut bytes = serde_json::to_vec(r)?;
    bytes.push(b'\n');
    f.write_all(&bytes)?;
    Ok(())
}
