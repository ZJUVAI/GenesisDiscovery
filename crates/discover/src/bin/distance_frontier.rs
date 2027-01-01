//! Select a missing boundary question from replayed results. Store one round.
use clap::Parser;
use discover::{Result, engine, evidence::Claim, generalize::distance, knowledge::Library};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};
use verify::{EvidenceLevel, distance::Goal};

#[derive(Parser)]
struct Args {
    input: PathBuf,
    output: PathBuf,
    #[arg(long)]
    archive: Option<PathBuf>,
    /// Ignore proofs from other widths.
    #[arg(long)]
    local: bool,
    /// Ask one question per power. Maximize the smaller of the two gains.
    #[arg(long, conflicts_with = "local")]
    adaptive: bool,
}
fn open(lib: &Library, target: Goal, local: bool) -> Result<Vec<Goal>> {
    if !target.valid() {
        return Err("invalid range".into());
    }
    let mut low = 0;
    let mut high = target.length + 1;
    let mut tried = BTreeSet::new();
    for r in &lib.records {
        let Claim::Distance(g) = r.source.claim else {
            continue;
        };
        if g.exponent != target.exponent || (local && g.width != target.width) {
            continue;
        }
        if g.width == target.width {
            tried.insert(g.length);
        }
        match r.level {
            EvidenceLevel::Proved if g.width >= target.width => {
                low = low.max(g.length.min(target.length))
            }
            EvidenceLevel::Disproved if g.width <= target.width => high = high.min(g.length),
            _ => (),
        }
    }
    if low >= high {
        return Err("inconsistent monotone bounds".into());
    }
    let mut choices: Vec<_> = (low + 1..high)
        .filter(|k| !tried.contains(k))
        .map(|length| Goal { length, ..target })
        .collect();
    choices.sort_by_key(|g| (2 * g.length).abs_diff(low + high));
    Ok(choices)
}
fn best(choices: &BTreeSet<Goal>) -> Option<Goal> {
    choices.iter().copied().max_by_key(|g| {
        let yes = choices
            .iter()
            .filter(|h| h.width <= g.width && h.length <= g.length)
            .count();
        let no = choices
            .iter()
            .filter(|h| h.width >= g.width && h.length >= g.length)
            .count();
        (yes.min(no), yes + no, std::cmp::Reverse(g.length), g.width)
    })
}
fn main() -> Result<()> {
    let args = Args::parse();
    let lib = args
        .archive
        .as_deref()
        .map(Library::load)
        .transpose()?
        .unwrap_or_default();
    let goals: Vec<Goal> = serde_json::from_slice(&std::fs::read(args.input)?)?;
    let mut batch = vec![];
    let mut pending = BTreeMap::<u32, BTreeSet<Goal>>::new();
    for target in goals {
        let choices = open(&lib, target, args.local)?;
        if args.adaptive {
            pending.entry(target.exponent).or_default().extend(choices);
        } else if let Some(g) = choices.first() {
            batch.push(*g)
        }
    }
    batch.extend(pending.values().filter_map(best));
    let mut run = distance::round(lib, batch, false, false)?;
    run.workers = 4;
    engine::start(&args.output, &run)
}
