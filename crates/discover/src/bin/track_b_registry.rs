//! CLI for Track B exact series, lift-law, and PCF deduplication.

use clap::Parser;
use discover::registry::{
    PcfCandidate, PcfDedupeVerdict, SeriesDedupeVerdict, TrackBRegistry, derive_links_from_source,
    load_links_gz, load_source_series_gz, reference_pcf_library, study_176_trial_15_row,
};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use verify::series_links::SeriesRow;

#[derive(Parser)]
#[command(about = "Track B exact deduplication registry for series, lift laws, and PCFs")]
struct Cli {
    /// Repository root containing tools/v7 and tools/v9 archives.
    #[arg(long, default_value = ".")]
    root: PathBuf,

    /// Run full self-check against source.jsonl.gz, links.json.gz, laws.json.gz, PCFs, and Trial 15.
    #[arg(long)]
    self_check: bool,

    /// Classify a candidate SeriesRow JSON string or path to a JSON file.
    #[arg(long, value_name = "JSON_OR_FILE")]
    check_series: Option<String>,

    /// Classify a candidate PcfCandidate JSON string or path to a JSON file.
    #[arg(long, value_name = "JSON_OR_FILE")]
    check_pcf: Option<String>,
}

fn read_json_arg(arg: &str) -> discover::Result<String> {
    let path = Path::new(arg);
    if path.is_file() {
        Ok(std::fs::read_to_string(path)?)
    } else {
        Ok(arg.to_string())
    }
}

fn series_verdict_json(verdict: &SeriesDedupeVerdict) -> Value {
    match verdict {
        SeriesDedupeVerdict::ExactMatch { record_id, level } => json!({
            "verdict": "exact_match",
            "record_id": record_id,
            "level": level,
        }),
        SeriesDedupeVerdict::LinearCombination {
            terms,
            derived_level,
        } => {
            let term_list: Vec<Value> = terms
                .iter()
                .map(|(id, coeff)| {
                    json!({
                        "record_id": id,
                        "coeff": coeff.to_string(),
                    })
                })
                .collect();
            json!({
                "verdict": "linear_combination",
                "terms": term_list,
                "derived_level": derived_level,
            })
        }
        SeriesDedupeVerdict::Independent => json!({
            "verdict": "independent",
        }),
    }
}

fn pcf_verdict_json(verdict: &PcfDedupeVerdict) -> Value {
    match verdict {
        PcfDedupeVerdict::KnownEquivalent {
            class_id,
            source,
            offsets,
        } => json!({
            "verdict": "known_equivalent",
            "class_id": class_id,
            "source": source,
            "offsets": offsets,
        }),
        PcfDedupeVerdict::NoMatchWithinBounds { shift_window } => json!({
            "verdict": "no_match_within_bounds",
            "shift_window": shift_window,
        }),
        PcfDedupeVerdict::UncertifiedTail => json!({
            "verdict": "uncertified_tail",
        }),
    }
}

fn run_self_check(root: &Path) -> discover::Result<Value> {
    let registry = TrackBRegistry::load_default(root)?;
    let source_records = load_source_series_gz(&root.join("tools/v9/formulas/source.jsonl.gz"))?;
    let archived_links = load_links_gz(&root.join("tools/v9/formulas/links.json.gz"))?;
    let derived = derive_links_from_source(&source_records)?;

    if derived.links != archived_links {
        return Err("derived series links do not match tools/v9/formulas/links.json.gz".into());
    }
    if derived.retained != 155
        || derived.repeats != 32
        || derived.combinations != 1172
        || derived.replayed_dependencies != 1204
    {
        return Err(format!(
            "unexpected series link counts: retained={} repeats={} combinations={} replayed={}",
            derived.retained, derived.repeats, derived.combinations, derived.replayed_dependencies
        )
        .into());
    }

    let (lift_domain_total, lift_canonical, lift_scaled) = registry.verify_full_lift_domain()?;
    if lift_domain_total != 973 || lift_canonical != 429 || lift_scaled != 544 {
        return Err(format!(
            "unexpected lift counts: total={lift_domain_total} canonical={lift_canonical} scaled={lift_scaled}"
        )
        .into());
    }

    let pcf_library_count = reference_pcf_library().len();
    let pcf_class_count = registry.pcf_classes().len();
    if pcf_library_count != 32 || pcf_class_count != 32 {
        return Err(format!(
            "unexpected PCF reference counts: library_entries={pcf_library_count} distinct_classes={pcf_class_count} (expected 32 and 32)"
        )
        .into());
    }

    let trial_15_row = study_176_trial_15_row();
    let trial_15_verdict = registry.classify_series(&trial_15_row)?;
    if trial_15_verdict != SeriesDedupeVerdict::Independent {
        return Err(format!(
            "expected Study 176 Trial 15 to classify as Independent, got {trial_15_verdict:?}"
        )
        .into());
    }

    Ok(json!({
        "status": "ok",
        "series": {
            "source_total": source_records.len(),
            "retained": derived.retained,
            "repeats": derived.repeats,
            "combinations": derived.combinations,
            "replayed_dependencies": derived.replayed_dependencies,
            "links_exact_match": true,
            "basis_rank": registry.basis_rank(),
        },
        "lift_laws": {
            "domain_total": lift_domain_total,
            "canonical": lift_canonical,
            "scaled": lift_scaled,
            "verified_laws": lift_domain_total,
        },
        "pcf_reference": {
            "library_entries": pcf_library_count,
            "distinct_classes": pcf_class_count,
            "indexed_tail_keys": registry.pcf_index().len(),
        },
        "study_176_trial_15": {
            "row": trial_15_row,
            "classification": series_verdict_json(&trial_15_verdict),
        },
    }))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let mut ran = false;

    if cli.self_check {
        let report = run_self_check(&cli.root)?;
        println!("{}", serde_json::to_string_pretty(&report)?);
        ran = true;
    }

    if let Some(arg) = &cli.check_series {
        let registry = TrackBRegistry::load_default(&cli.root)?;
        let raw = read_json_arg(arg)?;
        let row: SeriesRow = serde_json::from_str(&raw)?;
        let verdict = registry.classify_series(&row)?;
        println!(
            "{}",
            serde_json::to_string_pretty(&series_verdict_json(&verdict))?
        );
        ran = true;
    }

    if let Some(arg) = &cli.check_pcf {
        let registry = TrackBRegistry::load_default(&cli.root)?;
        let raw = read_json_arg(arg)?;
        let candidate: PcfCandidate = serde_json::from_str(&raw)?;
        let verdict = registry.classify_pcf(&candidate);
        println!(
            "{}",
            serde_json::to_string_pretty(&pcf_verdict_json(&verdict))?
        );
        ran = true;
    }

    if !ran {
        return Err("specify one of --self-check, --check-series, or --check-pcf".into());
    }

    Ok(())
}
