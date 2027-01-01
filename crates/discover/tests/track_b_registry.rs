//! Integration tests for Track B exact series, lift-law, and PCF deduplication.

use discover::registry::{
    LiftDedupeVerdict, PCF_SHIFT_WINDOW, PROOFS_JSON_SHA256, PcfCandidate, PcfDedupeVerdict,
    SeriesDedupeVerdict, TrackBRegistry, combine_parent_levels, derive_links_from_source,
    load_links_gz, load_retained_series_jsonl, load_source_series_gz, normalize_series_row,
    pcf_tail_key, reference_pcf_library, sha256_hex, study_176_trial_15_row,
};
use flate2::{Compression, write::GzEncoder};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::io::Write;
use std::path::{Path, PathBuf};
use verify::EvidenceLevel;
use verify::series_lift::LiftParams;
use verify::series_links::{SeriesRow, check_linear_dependency};

fn repo_root() -> discover::Result<PathBuf> {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or("failed to resolve workspace root")?;
    Ok(root.to_path_buf())
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[test]
fn series_retained_exact_matches_and_full_source_replay() -> discover::Result<()> {
    let root = repo_root()?;
    let registry = TrackBRegistry::load_default(&root)?;
    let retained = load_retained_series_jsonl(&root.join("tools/v7/auto_series/retained.jsonl"))?;
    assert_eq!(retained.len(), 155);
    assert_eq!(registry.basis_rank(), 155);

    // Every retained row classifies as ExactMatch with its exact catalog ID and evidence level.
    let mut proved_count = 0usize;
    let mut numeric_count = 0usize;
    for rec in &retained {
        let id = rec.id.ok_or("retained row missing id")?;
        let verdict = registry.classify_series(&rec.row)?;
        match verdict {
            SeriesDedupeVerdict::ExactMatch { record_id, level } => {
                assert_eq!(record_id, format!("v7:{id}"));
                match level {
                    EvidenceLevel::Proved => proved_count += 1,
                    EvidenceLevel::Numeric => numeric_count += 1,
                    other => return Err(format!("unexpected level {other:?} for v7:{id}").into()),
                }
            }
            other => {
                return Err(format!("retained row v7:{id} got non-exact verdict {other:?}").into());
            }
        }
    }
    assert_eq!(proved_count, 154);
    assert_eq!(numeric_count, 1);

    // Re-derive links over all 1,359 source records and verify against links.json.gz.
    let source = load_source_series_gz(&root.join("tools/v9/formulas/source.jsonl.gz"))?;
    let archived = load_links_gz(&root.join("tools/v9/formulas/links.json.gz"))?;
    let derived = derive_links_from_source(&source)?;
    assert_eq!(derived.retained, 155);
    assert_eq!(derived.repeats, 32);
    assert_eq!(derived.combinations, 1172);
    assert_eq!(derived.replayed_dependencies, 1204);
    assert_eq!(derived.links, archived);

    // Verify a linear combination not in normal_forms replays through verify::series_links
    // and preserves evidence discipline (never promotes a numeric parent to proved).
    let basis_only: Vec<(String, SeriesRow, EvidenceLevel)> = registry
        .records()
        .iter()
        .filter(|r| r.id.starts_with("v7:"))
        .map(|r| (r.id.clone(), r.row.clone(), r.level))
        .collect();
    let basis_registry = TrackBRegistry::from_series_records(basis_only)?;
    let comb_rec = source
        .iter()
        .find(|r| r.group == "combination")
        .ok_or("no combination record in source.jsonl.gz")?;
    let comb_verdict = basis_registry.classify_series(&comb_rec.row)?;
    match comb_verdict {
        SeriesDedupeVerdict::LinearCombination {
            terms,
            derived_level,
        } => {
            assert!(!terms.is_empty());
            assert!(matches!(
                derived_level,
                EvidenceLevel::Proved | EvidenceLevel::Numeric
            ));
        }
        other => {
            return Err(
                format!("expected LinearCombination on basis registry, got {other:?}").into(),
            );
        }
    }

    // A synthetic combination using the sole numeric basis row (v7:138) must stay Numeric.
    let r138 = registry
        .records()
        .iter()
        .find(|r| r.id == "v7:138")
        .ok_or("missing v7:138")?;
    assert_eq!(r138.level, EvidenceLevel::Numeric);
    let r1 = registry
        .records()
        .iter()
        .find(|r| r.id == "v7:1")
        .ok_or("missing v7:1")?;
    assert_eq!(r1.level, EvidenceLevel::Proved);

    // Build a two-row partial-fraction combination in a small custom registry with one Numeric parent.
    let base_a = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        2,
        0,
        1,
        0,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    let base_b = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        19,
        0,
        1,
        0,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    // 1/(n*(n+1)) = 1/n - 1/(n+1), so sum = sum(base_a) - sum(base_b) -> 0 * synth?
    // Use 2/n - 1/(n+1) = (2 - 1)*synth = synth.
    let combo_row = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        2,
        19,
        2,
        -1,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    let small = TrackBRegistry::from_series_records(vec![
        (
            "p_proved".to_string(),
            base_a.clone(),
            EvidenceLevel::Proved,
        ),
        (
            "p_numeric".to_string(),
            base_b.clone(),
            EvidenceLevel::Numeric,
        ),
    ])?;
    let small_verdict = small.classify_series(&combo_row)?;
    assert_eq!(
        small_verdict,
        SeriesDedupeVerdict::LinearCombination {
            terms: vec![
                ("p_proved".to_string(), rat(2, 1)),
                ("p_numeric".to_string(), rat(-1, 1)),
            ],
            derived_level: EvidenceLevel::Numeric,
        }
    );
    assert_eq!(
        check_linear_dependency(&[
            (combo_row, rat(1, 1)),
            (base_a, rat(-2, 1)),
            (base_b, rat(1, 1)),
        ]),
        Some(())
    );

    // Genuinely independent synthetic SeriesRow classifies as Independent.
    let synthetic_independent = SeriesRow(
        [0, 0, 0, 0],
        1,
        7,
        0,
        2,
        0,
        1,
        0,
        false,
        "ln2".to_string(),
        1,
        1,
        0,
        0,
    );
    assert_eq!(
        registry.classify_series(&synthetic_independent)?,
        SeriesDedupeVerdict::Independent
    );

    Ok(())
}

#[test]
fn lift_triple_classification_and_domain_coverage() -> discover::Result<()> {
    let root = repo_root()?;
    let registry = TrackBRegistry::load_default(&root)?;

    let (total, canonical, scaled) = registry.verify_full_lift_domain()?;
    assert_eq!(total, 973);
    assert_eq!(canonical, 429);
    assert_eq!(scaled, 544);

    assert_eq!(
        registry.classify_lift_triple(&LiftParams { j: 3, m: 4, d: 2 }),
        LiftDedupeVerdict::Scaled {
            canonical: LiftParams { j: 3, m: 2, d: 1 },
            g: 2,
            scale: rat(1, 4),
        }
    );
    assert_eq!(
        registry.classify_lift_triple(&LiftParams { j: 3, m: 2, d: 1 }),
        LiftDedupeVerdict::Canonical {
            params: LiftParams { j: 3, m: 2, d: 1 },
        }
    );
    assert_eq!(
        registry.classify_lift_triple(&LiftParams { j: 99, m: 2, d: 1 }),
        LiftDedupeVerdict::OutsideCatalog {
            canonical: LiftParams { j: 99, m: 2, d: 1 },
            g: 1,
        }
    );

    Ok(())
}

#[test]
fn pcf_reference_classes_rescaling_shift_and_independence() -> discover::Result<()> {
    let library = reference_pcf_library();
    assert_eq!(library.len(), 32);

    let registry = TrackBRegistry::from_series_records(Vec::new())?;
    assert_eq!(registry.pcf_classes().len(), library.len());

    // Every reference PCF classifies back to its own distinct class at offset [24, 24].
    for (expected_class, entry) in library.iter().enumerate() {
        let verdict = registry.classify_pcf(&entry.candidate);
        assert_eq!(
            verdict,
            PcfDedupeVerdict::KnownEquivalent {
                class_id: expected_class,
                source: entry.source.clone(),
                offsets: [24, 24],
            }
        );
    }

    // Diagonal constant rescaling (B -> c*B, A -> c^2*A, Mobius [c*p, c*q, r, s]) collides.
    let dlmf_pi_idx = library
        .iter()
        .position(|e| e.source == "DLMF 4.25.4" && e.candidate.constant == "pi")
        .ok_or("missing DLMF 4.25.4 pi entry")?;
    let dlmf_pi = &library[dlmf_pi_idx].candidate;
    let c = 3i64;
    let rescaled = PcfCandidate {
        constant: dlmf_pi.constant.clone(),
        b_desc: dlmf_pi.b_desc.iter().map(|v| c * v).collect(),
        a_desc: dlmf_pi.a_desc.iter().map(|v| c * c * v).collect(),
        mobius: [
            c * dlmf_pi.mobius[0],
            c * dlmf_pi.mobius[1],
            dlmf_pi.mobius[2],
            dlmf_pi.mobius[3],
        ],
        b0_override: dlmf_pi.b0_override.map(|v| c * v),
    };
    assert_eq!(pcf_tail_key(dlmf_pi, 24), pcf_tail_key(&rescaled, 24));
    assert_eq!(
        registry.classify_pcf(&rescaled),
        PcfDedupeVerdict::KnownEquivalent {
            class_id: dlmf_pi_idx,
            source: "DLMF 4.25.4".to_string(),
            offsets: [24, 24],
        }
    );

    // Index-shifted PCF (shifted by +2 steps) collides at offsets [26, 24].
    // DLMF pi: B(n) = 2n + 1, A(n) = n^2, M = [0, 4, 1, 0].
    // Step i=0: x=1, y=1 => (p,q,r,s) = (1, 0, -1, 4)
    // Step i=1: x=3, y=4 => (p,q,r,s) = (-4, 16, 4, -12)
    // Shifted polynomials: B(n+2) = 2n + 5, A(n+2) = n^2 + 4n + 4.
    let shifted_pi = PcfCandidate {
        constant: "pi".to_string(),
        b_desc: vec![2, 5],
        a_desc: vec![1, 4, 4],
        mobius: [-4, 16, 4, -12],
        b0_override: None,
    };
    assert_eq!(
        registry.classify_pcf(&shifted_pi),
        PcfDedupeVerdict::KnownEquivalent {
            class_id: dlmf_pi_idx,
            source: "DLMF 4.25.4".to_string(),
            offsets: [26, 24],
        }
    );

    // Distinct synthetic PCF with certified tail classifies as NoMatchWithinBounds.
    let synthetic_pcf = PcfCandidate {
        constant: "pi".to_string(),
        b_desc: vec![5, 7],
        a_desc: vec![3, 1, 1],
        mobius: [0, 1, 1, 0],
        b0_override: None,
    };
    assert_eq!(
        registry.classify_pcf(&synthetic_pcf),
        PcfDedupeVerdict::NoMatchWithinBounds {
            shift_window: PCF_SHIFT_WINDOW,
        }
    );

    // Catalan with b0_override=Some(1) at shift_j=0 applies b0_override consistently
    // to both the primitive matrix and the first invariant ratio, and is scaling-invariant.
    let catalan = &library
        .iter()
        .find(|e| e.candidate.constant == "catalan")
        .ok_or("missing catalan entry")?
        .candidate;
    let key0 = pcf_tail_key(catalan, 0).ok_or("catalan shift_j=0 should succeed with b0=1")?;
    let cat_scaled = PcfCandidate {
        constant: catalan.constant.clone(),
        b_desc: catalan.b_desc.iter().map(|v| 3 * v).collect(),
        a_desc: catalan.a_desc.iter().map(|v| 9 * v).collect(),
        mobius: [
            3 * catalan.mobius[0],
            3 * catalan.mobius[1],
            catalan.mobius[2],
            catalan.mobius[3],
        ],
        b0_override: Some(3),
    };
    assert_eq!(pcf_tail_key(&cat_scaled, 0), Some(key0));
    // Without b0_override, Catalan has B(0) = 0 so shift_j = 0 must return None.
    let mut catalan_no_override = catalan.clone();
    catalan_no_override.b0_override = None;
    assert_eq!(pcf_tail_key(&catalan_no_override, 0), None);

    // Degenerate Mobius matrix classifies as UncertifiedTail.
    let degenerate_pcf = PcfCandidate {
        constant: "pi".to_string(),
        b_desc: vec![2, 1],
        a_desc: vec![1, 0, 0],
        mobius: [1, 2, 2, 4],
        b0_override: None,
    };
    assert_eq!(
        registry.classify_pcf(&degenerate_pcf),
        PcfDedupeVerdict::UncertifiedTail
    );

    Ok(())
}

#[test]
fn study_176_trial_15_is_independent_of_catalog() -> discover::Result<()> {
    let root = repo_root()?;
    let registry = TrackBRegistry::load_default(&root)?;
    let trial_15 = study_176_trial_15_row();
    assert_eq!(
        registry.classify_series(&trial_15)?,
        SeriesDedupeVerdict::Independent
    );
    Ok(())
}

#[test]
fn evidence_propagation_zero_rate_and_archive_tamper_guards() -> discover::Result<()> {
    // Pure-Rust SHA-256 matches FIPS 180-4 vectors and pinned proofs.json digest.
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let root = repo_root()?;
    assert_eq!(
        sha256_hex(&std::fs::read(root.join("tools/v9/proofs.json"))?),
        PROOFS_JSON_SHA256
    );

    // Evidence level propagation never invents Numeric from Unknown, Checked, or Disproved.
    assert_eq!(
        combine_parent_levels(&[EvidenceLevel::Proved, EvidenceLevel::Proved]),
        EvidenceLevel::Proved
    );
    assert_eq!(
        combine_parent_levels(&[EvidenceLevel::Proved, EvidenceLevel::Numeric]),
        EvidenceLevel::Numeric
    );
    for weak in [
        EvidenceLevel::Unknown,
        EvidenceLevel::Checked,
        EvidenceLevel::Disproved,
        EvidenceLevel::Known,
    ] {
        assert_eq!(
            combine_parent_levels(&[EvidenceLevel::Proved, weak]),
            EvidenceLevel::Unknown
        );
    }

    // classify_series propagates Unknown when a parent is Unknown, Checked, or Disproved.
    let base_a = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        2,
        0,
        1,
        0,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    let base_b = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        19,
        0,
        1,
        0,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    let combo_row = SeriesRow(
        [0, 0, 0, 0],
        1,
        5,
        0,
        2,
        19,
        2,
        -1,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    for weak in [
        EvidenceLevel::Unknown,
        EvidenceLevel::Checked,
        EvidenceLevel::Disproved,
    ] {
        let reg = TrackBRegistry::from_series_records(vec![
            ("p1".to_string(), base_a.clone(), EvidenceLevel::Proved),
            ("p2".to_string(), base_b.clone(), weak),
        ])?;
        assert_eq!(
            reg.classify_series(&combo_row)?,
            SeriesDedupeVerdict::LinearCombination {
                terms: vec![
                    ("p1".to_string(), rat(2, 1)),
                    ("p2".to_string(), rat(-1, 1))
                ],
                derived_level: EvidenceLevel::Unknown,
            }
        );
    }

    // Zero geometric rate (a == 0) is rejected.
    let zero_rate = SeriesRow(
        [0, 0, 0, 0],
        0,
        5,
        0,
        2,
        0,
        1,
        0,
        false,
        "synth".to_string(),
        1,
        1,
        0,
        0,
    );
    assert!(normalize_series_row(&zero_rate).is_err());

    // Tampered proofs.json and tampered links.json.gz are rejected by load_default.
    let tmp = std::env::temp_dir().join(format!("track_b_registry_tamper_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("tools/v7/auto_series"))?;
    std::fs::create_dir_all(tmp.join("tools/v9/formulas"))?;
    for rel in [
        "tools/v7/auto_series/retained.jsonl",
        "tools/v9/proofs.json",
        "tools/v9/formulas/source.jsonl.gz",
        "tools/v9/formulas/links.json.gz",
        "tools/v9/formulas/laws.json.gz",
    ] {
        std::fs::copy(root.join(rel), tmp.join(rel))?;
    }

    // Corrupt proofs.json (flip numeric -> proved on row 138): rejected by SHA-256 pin.
    let orig_proofs = std::fs::read_to_string(tmp.join("tools/v9/proofs.json"))?;
    std::fs::write(
        tmp.join("tools/v9/proofs.json"),
        orig_proofs.replacen("\"numeric\"", "\"proved\"", 1),
    )?;
    assert!(TrackBRegistry::load_default(&tmp).is_err());

    // Restore proofs.json, corrupt one coefficient in links.json.gz: rejected by series_links replay.
    std::fs::copy(
        root.join("tools/v9/proofs.json"),
        tmp.join("tools/v9/proofs.json"),
    )?;
    let mut links = load_links_gz(&root.join("tools/v9/formulas/links.json.gz"))?;
    let first_dep = links
        .iter_mut()
        .find(|m| !m.is_empty())
        .ok_or("no dependency in links.json.gz")?;
    if let Some(val) = first_dep.values_mut().next() {
        *val += rat(1, 1);
    }
    let serializable: Vec<std::collections::BTreeMap<String, String>> = links
        .iter()
        .map(|m| {
            m.iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect()
        })
        .collect();
    let json_bytes = serde_json::to_vec(&serializable)?;
    let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
    encoder.write_all(&json_bytes)?;
    let gz_bytes = encoder.finish()?;
    std::fs::write(tmp.join("tools/v9/formulas/links.json.gz"), gz_bytes)?;
    assert!(TrackBRegistry::load_default(&tmp).is_err());

    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}
