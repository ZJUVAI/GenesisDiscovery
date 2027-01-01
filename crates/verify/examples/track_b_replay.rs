//! Pure-Rust offline Track B replay harness.
//!
//! Independently verifies:
//! 1. SHA-256 digests of frozen V7/V9 source catalogs and subset equivalence.
//! 2. All 17 proof modes and parent-proof DAG bindings in `tools/v9/proofs.json`
//!    plus negative mutation checks.
//! 3. All 1,204 linear dependencies in `tools/v9/formulas/links.json.gz` over
//!    `tools/v9/formulas/source.jsonl.gz` plus 1,204 mutated rejections.
//! 4. Studies 542-543 (`reverse_log.json`, `odd.json`, `squares.json.gz`,
//!    `laws.json.gz`) via `verify::binomial_log` and `verify::series_lift`
//!    plus all negative mutation checks.

#[allow(dead_code)]
#[path = "v8_replay/source.rs"]
mod source;

use flate2::read::GzDecoder;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use source::Row;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use verify::binomial_log::odd::{Goal as OddGoal, Rule as OddRule};
use verify::binomial_log::{Goal as BinLogGoal, Proof as BinLogProof};
use verify::series::{
    BinomialProof, BinomialSum, Combination, IntegralSquare, LadderProof, LadderSum, Moment,
    ProductProof, ProductSum, Reuse, Series, Transport,
};
use verify::series_lift::{
    LiftParams, LiftWitness, OddSquareProof, check_lift_law, check_odd_square_interval_consistency,
    check_odd_square_point, expected_lift_coefficient, normalize_lift_params, scale_lift_witness,
};
use verify::series_links::{SeriesRow, check_linear_dependency};

const RETAINED_SHA256: &str = "274bceea35169a0df989796f6670e62f6e33ba42cf042f736f81bf53c356a3dd";
const SOURCE_JSONL_SHA256: &str =
    "620053758d459a15a261146122c113befc182e7d8ed4c6130016bd0f21d72fff";
const NIST_ABC_SHA256: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

type DynResult<T> = Result<T, Box<dyn Error>>;

// ---------------------------------------------------------------------------
// Self-contained pure-Rust FIPS 180-4 SHA-256
// ---------------------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for block in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (slot, word) in w.iter_mut().zip(block.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

fn gunzip_file(path: &Path) -> DynResult<Vec<u8>> {
    let raw = fs::read(path)?;
    let mut decoder = GzDecoder::new(raw.as_slice());
    let mut out = Vec::new();
    decoder.read_to_end(&mut out)?;
    Ok(out)
}

fn repo_root() -> DynResult<PathBuf> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or("failed to resolve workspace root")?;
    Ok(root.to_path_buf())
}

// ---------------------------------------------------------------------------
// Data models for frozen V9 JSON archives
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
struct ProofRow {
    level: String,
    proofs: BTreeMap<String, ProofEntry>,
}

#[derive(Deserialize)]
struct ProofEntry {
    goal: serde_json::Value,
    witness: serde_json::Value,
    parent: Option<String>,
}

#[derive(Deserialize)]
struct SourceRecord {
    row: SeriesRow,
    level: String,
    group: String,
    #[serde(default)]
    id: Option<u64>,
}

#[derive(Deserialize)]
struct OddFile {
    parents: Vec<BinLogProof>,
    rule: OddRule,
    goals: Vec<OddGoal>,
}

#[derive(Deserialize)]
struct ReverseLogFile {
    cases: Vec<(u8, i32, [BinLogGoal; 2], BinLogProof)>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawOddSquareProof {
    poly: Vec<String>,
    atanh: String,
    offset: String,
    log: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLiftWitness {
    poly: Vec<String>,
    coefficient: String,
}

#[derive(Serialize)]
struct SummaryReport {
    sha256_self_test: bool,
    retained_sha256: String,
    source_jsonl_sha256: String,
    retained_subset_match: bool,
    proofs: ProofsSummary,
    links: LinksSummary,
    studies_542_543: StudiesSummary,
}

#[derive(Serialize)]
struct ProofsSummary {
    modes_checked: usize,
    entries_verified: usize,
    proved_rows: usize,
    numeric_rows: Vec<String>,
    dag_edges_verified: usize,
    dag_cycle_guard_passed: bool,
    binding_mutations_rejected: usize,
    target_mutations_rejected: usize,
}

#[derive(Serialize)]
struct LinksSummary {
    total_records: usize,
    retained_records: usize,
    repeats_verified: usize,
    combinations_verified: usize,
    dependencies_verified: usize,
    mutations_rejected: usize,
    proved_records: usize,
    numeric_records: Vec<String>,
}

#[derive(Serialize)]
struct StudiesSummary {
    reverse_log_cases_verified: usize,
    reverse_log_goals_verified: usize,
    odd_goals_verified: usize,
    odd_square_points_verified: usize,
    odd_square_intervals_verified: usize,
    odd_square_mutations_rejected: usize,
    lift_laws_total_checked: usize,
    lift_laws_canonical: usize,
    lift_laws_scaled: usize,
    lift_laws_mutations_rejected: usize,
    square_specializations_verified: usize,
    square_specialization_distinct_laws: usize,
}

// ---------------------------------------------------------------------------
// Mode replay helpers
// ---------------------------------------------------------------------------

fn verify_typed<G: DeserializeOwned, W: DeserializeOwned>(
    entry: &ProofEntry,
    row: &Row,
    check: fn(&W, &G) -> Option<()>,
    bind: fn(&Row, &G) -> Option<()>,
) -> DynResult<()> {
    let goal: G = serde_json::from_value(entry.goal.clone())?;
    let witness: W = serde_json::from_value(entry.witness.clone())?;
    check(&witness, &goal).ok_or("proof verification failed")?;
    bind(row, &goal).ok_or("catalog binding failed")?;
    Ok(())
}

fn verify_entry_by_mode(mode: &str, entry: &ProofEntry, row: &Row) -> DynResult<()> {
    match mode {
        "search" => verify_typed::<Series, Moment>(entry, row, Moment::check, Row::recurrence),
        "square" => verify_typed::<Series, IntegralSquare>(
            entry,
            row,
            IntegralSquare::check,
            Row::recurrence,
        ),
        "ladder" => {
            verify_typed::<LadderSum, LadderProof>(entry, row, LadderProof::check, Row::ladder)
        }
        "binomial" => verify_typed::<BinomialSum, BinomialProof>(
            entry,
            row,
            BinomialProof::check,
            Row::binomial,
        ),
        "transport" => {
            verify_typed::<Series, Transport>(entry, row, Transport::check, Row::recurrence)
        }
        "product" => {
            verify_typed::<ProductSum, ProductProof>(entry, row, ProductProof::check, Row::product)
        }
        "reuse" => verify_typed::<Combination, Reuse>(entry, row, Reuse::check, Row::composition),
        "harmonic" => verify_typed::<verify::harmonic::Sum, verify::harmonic::Proof>(
            entry,
            row,
            verify::harmonic::Proof::check,
            Row::harmonic,
        ),
        "wz" => verify_typed::<verify::wz::Goal, verify::wz::Proof>(
            entry,
            row,
            verify::wz::Proof::check,
            Row::wz,
        ),
        "binomial_log" => verify_typed::<BinLogGoal, BinLogProof>(
            entry,
            row,
            BinLogProof::check,
            Row::binomial_log,
        ),
        "dilog" => verify_typed::<verify::dilog::Goal, verify::dilog::Proof>(
            entry,
            row,
            verify::dilog::Proof::check,
            Row::dilog,
        ),
        "shifted_wz" => verify_typed::<verify::shifted_wz::Goal, verify::shifted_wz::Proof>(
            entry,
            row,
            verify::shifted_wz::Proof::check,
            Row::shifted_wz,
        ),
        "diagonal" => {
            verify_typed::<verify::shifted_wz::diagonal::Goal, verify::shifted_wz::diagonal::Proof>(
                entry,
                row,
                verify::shifted_wz::diagonal::Proof::check,
                Row::diagonal,
            )
        }
        "half_origin" => {
            verify_typed::<verify::inverse_pi::origin::Goal, verify::inverse_pi::origin::Proof>(
                entry,
                row,
                verify::inverse_pi::origin::Proof::check,
                Row::half_origin,
            )
        }
        "inverse_pi" => verify_typed::<verify::inverse_pi::Goal, verify::inverse_pi::Proof>(
            entry,
            row,
            verify::inverse_pi::Proof::check,
            Row::inverse_pi,
        ),
        "modular_series" => {
            verify_typed::<verify::modular_series::Goal, verify::modular_series::Proof>(
                entry,
                row,
                verify::modular_series::Proof::check,
                Row::modular_series,
            )
        }
        "dougall" => {
            verify_typed::<verify::dougall::walk::Request, verify::dougall::walk::Certificate>(
                entry,
                row,
                verify::dougall::walk::Certificate::check,
                Row::dougall,
            )
        }
        _ => Err(format!("unknown proof mode: {mode}").into()),
    }
}

/// Mutate the first `BigRational` found in a JSON value by adding 1 to its numerator.
fn mutate_first_rational(val: &mut serde_json::Value) -> bool {
    if let Ok(q) = serde_json::from_value::<BigRational>(val.clone()) {
        let bumped = q + BigRational::one();
        if let Ok(encoded) = serde_json::to_value(bumped) {
            *val = encoded;
            return true;
        }
    }
    match val {
        serde_json::Value::Array(items) => {
            for item in items {
                if mutate_first_rational(item) {
                    return true;
                }
            }
            false
        }
        serde_json::Value::Object(map) => {
            for (_, v) in map.iter_mut() {
                if mutate_first_rational(v) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Verify that a directed graph of `(row_id, mode)` nodes is acyclic.
fn check_dag_acyclic(
    nodes: &BTreeSet<(String, String)>,
    edges: &BTreeMap<(String, String), (String, String)>,
) -> bool {
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut state: BTreeMap<(String, String), u8> = BTreeMap::new();
    for node in nodes {
        if state.get(node).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack = vec![node.clone()];
        let mut path: Vec<(String, String)> = Vec::new();
        while let Some(cur) = stack.pop() {
            match state.get(&cur).copied().unwrap_or(0) {
                2 => continue,
                1 => return false,
                _ => {
                    state.insert(cur.clone(), 1);
                    path.push(cur.clone());
                    if let Some(next) = edges.get(&cur) {
                        if !nodes.contains(next) {
                            return false;
                        }
                        if state.get(next).copied().unwrap_or(0) == 1 {
                            return false;
                        }
                        if state.get(next).copied().unwrap_or(0) == 0 {
                            stack.push(next.clone());
                        }
                    }
                }
            }
        }
        for visited in path {
            state.insert(visited, 2);
        }
    }
    true
}

fn parse_canonical(s: &str, max_len: usize) -> DynResult<BigRational> {
    if s.len() > max_len {
        return Err("rational string exceeds length cap".into());
    }
    let q = s.parse::<BigRational>()?;
    if q.to_string() != s {
        return Err(format!("non-canonical rational string: {s}").into());
    }
    Ok(q)
}

fn replay_proofs(
    root: &Path,
    retained_raw: &[(String, String, serde_json::Value)],
) -> DynResult<(BTreeMap<String, ProofRow>, ProofsSummary)> {
    let proofs_bytes = fs::read(root.join("tools/v9/proofs.json"))?;
    let proofs: BTreeMap<String, ProofRow> = serde_json::from_slice(&proofs_bytes)?;

    let mut original_levels: BTreeMap<String, String> = BTreeMap::new();
    let mut catalog_rows: BTreeMap<String, Row> = BTreeMap::new();
    let mut catalog_raw: BTreeMap<String, serde_json::Value> = BTreeMap::new();
    for (id, level, row_val) in retained_raw {
        let row: Row = serde_json::from_value(row_val.clone())?;
        original_levels.insert(id.clone(), level.clone());
        catalog_rows.insert(id.clone(), row);
        catalog_raw.insert(id.clone(), row_val.clone());
    }

    if proofs.len() != original_levels.len() || !proofs.keys().eq(original_levels.keys()) {
        return Err("proofs.json keys do not match retained.jsonl".into());
    }

    let mut modes_seen: BTreeSet<String> = BTreeSet::new();
    let mut dag_nodes: BTreeSet<(String, String)> = BTreeSet::new();
    let mut dag_edges: BTreeMap<(String, String), (String, String)> = BTreeMap::new();

    // Step 1: check evidence levels and parent-proof DAG bindings.
    for (k, prow) in &proofs {
        let expected_level = if prow.proofs.is_empty() {
            original_levels
                .get(k)
                .ok_or("missing original level")?
                .as_str()
        } else {
            "proved"
        };
        if prow.level != expected_level {
            return Err(format!("evidence level mismatch on row {k}").into());
        }
        for (mode, entry) in &prow.proofs {
            modes_seen.insert(mode.clone());
            dag_nodes.insert((k.clone(), mode.clone()));
            match mode.as_str() {
                "half_origin" => {
                    let parent_id = entry
                        .parent
                        .as_deref()
                        .ok_or("half_origin missing parent")?;
                    let parent_entry = proofs
                        .get(parent_id)
                        .and_then(|r| r.proofs.get("inverse_pi"))
                        .ok_or("half_origin missing inverse_pi parent")?;
                    let base = entry.witness.get("base").ok_or("missing base")?;
                    let inner = entry.witness.get("proof").ok_or("missing proof")?;
                    if &parent_entry.goal != base || &parent_entry.witness != inner {
                        return Err(format!("half_origin parent mismatch on row {k}").into());
                    }
                    dag_edges.insert(
                        (k.clone(), mode.clone()),
                        (parent_id.to_string(), "inverse_pi".to_string()),
                    );
                }
                "transport" | "product" => {
                    let parent_id = entry
                        .parent
                        .as_deref()
                        .ok_or("transport/product missing parent")?;
                    let parent_proofs = &proofs
                        .get(parent_id)
                        .ok_or("transport/product parent row not found")?
                        .proofs;
                    let src = entry.witness.get("proof").ok_or("missing proof")?;
                    let (parent_mode, expected_witness) = if let Some(sq) = src.get("square") {
                        ("square", sq)
                    } else {
                        ("search", src)
                    };
                    let parent_entry = parent_proofs
                        .get(parent_mode)
                        .ok_or("transport/product missing parent method")?;
                    let base = entry.witness.get("base").ok_or("missing base")?;
                    if &parent_entry.goal != base || &parent_entry.witness != expected_witness {
                        return Err(format!("{mode} parent mismatch on row {k}").into());
                    }
                    dag_edges.insert(
                        (k.clone(), mode.clone()),
                        (parent_id.to_string(), parent_mode.to_string()),
                    );
                }
                _ => {
                    if entry.parent.is_some() {
                        return Err(format!("unexpected parent on {mode} row {k}").into());
                    }
                }
            }
        }
    }

    if !check_dag_acyclic(&dag_nodes, &dag_edges) {
        return Err("parent-proof dependency graph contains a cycle or missing node".into());
    }

    // Verify that our DAG cycle guard rejects a synthetic cycle and a missing parent.
    let mut cycle_nodes = BTreeSet::new();
    cycle_nodes.insert(("a".to_string(), "transport".to_string()));
    cycle_nodes.insert(("b".to_string(), "transport".to_string()));
    let mut cycle_edges = BTreeMap::new();
    cycle_edges.insert(
        ("a".to_string(), "transport".to_string()),
        ("b".to_string(), "transport".to_string()),
    );
    cycle_edges.insert(
        ("b".to_string(), "transport".to_string()),
        ("a".to_string(), "transport".to_string()),
    );
    let mut missing_edges = BTreeMap::new();
    missing_edges.insert(
        ("a".to_string(), "transport".to_string()),
        ("missing".to_string(), "search".to_string()),
    );
    let dag_cycle_guard_passed = !check_dag_acyclic(&cycle_nodes, &cycle_edges)
        && !check_dag_acyclic(&cycle_nodes, &missing_edges);
    if !dag_cycle_guard_passed {
        return Err("DAG cycle/missing-parent guard failed".into());
    }

    // Step 2: verify every proof entry across all 17 modes + negative mutations.
    let mut entries_verified = 0usize;
    let mut proved_rows = 0usize;
    let mut numeric_rows = Vec::new();
    let mut binding_mutations_rejected = 0usize;
    let mut target_mutations_rejected = 0usize;
    let swap_row = catalog_rows
        .get("138")
        .ok_or("missing unresolved catalog row 138")?;

    for (k, prow) in &proofs {
        if prow.proofs.is_empty() {
            numeric_rows.push(k.clone());
            continue;
        }
        let row = catalog_rows.get(k).ok_or("missing catalog row")?;
        for (mode, entry) in &prow.proofs {
            verify_entry_by_mode(mode, entry, row)?;
            entries_verified += 1;

            // Negative check 1: swapped catalog binding must fail.
            if verify_entry_by_mode(mode, entry, swap_row).is_ok() {
                return Err(
                    format!("swapped binding unexpectedly passed on row {k} ({mode})").into(),
                );
            }
            binding_mutations_rejected += 1;

            // Negative check 2: corrupted goal rational must fail verification.
            let mut mutated_goal = entry.goal.clone();
            if !mutate_first_rational(&mut mutated_goal) {
                return Err(format!("failed to mutate goal on row {k} ({mode})").into());
            }
            let mutated_entry = ProofEntry {
                goal: mutated_goal,
                witness: entry.witness.clone(),
                parent: entry.parent.clone(),
            };
            if verify_entry_by_mode(mode, &mutated_entry, row).is_ok() {
                return Err(
                    format!("corrupted goal unexpectedly passed on row {k} ({mode})").into(),
                );
            }
            target_mutations_rejected += 1;
        }
        proved_rows += 1;
    }

    if modes_seen.len() != 17
        || entries_verified != 174
        || proved_rows != 154
        || numeric_rows != vec!["138".to_string()]
        || binding_mutations_rejected != 174
        || target_mutations_rejected != 174
    {
        return Err(format!(
            "proofs summary mismatch: modes={}, entries={}, proved={}, numeric={:?}",
            modes_seen.len(),
            entries_verified,
            proved_rows,
            numeric_rows
        )
        .into());
    }

    Ok((
        proofs,
        ProofsSummary {
            modes_checked: modes_seen.len(),
            entries_verified,
            proved_rows,
            numeric_rows,
            dag_edges_verified: dag_edges.len(),
            dag_cycle_guard_passed,
            binding_mutations_rejected,
            target_mutations_rejected,
        },
    ))
}

fn replay_links(
    root: &Path,
    records: &[SourceRecord],
    proofs: &BTreeMap<String, ProofRow>,
) -> DynResult<LinksSummary> {
    let links_raw = gunzip_file(&root.join("tools/v9/formulas/links.json.gz"))?;
    let links: Vec<BTreeMap<String, String>> = serde_json::from_slice(&links_raw)?;
    if links.len() != records.len() || records.len() != 1359 {
        return Err("links/records length mismatch".into());
    }

    let mut retained_records = 0usize;
    let mut repeats_verified = 0usize;
    let mut combinations_verified = 0usize;
    let mut mutations_rejected = 0usize;
    let mut levels: Vec<String> = Vec::with_capacity(records.len());
    let mut keys: Vec<String> = Vec::with_capacity(records.len());

    for (i, (rec, w)) in records.iter().zip(&links).enumerate() {
        if rec.level != "numeric" {
            return Err(format!("unexpected source level {} at record {i}", rec.level).into());
        }
        let key = match rec.id {
            Some(id) => format!("v7:{id}"),
            None => format!("match:{}", i + 1),
        };
        keys.push(key);

        if w.is_empty() != rec.id.is_some() {
            return Err(format!("basis/link mismatch at record {i}").into());
        }
        if w.is_empty() {
            retained_records += 1;
            let id_str = rec.id.ok_or("missing retained id")?.to_string();
            let lvl = proofs
                .get(&id_str)
                .ok_or("missing proof row for retained id")?
                .level
                .clone();
            levels.push(lvl);
            continue;
        }

        match rec.group.as_str() {
            "repeat" => repeats_verified += 1,
            "combination" => combinations_verified += 1,
            other => return Err(format!("unexpected derived group {other} at {i}").into()),
        }

        let mut trial: Vec<(SeriesRow, BigRational)> = Vec::with_capacity(w.len() + 1);
        trial.push((rec.row.clone(), BigRational::one()));
        let mut all_proved = true;
        for (j_str, c_str) in w {
            let k: usize = j_str.parse()?;
            if k >= i || records[k].id.is_none() || k.to_string() != *j_str {
                return Err(format!("invalid link parent {j_str} at record {i}").into());
            }
            let c = parse_canonical(c_str, 256)?;
            if c.is_zero() {
                return Err(format!("zero link weight at record {i}").into());
            }
            if levels[k] != "proved" {
                all_proved = false;
            }
            trial.push((records[k].row.clone(), -c));
        }

        check_linear_dependency(&trial)
            .ok_or_else(|| format!("linear dependency check failed at record {i}"))?;

        let mut mutated = trial;
        if let Some(last) = mutated.last_mut() {
            last.1 += BigRational::one();
        }
        if check_linear_dependency(&mutated).is_some() {
            return Err(format!("mutated dependency unexpectedly passed at record {i}").into());
        }
        mutations_rejected += 1;

        levels.push(if all_proved {
            "proved".to_string()
        } else {
            "numeric".to_string()
        });
    }

    let dependencies_verified = repeats_verified + combinations_verified;
    let proved_records = levels.iter().filter(|l| l.as_str() == "proved").count();
    let numeric_records: Vec<String> = keys
        .into_iter()
        .zip(levels)
        .filter_map(|(k, l)| (l != "proved").then_some(k))
        .collect();

    if retained_records != 155
        || repeats_verified != 32
        || combinations_verified != 1172
        || dependencies_verified != 1204
        || mutations_rejected != 1204
        || proved_records != 1357
        || numeric_records != vec!["v7:138".to_string(), "match:736".to_string()]
    {
        return Err(format!(
            "links summary mismatch: retained={retained_records}, repeats={repeats_verified}, \
             combinations={combinations_verified}, proved={proved_records}, numeric={numeric_records:?}"
        )
        .into());
    }

    Ok(LinksSummary {
        total_records: records.len(),
        retained_records,
        repeats_verified,
        combinations_verified,
        dependencies_verified,
        mutations_rejected,
        proved_records,
        numeric_records,
    })
}

fn replay_studies_542_543(
    root: &Path,
    proofs: &BTreeMap<String, ProofRow>,
) -> DynResult<StudiesSummary> {
    // 1. Replay reverse_log.json (36 distinct cases, 72 distinct binomial_log goals).
    let reverse_file: ReverseLogFile =
        serde_json::from_slice(&fs::read(root.join("tools/v9/reverse_log.json"))?)?;
    let mut seen_reverse_cases: BTreeSet<(u8, i32)> = BTreeSet::new();
    let mut reverse_log_goals_verified = 0usize;
    let mut expected_training_parents: Vec<BinLogProof> = Vec::new();
    for (h, k, pair, proof) in &reverse_file.cases {
        if *k <= 1 {
            return Err(format!("invalid reverse_log denominator k={k}").into());
        }
        if !seen_reverse_cases.insert((*h, *k)) {
            return Err(format!("duplicate reverse_log case ({h}, {k})").into());
        }
        if serde_json::to_value(&pair[0])? == serde_json::to_value(&pair[1])? {
            return Err(format!("duplicate reverse_log pair on ({h}, {k})").into());
        }
        let r = BigRational::new(BigInt::one(), BigInt::from(*k));
        let expected_arg = (BigRational::one() + &r) / (BigRational::one() - &r);
        for (side, goal) in pair.iter().enumerate() {
            if goal.h != *h || goal.argument != expected_arg {
                return Err("reverse_log argument mismatch".into());
            }
            proof
                .check(goal)
                .ok_or("reverse_log binomial_log check failed")?;
            reverse_log_goals_verified += 1;
            if (*h, *k) == (1, 3) {
                let base_id = if side == 0 { "96" } else { "114" };
                let catalog_goal = &proofs
                    .get(base_id)
                    .and_then(|r| r.proofs.get("binomial_log"))
                    .ok_or("missing catalog binomial_log overlap")?
                    .goal;
                if serde_json::to_value(goal)? != *catalog_goal {
                    return Err("reverse_log catalog overlap mismatch".into());
                }
            }
        }
        if *h <= 3 && *k == 2 * i32::from(*h) + 1 {
            expected_training_parents.push(proof.clone());
        }
    }
    let reverse_log_cases_verified = seen_reverse_cases.len();
    if reverse_log_cases_verified != 36
        || reverse_log_goals_verified != 72
        || expected_training_parents.len() != 3
    {
        return Err("reverse_log exact case/goal count mismatch".into());
    }

    // 2. Replay odd.json (276 distinct odd-shift goals).
    let odd_file: OddFile = serde_json::from_slice(&fs::read(root.join("tools/v9/odd.json"))?)?;
    if serde_json::to_value(&odd_file.parents)? != serde_json::to_value(&expected_training_parents)?
    {
        return Err("odd.json training parents mismatch".into());
    }
    let mut seen_odd_goals: BTreeSet<(u8, i8, BigRational)> = BTreeSet::new();
    let mut odd_goals_verified = 0usize;
    for g in &odd_file.goals {
        if !seen_odd_goals.insert((g.h, g.shift, g.r.clone())) {
            return Err(format!("duplicate odd goal ({}, {}, {})", g.h, g.shift, g.r).into());
        }
        odd_file.rule.check(g).ok_or("odd.json rule check failed")?;
        odd_goals_verified += 1;
    }
    if odd_goals_verified != 276 || seen_odd_goals.len() != 276 {
        return Err("odd.json exact goal count mismatch".into());
    }

    // 3. Replay squares.json.gz (138 odd_square points + 138 interval checks + 690 mutations).
    let pos_goals: Vec<&OddGoal> = odd_file.goals.iter().filter(|g| g.shift > 0).collect();
    let squares_raw: Vec<RawOddSquareProof> = serde_json::from_slice(&gunzip_file(
        &root.join("tools/v9/formulas/squares.json.gz"),
    )?)?;
    if pos_goals.len() != 138 || squares_raw.len() != 138 {
        return Err("expected 138 positive-shift odd goals and square proofs".into());
    }
    let mut parsed_squares: Vec<(&OddGoal, OddSquareProof)> = Vec::with_capacity(138);
    let mut odd_square_points_verified = 0usize;
    let mut odd_square_intervals_verified = 0usize;
    let mut odd_square_mutations_rejected = 0usize;

    for (g, raw) in pos_goals.iter().zip(&squares_raw) {
        let proof = OddSquareProof {
            poly: raw
                .poly
                .iter()
                .map(|s| parse_canonical(s, 2048))
                .collect::<DynResult<Vec<_>>>()?,
            atanh: parse_canonical(&raw.atanh, 2048)?,
            offset: parse_canonical(&raw.offset, 2048)?,
            log: parse_canonical(&raw.log, 2048)?,
        };
        check_odd_square_point(g, &odd_file.rule, &proof)
            .ok_or("odd_square point verification failed")?;
        odd_square_points_verified += 1;

        check_odd_square_interval_consistency(g, &proof, 32)
            .ok_or("odd_square interval consistency failed")?;
        odd_square_intervals_verified += 1;

        // 5 mutations per point = 690 total.
        let mut bad_offset = proof.clone();
        bad_offset.offset += BigRational::one();
        let mut bad_log = proof.clone();
        bad_log.log += BigRational::one();
        let mut bad_atanh = proof.clone();
        bad_atanh.atanh += BigRational::one();
        let mut bad_poly = proof.clone();
        if let Some(last) = bad_poly.poly.last_mut() {
            *last += BigRational::one();
        }
        let mut bad_goal = (*g).clone();
        bad_goal.shift += 2;

        for (mg, mp) in [
            (*g, &bad_offset),
            (*g, &bad_log),
            (*g, &bad_atanh),
            (*g, &bad_poly),
            (&bad_goal, &proof),
        ] {
            if check_odd_square_point(mg, &odd_file.rule, mp).is_some() {
                return Err("mutated odd_square unexpectedly passed".into());
            }
            odd_square_mutations_rejected += 1;
        }

        parsed_squares.push((g, proof));
    }

    // 4. Replay laws.json.gz (973 parameter laws: 429 canonical + 544 scaled + 1,951 mutations).
    let mut domain: Vec<LiftParams> = Vec::new();
    let mut unique_set: BTreeSet<LiftParams> = BTreeSet::new();
    for j in 2..=25usize {
        for m in 1..=6usize {
            for d in 1..=15usize {
                if (j - 1) * d % m == 0 && (j - 1) * d <= 72 * m {
                    let params = LiftParams { j, m, d };
                    domain.push(params);
                    let (norm, _) =
                        normalize_lift_params(&params).ok_or("normalize failed on domain")?;
                    unique_set.insert(norm);
                }
            }
        }
    }
    let unique: Vec<LiftParams> = unique_set.into_iter().collect();
    if domain.len() != 973 || unique.len() != 429 {
        return Err("unexpected lift domain sizes".into());
    }

    let laws_raw: Vec<RawLiftWitness> =
        serde_json::from_slice(&gunzip_file(&root.join("tools/v9/formulas/laws.json.gz"))?)?;
    if laws_raw.len() != unique.len() {
        return Err("laws.json.gz length mismatch".into());
    }

    let mut bank: BTreeMap<LiftParams, LiftWitness> = BTreeMap::new();
    for (params, raw) in unique.iter().zip(&laws_raw) {
        let witness = LiftWitness {
            poly: raw
                .poly
                .iter()
                .map(|s| parse_canonical(s, 256))
                .collect::<DynResult<Vec<_>>>()?,
            coefficient: parse_canonical(&raw.coefficient, 256)?,
        };
        bank.insert(*params, witness);
    }

    let mut lift_laws_canonical = 0usize;
    let mut lift_laws_scaled = 0usize;
    let mut lift_laws_mutations_rejected = 0usize;

    for (i, params) in domain.iter().enumerate() {
        let (base, g) = normalize_lift_params(params).ok_or("normalize failed")?;
        if g == 1 {
            lift_laws_canonical += 1;
        } else {
            lift_laws_scaled += 1;
        }
        let base_witness = bank.get(&base).ok_or("missing canonical witness")?;
        let witness = scale_lift_witness(base_witness, g).ok_or("scale witness failed")?;

        let expected_c =
            expected_lift_coefficient(params).ok_or("expected_lift_coefficient failed")?;
        if witness.coefficient != expected_c {
            return Err("lift coefficient product mismatch".into());
        }
        check_lift_law(params, &witness).ok_or("lift law check failed")?;

        let mut bad_zero = witness.clone();
        bad_zero.coefficient = BigRational::zero();
        let mut bad_poly = witness.clone();
        let idx = i % bad_poly.poly.len();
        bad_poly.poly[idx] += BigRational::one();

        for bad in [&bad_zero, &bad_poly] {
            if check_lift_law(params, bad).is_some() {
                return Err("mutated lift law unexpectedly passed".into());
            }
            lift_laws_mutations_rejected += 1;
        }
    }

    let first_witness = bank
        .get(&unique[0])
        .ok_or("missing first canonical witness")?;
    for invalid in [
        LiftParams { j: 1, m: 1, d: 1 },
        LiftParams { j: 3, m: 0, d: 1 },
        LiftParams { j: 3, m: 2, d: 0 },
        LiftParams { j: 2, m: 3, d: 1 },
        LiftParams { j: 25, m: 1, d: 4 },
    ] {
        if check_lift_law(&invalid, first_witness).is_some() {
            return Err("invalid lift triple unexpectedly passed".into());
        }
        lift_laws_mutations_rejected += 1;
    }

    // 5. Cross-check square specializations against canonical lift laws.
    let mut square_specializations_verified = 0usize;
    let mut distinct_square_laws: BTreeSet<LiftParams> = BTreeSet::new();
    for (g, sq) in &parsed_squares {
        let params = LiftParams {
            j: 2 * usize::from(g.h) + 1,
            m: 2,
            d: usize::try_from(g.shift)?,
        };
        let law = bank
            .get(&params)
            .ok_or("missing canonical law for square specialization")?;
        if sq.poly != law.poly || sq.atanh != law.coefficient {
            return Err("square specialization mismatch against lift law".into());
        }
        distinct_square_laws.insert(params);
        square_specializations_verified += 1;
    }

    let lift_laws_total_checked = lift_laws_canonical + lift_laws_scaled;
    let square_specialization_distinct_laws = distinct_square_laws.len();
    if reverse_log_cases_verified != 36
        || reverse_log_goals_verified != 72
        || odd_goals_verified != 276
        || odd_square_points_verified != 138
        || odd_square_intervals_verified != 138
        || odd_square_mutations_rejected != 690
        || lift_laws_total_checked != 973
        || lift_laws_canonical != 429
        || lift_laws_scaled != 544
        || lift_laws_mutations_rejected != 1951
        || square_specializations_verified != 138
        || square_specialization_distinct_laws != 69
    {
        return Err("studies 542-543 count mismatch".into());
    }

    Ok(StudiesSummary {
        reverse_log_cases_verified,
        reverse_log_goals_verified,
        odd_goals_verified,
        odd_square_points_verified,
        odd_square_intervals_verified,
        odd_square_mutations_rejected,
        lift_laws_total_checked,
        lift_laws_canonical,
        lift_laws_scaled,
        lift_laws_mutations_rejected,
        square_specializations_verified,
        square_specialization_distinct_laws,
    })
}

fn run() -> DynResult<()> {
    // 1. Self-test pure-Rust SHA-256 against NIST "abc" vector.
    let abc_digest = sha256_hex(b"abc");
    if abc_digest != NIST_ABC_SHA256 {
        return Err(format!("SHA-256 self-test failed: got {abc_digest}").into());
    }

    let root = repo_root()?;

    // 2. Verify catalog SHA-256 digests and 155-row subset equality.
    let retained_bytes = fs::read(root.join("tools/v7/auto_series/retained.jsonl"))?;
    let retained_sha256 = sha256_hex(&retained_bytes);
    if retained_sha256 != RETAINED_SHA256 {
        return Err(format!("retained.jsonl digest mismatch: {retained_sha256}").into());
    }

    let source_bytes = gunzip_file(&root.join("tools/v9/formulas/source.jsonl.gz"))?;
    let source_jsonl_sha256 = sha256_hex(&source_bytes);
    if source_jsonl_sha256 != SOURCE_JSONL_SHA256 {
        return Err(format!("source.jsonl.gz digest mismatch: {source_jsonl_sha256}").into());
    }

    let retained_text = std::str::from_utf8(&retained_bytes)?;
    let retained_values: Vec<serde_json::Value> = retained_text
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    let source_text = std::str::from_utf8(&source_bytes)?;
    let source_values: Vec<serde_json::Value> = source_text
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    let source_id_values: Vec<&serde_json::Value> = source_values
        .iter()
        .filter(|v| v.get("id").is_some())
        .collect();
    let retained_refs: Vec<&serde_json::Value> = retained_values.iter().collect();
    if source_id_values.len() != 155 || source_id_values != retained_refs {
        return Err("155 id records in source.jsonl.gz do not equal retained.jsonl".into());
    }

    let retained_rows: Vec<(String, String, serde_json::Value)> = retained_values
        .iter()
        .map(|v| -> DynResult<_> {
            let id = v
                .get("id")
                .and_then(serde_json::Value::as_u64)
                .ok_or("missing id")?
                .to_string();
            let level = v
                .get("level")
                .and_then(serde_json::Value::as_str)
                .ok_or("missing level")?
                .to_string();
            let row = v.get("row").ok_or("missing row")?.clone();
            Ok((id, level, row))
        })
        .collect::<DynResult<_>>()?;

    let source_records: Vec<SourceRecord> = source_text
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;

    // 3. Replay all 17 proof modes in proofs.json + DAG checks + negative mutations.
    let (proofs, proofs_summary) = replay_proofs(&root, &retained_rows)?;

    // 4. Replay all 1,204 linear dependencies in links.json.gz + negative mutations.
    let links_summary = replay_links(&root, &source_records, &proofs)?;

    // 5. Replay Studies 542-543 (reverse_log, odd, squares, laws) + negative mutations.
    let studies_summary = replay_studies_542_543(&root, &proofs)?;

    let report = SummaryReport {
        sha256_self_test: true,
        retained_sha256,
        source_jsonl_sha256,
        retained_subset_match: true,
        proofs: proofs_summary,
        links: links_summary,
        studies_542_543: studies_summary,
    };
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("track_b_replay error: {err}");
        std::process::exit(1);
    }
}
