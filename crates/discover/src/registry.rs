//! Exact Track B deduplication registry for series, lift laws, and PCFs.
//!
//! Every linear dependence is replayed through `verify::series_links`.
//! Deduplication establishes dependence and does not promote evidence levels.

use crate::Result;
use flate2::read::GzDecoder;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
use verify::EvidenceLevel;
use verify::pcf::UniPoly;
use verify::series_lift::{
    LiftParams, LiftWitness, check_lift_law, normalize_lift_params, scale_lift_witness,
};
use verify::series_links::{SHIFT, SeriesRow, check_linear_dependency};

/// Pinned SHA-256 digest of the `track_b_replay`-verified `tools/v9/proofs.json` bundle.
pub const PROOFS_JSON_SHA256: &str =
    "fa41429c8bbdb53fbb4a40ad2a4e75e6796260d5c7d349a1073dd76f2fd6019a";
/// Pinned SHA-256 digest of `tools/v7/auto_series/retained.jsonl`.
pub const RETAINED_JSONL_SHA256: &str =
    "274bceea35169a0df989796f6670e62f6e33ba42cf042f736f81bf53c356a3dd";
/// Pinned SHA-256 digest of decompressed `tools/v9/formulas/source.jsonl.gz`.
pub const SOURCE_JSONL_DECOMPRESSED_SHA256: &str =
    "620053758d459a15a261146122c113befc182e7d8ed4c6130016bd0f21d72fff";

/// Bounded reference shift window indexed for PCF tail-key matching.
pub const PCF_SHIFT_WINDOW: [usize; 2] = [12, 36];
/// Query tail offset used by [`TrackBRegistry::classify_pcf`].
pub const PCF_QUERY_OFFSET: usize = 24;

/// Compute the lowercase hex SHA-256 digest of `data` in pure Rust (FIPS 180-4).
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((data.len() + 9).div_ceil(64) * 64);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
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
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        hex.push_str(&format!("{word:08x}"));
    }
    hex
}

/// Combine parent evidence levels for a verified linear dependence.
///
/// Returns [`EvidenceLevel::Proved`] iff every parent is [`EvidenceLevel::Proved`],
/// [`EvidenceLevel::Numeric`] iff every parent is [`EvidenceLevel::Proved`] or
/// [`EvidenceLevel::Numeric`] with at least one [`EvidenceLevel::Numeric`],
/// and [`EvidenceLevel::Unknown`] otherwise. Never invents or promotes evidence.
pub fn combine_parent_levels(levels: &[EvidenceLevel]) -> EvidenceLevel {
    if levels.is_empty() {
        return EvidenceLevel::Unknown;
    }
    if levels.iter().all(|&l| l == EvidenceLevel::Proved) {
        EvidenceLevel::Proved
    } else if levels
        .iter()
        .all(|&l| matches!(l, EvidenceLevel::Proved | EvidenceLevel::Numeric))
    {
        EvidenceLevel::Numeric
    } else {
        EvidenceLevel::Unknown
    }
}

/// Canonical partial-fraction basis atom for a series statement.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SeriesAtom {
    /// Constant term contributed by `n = 0`.
    Constant,
    /// Named constant target label.
    Target(String),
    /// Inverse-index power `1 / n^s` with normalized exponents and reduced rate `a / b`.
    Power {
        exp: [i8; 4],
        a: i32,
        b: i32,
        s: i32,
    },
    /// Harmonic factor `H_r(k * n) / n^s` with normalized exponents and reduced rate `a / b`.
    Harmonic {
        exp: [i8; 4],
        a: i32,
        b: i32,
        s: u8,
        id: u8,
    },
    /// Shifted pole `1 / (m * n + d)^r` with normalized exponents and reduced rate `a / b`.
    Shift {
        exp: [i8; 4],
        a: i32,
        b: i32,
        m: i32,
        d: i32,
        r: u8,
    },
}

/// Sparse exact normal form of a [`SeriesRow`].
pub type SeriesVector = BTreeMap<SeriesAtom, BigRational>;

/// Raw series record loaded from `tools/v9/formulas/source.jsonl.gz` or `retained.jsonl`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSeriesRecord {
    pub row: SeriesRow,
    #[serde(default)]
    pub id: Option<usize>,
    #[serde(default)]
    pub group: String,
    #[serde(default)]
    pub source: String,
    #[serde(default)]
    pub level: Option<EvidenceLevel>,
}

/// Indexed series entry inside [`TrackBRegistry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedSeriesRecord {
    pub id: String,
    pub row: SeriesRow,
    pub level: EvidenceLevel,
    pub vector: SeriesVector,
}

/// Exact classification verdict for a candidate [`SeriesRow`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeriesDedupeVerdict {
    /// Candidate has the same normal form as an indexed record.
    ExactMatch {
        record_id: String,
        level: EvidenceLevel,
    },
    /// Candidate equals an exact rational linear combination of retained basis rows.
    ///
    /// Every returned combination has passed [`check_linear_dependency`].
    LinearCombination {
        terms: Vec<(String, BigRational)>,
        derived_level: EvidenceLevel,
    },
    /// Candidate is linearly independent of all indexed basis rows.
    Independent,
}

/// Summary of exact Gaussian elimination and verifier replay over a source series list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveLinksReport {
    pub links: Vec<BTreeMap<usize, BigRational>>,
    pub retained: usize,
    pub repeats: usize,
    pub combinations: usize,
    pub replayed_dependencies: usize,
}

/// Exact classification verdict for a lift-law parameter triple `(j, m, d)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiftDedupeVerdict {
    /// Triple is already a canonical entry (`gcd(m, d) == 1`) in the lift catalog.
    Canonical { params: LiftParams },
    /// Triple scales a canonical catalog entry by `g = gcd(m, d) > 1` with factor `1 / g^2`.
    Scaled {
        canonical: LiftParams,
        g: usize,
        scale: BigRational,
    },
    /// Normalized triple is not present in the loaded lift catalog.
    OutsideCatalog { canonical: LiftParams, g: usize },
}

/// Candidate Polynomial Continued Fraction (PCF) with descending polynomial coefficients.
///
/// The recurrence is `v_n = B(n) + A(n + 1) / v_{n + 1}` with `v_0 = (p * C + q) / (r * C + s)`
/// for target `constant`, where `b_desc` gives `B(n)` and `a_desc` gives `A(n)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PcfCandidate {
    pub constant: String,
    pub b_desc: Vec<i64>,
    pub a_desc: Vec<i64>,
    pub mobius: [i64; 4],
    #[serde(default)]
    pub b0_override: Option<i64>,
}

/// Built-in reference PCF family entry ported from `tools/v7/library.py`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PcfLibraryEntry {
    pub candidate: PcfCandidate,
    pub source: String,
    pub eligible: bool,
}

/// Exact shift-invariant and scaling-invariant PCF tail signature.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PcfTailKey {
    pub constant: String,
    pub matrix: [BigInt; 4],
    pub ratios: [BigRational; 13],
}

/// Canonical reference PCF class stored in [`TrackBRegistry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcfReferenceClass {
    pub class_id: usize,
    pub source: String,
    pub eligible: bool,
    pub representative: PcfCandidate,
}

/// Exact classification verdict for a candidate [`PcfCandidate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PcfDedupeVerdict {
    /// Candidate matches a reference PCF class up to exact shift and diagonal scaling.
    KnownEquivalent {
        class_id: usize,
        source: String,
        offsets: [usize; 2],
    },
    /// Candidate has a certified tail and does not match any indexed reference class
    /// within `shift_window` (relative shifts around [`PCF_QUERY_OFFSET`]).
    ///
    /// This does not rule out equivalence at larger shifts or under non-diagonal gauge maps.
    NoMatchWithinBounds { shift_window: [usize; 2] },
    /// Candidate tail sign or prefix constraints cannot be certified.
    UncertifiedTail,
}

/// Unified exact deduplication registry for series, lift laws, and reference PCFs.
#[derive(Clone, Debug)]
pub struct TrackBRegistry {
    records: Vec<IndexedSeriesRecord>,
    id_to_index: BTreeMap<String, usize>,
    normal_forms: BTreeMap<SeriesVector, String>,
    pivots: BTreeMap<SeriesAtom, (SeriesVector, BTreeMap<usize, BigRational>)>,
    lift_laws: BTreeMap<LiftParams, LiftWitness>,
    pcf_index: BTreeMap<PcfTailKey, (usize, usize)>,
    pcf_classes: Vec<PcfReferenceClass>,
}

#[derive(Deserialize)]
struct ProofEntry {
    level: EvidenceLevel,
    proofs: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
struct RawLiftWitness {
    poly: Vec<String>,
    coefficient: String,
}

fn q_i32(n: i32) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn reduce_rate(a: i32, b: i32) -> (i32, i32) {
    let g = a.unsigned_abs().gcd(&b.unsigned_abs()) as i32;
    if g <= 1 { (a, b) } else { (a / g, b / g) }
}

fn add_atom(vec: &mut SeriesVector, atom: SeriesAtom, delta: BigRational) {
    if delta.is_zero() {
        return;
    }
    match vec.entry(atom) {
        Entry::Occupied(mut occ) => {
            *occ.get_mut() += delta;
            if occ.get().is_zero() {
                occ.remove();
            }
        }
        Entry::Vacant(vac) => {
            vac.insert(delta);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn split_shifted_pole(
    vec: &mut SeriesVector,
    exp: [i8; 4],
    a: i32,
    b: i32,
    s: u8,
    m: i32,
    d: i32,
    r: u8,
    coeff: BigRational,
) {
    // 1 / (n^s * L^r) = (1 / (n^s * L^(r-1)) - m / (n^(s-1) * L^r)) / d, L = m*n + d.
    if r == 0 {
        add_atom(
            vec,
            SeriesAtom::Power {
                exp,
                a,
                b,
                s: i32::from(s),
            },
            coeff,
        );
    } else if s == 0 {
        add_atom(vec, SeriesAtom::Shift { exp, a, b, m, d, r }, coeff);
    } else {
        let dq = q_i32(d);
        let first = &coeff / &dq;
        let second = -q_i32(m) * &coeff / &dq;
        split_shifted_pole(vec, exp, a, b, s, m, d, r - 1, first);
        split_shifted_pole(vec, exp, a, b, s - 1, m, d, r, second);
    }
}

/// Validate a [`SeriesRow`] against the exact `verify::series_links` domain bounds
/// and require a non-zero geometric rate `a != 0`.
pub fn validate_series_row(row: &SeriesRow) -> Result<()> {
    if row.1 == 0
        || row.2 <= 0
        || row.1.unsigned_abs() >= row.2 as u32
        || row.10 == 0
        || row.11 <= 0
        || row.3 > 4
        || row.9.trim().is_empty()
        || row.0.iter().any(|e| e.unsigned_abs() > 7)
    {
        return Err("series row parameters are outside checked bounds".into());
    }
    let mut has_nonzero = false;
    for (atom_id, weight) in [(row.4, row.6), (row.5, row.7), (row.12, row.13)] {
        if weight == 0 {
            continue;
        }
        has_nonzero = true;
        if atom_id > 42 {
            return Err("series atom id exceeds 42".into());
        }
        if row.8 && (row.3 != 0 || atom_id > 1) {
            return Err("n=0 start requires s=0 and atom id <= 1".into());
        }
    }
    if !has_nonzero {
        return Err("series row has no non-zero atom weights".into());
    }
    Ok(())
}

/// Normalize a [`SeriesRow`] into its exact sparse partial-fraction [`SeriesVector`].
///
/// The rate `a / b` is reduced to lowest terms with `b > 0`.
/// Shifted poles `1 / (n^s (m*n + d)^r)` are expanded by exact partial fractions.
pub fn normalize_series_row(row: &SeriesRow) -> Result<SeriesVector> {
    validate_series_row(row)?;
    let (a, b) = reduce_rate(row.1, row.2);
    let exp = row.0;
    let s = row.3;
    let scale = BigRational::new(BigInt::from(row.11), BigInt::from(row.10));
    let mut vec = SeriesVector::new();

    for (atom_id, weight) in [(row.4, row.6), (row.5, row.7), (row.12, row.13)] {
        if weight == 0 {
            continue;
        }
        let c = &scale * q_i32(weight);
        if row.8 && atom_id == 1 {
            add_atom(&mut vec, SeriesAtom::Constant, c.clone());
        }
        if atom_id < 7 {
            let power = i32::from(s) + i32::from(atom_id) - 1;
            add_atom(
                &mut vec,
                SeriesAtom::Power {
                    exp,
                    a,
                    b,
                    s: power,
                },
                c,
            );
        } else if atom_id < 19 {
            add_atom(
                &mut vec,
                SeriesAtom::Harmonic {
                    exp,
                    a,
                    b,
                    s,
                    id: atom_id,
                },
                c,
            );
        } else {
            let idx = usize::from((atom_id - 19) % 12);
            let (m, d) = SHIFT[idx];
            let r = 1 + (atom_id - 19) / 12;
            split_shifted_pole(&mut vec, exp, a, b, s, m, d, r, c);
        }
    }

    add_atom(
        &mut vec,
        SeriesAtom::Target(row.9.clone()),
        -BigRational::one(),
    );
    vec.retain(|_, v| !v.is_zero());
    Ok(vec)
}

fn subtract_map<K: Ord + Clone>(
    dst: &mut BTreeMap<K, BigRational>,
    src: &BTreeMap<K, BigRational>,
    factor: &BigRational,
) {
    for (k, v) in src {
        let remove = {
            let entry = dst.entry(k.clone()).or_insert_with(BigRational::zero);
            *entry -= factor * v;
            entry.is_zero()
        };
        if remove {
            dst.remove(k);
        }
    }
}

fn add_scaled_map<K: Ord + Clone>(
    dst: &mut BTreeMap<K, BigRational>,
    src: &BTreeMap<K, BigRational>,
    factor: &BigRational,
) {
    for (k, v) in src {
        let remove = {
            let entry = dst.entry(k.clone()).or_insert_with(BigRational::zero);
            *entry += factor * v;
            entry.is_zero()
        };
        if remove {
            dst.remove(k);
        }
    }
}

/// Run exact sparse Gaussian elimination over `records` in order and replay every dependency.
///
/// Every non-empty link row is verified through [`check_linear_dependency`].
pub fn derive_links_from_source(records: &[SourceSeriesRecord]) -> Result<DeriveLinksReport> {
    let mut pivots: BTreeMap<SeriesAtom, (SeriesVector, BTreeMap<usize, BigRational>)> =
        BTreeMap::new();
    let mut seen_vectors: BTreeMap<SeriesVector, usize> = BTreeMap::new();
    let mut links = Vec::with_capacity(records.len());
    let mut retained = 0usize;
    let mut repeats = 0usize;
    let mut combinations = 0usize;
    let mut replayed_dependencies = 0usize;

    for (i, rec) in records.iter().enumerate() {
        let vec = normalize_series_row(&rec.row)?;
        let is_repeat = seen_vectors.contains_key(&vec);
        seen_vectors.entry(vec.clone()).or_insert(i);

        let mut x = vec;
        let mut combo = BTreeMap::from([(i, BigRational::one())]);
        let mut independent = false;

        while let Some((col, factor)) = x.first_key_value().map(|(k, v)| (k.clone(), v.clone())) {
            if let Some((base, recipe)) = pivots.get(&col) {
                subtract_map(&mut x, base, &factor);
                subtract_map(&mut combo, recipe, &factor);
            } else {
                for val in x.values_mut().chain(combo.values_mut()) {
                    *val /= &factor;
                }
                pivots.insert(col, (std::mem::take(&mut x), std::mem::take(&mut combo)));
                independent = true;
                break;
            }
        }

        if independent {
            retained += 1;
            links.push(BTreeMap::new());
        } else {
            combo.remove(&i);
            let dep_map: BTreeMap<usize, BigRational> = combo
                .into_iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|(j, c)| (j, -c))
                .collect();
            if dep_map.is_empty() {
                return Err(format!("empty dependency derived for source index {i}").into());
            }
            let mut trial = Vec::with_capacity(dep_map.len() + 1);
            trial.push((rec.row.clone(), BigRational::one()));
            for (&j, coeff) in &dep_map {
                let parent = records
                    .get(j)
                    .ok_or_else(|| format!("derived parent index {j} out of bounds"))?;
                trial.push((parent.row.clone(), -coeff));
            }
            if check_linear_dependency(&trial).is_none() {
                return Err(format!(
                    "series_links replay rejected derived dependency at index {i}"
                )
                .into());
            }
            replayed_dependencies += 1;
            if is_repeat {
                repeats += 1;
            } else {
                combinations += 1;
            }
            links.push(dep_map);
        }
    }

    Ok(DeriveLinksReport {
        links,
        retained,
        repeats,
        combinations,
        replayed_dependencies,
    })
}

/// Enumerate all 973 bounded lift-law triples `(j, m, d)` from `tools/v9/formulas/lift.py`.
pub fn lift_domain() -> Vec<LiftParams> {
    let mut out = Vec::new();
    for j in 2..=25 {
        for m in 1..=6 {
            for d in 1..=15 {
                let prod = (j - 1) * d;
                if prod % m == 0 && prod <= 72 * m {
                    out.push(LiftParams { j, m, d });
                }
            }
        }
    }
    out
}

/// Enumerate the 429 sorted canonical (`gcd(m, d) == 1`) triples of [`lift_domain`].
pub fn canonical_lift_domain() -> Vec<LiftParams> {
    let mut set = BTreeSet::new();
    for params in lift_domain() {
        if let Some((canonical, _)) = normalize_lift_params(&params) {
            set.insert(canonical);
        }
    }
    set.into_iter().collect()
}

/// Exact Study 176 (`CENTRAL.md` Trial 15) series statement as a 14-field [`SeriesRow`].
///
/// Represents `sum_{n >= 1} (C(2n, n) / 4^n) * (-1/4)^n * (1/n - 12/(2n-1) - 12/(2n-1)^2) = 4 * ln(2)`,
/// which equals `sum_{n >= 1} (C(2n, n) / (-16)^n) * (1/(4n) - 6n/(2n-1)^2) = ln(2)`.
pub fn study_176_trial_15_row() -> SeriesRow {
    SeriesRow(
        [1, 0, 0, 0],
        -1,
        4,
        0,
        2,
        20,
        1,
        -12,
        false,
        "ln2".to_string(),
        4,
        1,
        32,
        -12,
    )
}

fn eval_desc_bigint(desc: &[i64], n: i64) -> BigInt {
    let bn = BigInt::from(n);
    let mut acc = BigInt::zero();
    for &c in desc {
        acc = acc * &bn + BigInt::from(c);
    }
    acc
}

fn desc_to_unipoly(desc: &[i64]) -> UniPoly {
    let asc: Vec<i64> = desc.iter().rev().copied().collect();
    UniPoly::from_i64(&asc)
}

fn primitive_bigint_matrix(vals: &[BigInt; 4]) -> Option<[BigInt; 4]> {
    let det = &vals[0] * &vals[3] - &vals[1] * &vals[2];
    if det.is_zero() {
        return None;
    }
    let mut g = BigInt::zero();
    for v in vals {
        g = g.gcd(v);
    }
    if g.is_zero() {
        return None;
    }
    let first_sign = vals.iter().find(|v| !v.is_zero())?;
    let divisor = if first_sign.is_negative() { -g } else { g };
    Some([
        &vals[0] / &divisor,
        &vals[1] / &divisor,
        &vals[2] / &divisor,
        &vals[3] / &divisor,
    ])
}

fn primitive_rational_matrix_i64(vals: &[BigRational; 4]) -> Option<[i64; 4]> {
    let mut scale = BigInt::one();
    for v in vals {
        scale = scale.lcm(v.denom());
    }
    let scaled: [BigInt; 4] = [
        vals[0].numer() * (&scale / vals[0].denom()),
        vals[1].numer() * (&scale / vals[1].denom()),
        vals[2].numer() * (&scale / vals[2].denom()),
        vals[3].numer() * (&scale / vals[3].denom()),
    ];
    let prim = primitive_bigint_matrix(&scaled)?;
    Some([
        i64::try_from(&prim[0]).ok()?,
        i64::try_from(&prim[1]).ok()?,
        i64::try_from(&prim[2]).ok()?,
        i64::try_from(&prim[3]).ok()?,
    ])
}

fn eval_b_at(candidate: &PcfCandidate, n: i64) -> BigInt {
    if n == 0
        && let Some(b0) = candidate.b0_override
    {
        return BigInt::from(b0);
    }
    eval_desc_bigint(&candidate.b_desc, n)
}

/// Build the exact shift-invariant and scaling-invariant PCF tail signature at `shift_j`.
///
/// Applies `b0_override` consistently at index `0` (including when `shift_j == 0`).
/// Returns `None` when degree limits, prefix limits, tail-sign certification,
/// Möbius regularity, or ratio well-definedness fail.
pub fn pcf_tail_key(candidate: &PcfCandidate, shift_j: usize) -> Option<PcfTailKey> {
    if candidate.constant.trim().is_empty()
        || candidate.b_desc.is_empty()
        || candidate.a_desc.is_empty()
        || candidate.b_desc.len() > 4
        || candidate.a_desc.len() > 7
        || shift_j > 40
    {
        return None;
    }
    let det0 = i128::from(candidate.mobius[0]) * i128::from(candidate.mobius[3])
        - i128::from(candidate.mobius[1]) * i128::from(candidate.mobius[2]);
    if det0 == 0 {
        return None;
    }

    let mut p = BigInt::from(candidate.mobius[0]);
    let mut q = BigInt::from(candidate.mobius[1]);
    let mut r = BigInt::from(candidate.mobius[2]);
    let mut s = BigInt::from(candidate.mobius[3]);

    for i in 0..shift_j {
        let x = eval_b_at(candidate, i as i64);
        let y = eval_desc_bigint(&candidate.a_desc, (i + 1) as i64);
        if y.is_zero() {
            return None;
        }
        let next_p = &y * &r;
        let next_q = &y * &s;
        let next_r = &p - &x * &r;
        let next_s = &q - &x * &s;
        p = next_p;
        q = next_q;
        r = next_r;
        s = next_s;
    }

    let b_poly = desc_to_unipoly(&candidate.b_desc);
    let a_poly = desc_to_unipoly(&candidate.a_desc);
    let start_n = (shift_j + 1) as i64;
    if !b_poly.is_nonzero_from(start_n) || !a_poly.is_nonzero_from(start_n) {
        return None;
    }

    let bj = eval_b_at(candidate, shift_j as i64);
    if bj.is_zero() {
        return None;
    }
    let matrix = primitive_bigint_matrix(&[p, q, &bj * &r, &bj * &s])?;

    let mut ratio_vec = Vec::with_capacity(13);
    for offset in 1..=13usize {
        let n = (shift_j + offset) as i64;
        let an = eval_desc_bigint(&candidate.a_desc, n);
        let bn = eval_b_at(candidate, n);
        let bn_prev = eval_b_at(candidate, n - 1);
        let denom = bn * bn_prev;
        if denom.is_zero() {
            return None;
        }
        ratio_vec.push(BigRational::new(an, denom));
    }
    let ratios: [BigRational; 13] = ratio_vec.try_into().ok()?;

    Some(PcfTailKey {
        constant: candidate.constant.clone(),
        matrix,
        ratios,
    })
}

struct FixedPcfSpec<'a> {
    constant: &'a str,
    b_desc: &'a [i64],
    a_desc: &'a [i64],
    mobius: [i64; 4],
    b0_override: Option<i64>,
    source: &'a str,
    eligible: bool,
}

type PcfIndexMap = BTreeMap<PcfTailKey, (usize, usize)>;
type PcfIndexData = (PcfIndexMap, Vec<PcfReferenceClass>);

/// Return all 32 reference PCF families ported from `tools/v7/library.py`.
///
/// Breakdown:
/// - 12 `exp-moment` families for `e` (`b in 0..=12`, skipping `b = 1`)
/// - 13 `sine-moment` families for `pi` (`d in 1..=13`)
/// - 2 `DLMF 4.25.4` families (`pi`, `ln2`)
/// - 2 `arXiv:1907.00205` table 5 families (`zeta3`, `zeta2`)
/// - 3 `Euler series` families (`zeta3`, `zeta2`, `catalan` with `b0_override = Some(1)`)
pub fn reference_pcf_library() -> Vec<PcfLibraryEntry> {
    let mut entries = Vec::with_capacity(32);

    // 12 exp-moment families for e.
    let mut fact = [1i64; 13];
    for i in 1..=12 {
        fact[i] = fact[i - 1] * (i as i64);
    }
    for (b, &f) in fact.iter().enumerate() {
        if b == 1 {
            continue;
        }
        let mut s_sum = 0i64;
        for &fj in &fact[..=b] {
            s_sum += f / fj;
        }
        entries.push(PcfLibraryEntry {
            candidate: PcfCandidate {
                constant: "e".to_string(),
                b_desc: vec![1, b as i64],
                a_desc: vec![1, 0],
                mobius: [0, 1, f, -s_sum],
                b0_override: None,
            },
            source: "exp-moment".to_string(),
            eligible: b <= 3,
        });
    }

    // 13 sine-moment families for pi.
    let mut x = BigRational::new(BigInt::one(), BigInt::from(2));
    let mut y = BigRational::zero();
    for d in 1..=13i64 {
        if d > 1 {
            let factor = BigRational::new(BigInt::from(2 * d - 3), BigInt::from(d - 1));
            let inv = BigRational::new(BigInt::one(), BigInt::from(d - 1));
            x = &x * &factor;
            y = &y * &factor - inv;
        }
        if let Some(mobius) = primitive_rational_matrix_i64(&[
            BigRational::zero(),
            BigRational::one(),
            x.clone(),
            y.clone(),
        ]) {
            let eligible = mobius.iter().all(|v| v.abs() <= 20) && d <= 12;
            entries.push(PcfLibraryEntry {
                candidate: PcfCandidate {
                    constant: "pi".to_string(),
                    b_desc: vec![3, d],
                    a_desc: vec![-2, 1, 0],
                    mobius,
                    b0_override: None,
                },
                source: "sine-moment".to_string(),
                eligible,
            });
        }
    }

    // DLMF 4.25.4, arXiv:1907.00205 table 5, and Euler series families.
    let fixed = [
        FixedPcfSpec {
            constant: "pi",
            b_desc: &[2, 1],
            a_desc: &[1, 0, 0],
            mobius: [0, 4, 1, 0],
            b0_override: None,
            source: "DLMF 4.25.4",
            eligible: true,
        },
        FixedPcfSpec {
            constant: "ln2",
            b_desc: &[6, 3],
            a_desc: &[-1, 0, 0],
            mobius: [0, 2, 1, 0],
            b0_override: None,
            source: "DLMF 4.25.4",
            eligible: true,
        },
        FixedPcfSpec {
            constant: "zeta3",
            b_desc: &[34, 51, 27, 5],
            a_desc: &[-1, 0, 0, 0, 0, 0, 0],
            mobius: [0, 6, 1, 0],
            b0_override: None,
            source: "arXiv:1907.00205 table 5",
            eligible: true,
        },
        FixedPcfSpec {
            constant: "zeta2",
            b_desc: &[11, 11, 3],
            a_desc: &[1, 0, 0, 0, 0],
            mobius: [0, 5, 1, 0],
            b0_override: None,
            source: "Apery recurrence, table 5",
            eligible: true,
        },
        FixedPcfSpec {
            constant: "zeta3",
            b_desc: &[2, 3, 3, 1],
            a_desc: &[-1, 0, 0, 0, 0, 0, 0],
            mobius: [0, 1, 1, 0],
            b0_override: None,
            source: "Euler series",
            eligible: false,
        },
        FixedPcfSpec {
            constant: "zeta2",
            b_desc: &[2, 2, 1],
            a_desc: &[-1, 0, 0, 0, 0],
            mobius: [0, 1, 1, 0],
            b0_override: None,
            source: "Euler series",
            eligible: false,
        },
        FixedPcfSpec {
            constant: "catalan",
            b_desc: &[8, 0],
            a_desc: &[16, -32, 24, -8, 1],
            mobius: [0, 1, 1, 0],
            b0_override: Some(1),
            source: "Euler series b0=1",
            eligible: false,
        },
    ];

    for spec in fixed {
        entries.push(PcfLibraryEntry {
            candidate: PcfCandidate {
                constant: spec.constant.to_string(),
                b_desc: spec.b_desc.to_vec(),
                a_desc: spec.a_desc.to_vec(),
                mobius: spec.mobius,
                b0_override: spec.b0_override,
            },
            source: spec.source.to_string(),
            eligible: spec.eligible,
        });
    }

    entries
}

fn build_pcf_index(library: &[PcfLibraryEntry]) -> Result<PcfIndexData> {
    let mut index = BTreeMap::new();
    let mut classes = Vec::new();
    for entry in library {
        let key_query = pcf_tail_key(&entry.candidate, PCF_QUERY_OFFSET).ok_or_else(|| {
            format!(
                "reference PCF failed tail key at j={PCF_QUERY_OFFSET}: {}",
                entry.source
            )
        })?;
        if index.contains_key(&key_query) {
            continue;
        }
        let class_id = classes.len();
        classes.push(PcfReferenceClass {
            class_id,
            source: entry.source.clone(),
            eligible: entry.eligible,
            representative: entry.candidate.clone(),
        });
        for shift_j in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
            let key = pcf_tail_key(&entry.candidate, shift_j).ok_or_else(|| {
                format!(
                    "reference PCF failed tail key at j={shift_j}: {}",
                    entry.source
                )
            })?;
            index.entry(key).or_insert((class_id, shift_j));
        }
    }
    Ok((index, classes))
}

/// Read gzipped source series records from `path`.
pub fn load_source_series_gz(path: &Path) -> Result<Vec<SourceSeriesRecord>> {
    let file = File::open(path)?;
    let decoder = GzDecoder::new(file);
    let reader = BufReader::new(decoder);
    let mut records = Vec::new();
    for line in reader.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        records.push(serde_json::from_str::<SourceSeriesRecord>(&line)?);
    }
    Ok(records)
}

/// Read plain JSONL retained series records from `path`.
pub fn load_retained_series_jsonl(path: &Path) -> Result<Vec<SourceSeriesRecord>> {
    let file = File::open(path)?;
    let reader = BufReader::new(file);
    let mut records = Vec::new();
    for line in reader.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        records.push(serde_json::from_str::<SourceSeriesRecord>(&line)?);
    }
    Ok(records)
}

/// Read gzipped reference linear-link maps from `tools/v9/formulas/links.json.gz`.
pub fn load_links_gz(path: &Path) -> Result<Vec<BTreeMap<usize, BigRational>>> {
    let file = File::open(path)?;
    let mut decoder = GzDecoder::new(file);
    let mut text = String::new();
    decoder.read_to_string(&mut text)?;
    let raw: Vec<BTreeMap<String, String>> = serde_json::from_str(&text)?;
    let mut out = Vec::with_capacity(raw.len());
    for map in raw {
        let mut parsed = BTreeMap::new();
        for (k, v) in map {
            let idx = k.parse::<usize>()?;
            let coeff = v.parse::<BigRational>()?;
            parsed.insert(idx, coeff);
        }
        out.push(parsed);
    }
    Ok(out)
}

/// Read gzipped canonical lift witnesses from `tools/v9/formulas/laws.json.gz`.
pub fn load_lift_laws_gz(path: &Path) -> Result<BTreeMap<LiftParams, LiftWitness>> {
    let file = File::open(path)?;
    let mut decoder = GzDecoder::new(file);
    let mut text = String::new();
    decoder.read_to_string(&mut text)?;
    let raw: Vec<RawLiftWitness> = serde_json::from_str(&text)?;
    let canonical = canonical_lift_domain();
    if raw.len() != canonical.len() {
        return Err(format!(
            "lift law count mismatch: archive has {}, expected {}",
            raw.len(),
            canonical.len()
        )
        .into());
    }
    let mut map = BTreeMap::new();
    for (params, item) in canonical.into_iter().zip(raw) {
        let mut poly = Vec::with_capacity(item.poly.len());
        for coeff_str in item.poly {
            poly.push(coeff_str.parse::<BigRational>()?);
        }
        let coefficient = item.coefficient.parse::<BigRational>()?;
        let witness = LiftWitness { poly, coefficient };
        if check_lift_law(&params, &witness).is_none() {
            return Err(format!("canonical lift witness rejected for {params:?}").into());
        }
        map.insert(params, witness);
    }
    Ok(map)
}

impl TrackBRegistry {
    /// Load the full default Track B registry from repository data files and built-in PCFs.
    ///
    /// Integrity and replay policy:
    /// - Pins `tools/v9/proofs.json` to [`PROOFS_JSON_SHA256`] (the exact digest of the
    ///   `track_b_replay`-verified proof bundle) and checks that every `Proved` entry has
    ///   at least one structured `(goal, witness)` proof object; tampered files are rejected.
    /// - Pins `tools/v7/auto_series/retained.jsonl` to [`RETAINED_JSONL_SHA256`] and
    ///   decompressed `tools/v9/formulas/source.jsonl.gz` to [`SOURCE_JSONL_DECOMPRESSED_SHA256`].
    /// - Independently replays every archived dependency in `tools/v9/formulas/links.json.gz`
    ///   through [`check_linear_dependency`] before assigning any derived level.
    /// - Independently replays every canonical lift witness in `tools/v9/formulas/laws.json.gz`
    ///   through [`check_lift_law`].
    pub fn load_default(repo_root: &Path) -> Result<Self> {
        let retained_path = repo_root.join("tools/v7/auto_series/retained.jsonl");
        let proofs_path = repo_root.join("tools/v9/proofs.json");
        let source_path = repo_root.join("tools/v9/formulas/source.jsonl.gz");
        let links_path = repo_root.join("tools/v9/formulas/links.json.gz");
        let laws_path = repo_root.join("tools/v9/formulas/laws.json.gz");

        // Verify pinned SHA-256 digests for retained.jsonl, source.jsonl.gz (decompressed),
        // and proofs.json so tampered archives cannot inject unjustified evidence levels.
        let retained_bytes = std::fs::read(&retained_path)?;
        if sha256_hex(&retained_bytes) != RETAINED_JSONL_SHA256 {
            return Err("tools/v7/auto_series/retained.jsonl SHA-256 digest mismatch".into());
        }
        let mut source_decompressed = Vec::new();
        GzDecoder::new(File::open(&source_path)?).read_to_end(&mut source_decompressed)?;
        if sha256_hex(&source_decompressed) != SOURCE_JSONL_DECOMPRESSED_SHA256 {
            return Err("tools/v9/formulas/source.jsonl.gz SHA-256 digest mismatch".into());
        }
        let proofs_bytes = std::fs::read(&proofs_path)?;
        if sha256_hex(&proofs_bytes) != PROOFS_JSON_SHA256 {
            return Err("tools/v9/proofs.json SHA-256 digest mismatch".into());
        }

        let mut source_records = Vec::new();
        for line in BufReader::new(source_decompressed.as_slice()).lines() {
            let line = line?;
            if !line.trim().is_empty() {
                source_records.push(serde_json::from_str::<SourceSeriesRecord>(&line)?);
            }
        }
        let mut retained_records = Vec::new();
        for line in BufReader::new(retained_bytes.as_slice()).lines() {
            let line = line?;
            if !line.trim().is_empty() {
                retained_records.push(serde_json::from_str::<SourceSeriesRecord>(&line)?);
            }
        }
        let source_retained: Vec<&SourceSeriesRecord> =
            source_records.iter().filter(|r| r.id.is_some()).collect();
        if source_retained.len() != retained_records.len()
            || source_retained
                .iter()
                .zip(&retained_records)
                .any(|(a, b)| a.id != b.id || a.row != b.row)
        {
            return Err("source.jsonl.gz retained subset does not match retained.jsonl".into());
        }

        let proofs: BTreeMap<String, ProofEntry> = serde_json::from_slice(&proofs_bytes)?;
        let archived_links = load_links_gz(&links_path)?;
        if archived_links.len() != source_records.len() {
            return Err("links.json.gz length does not match source.jsonl.gz".into());
        }

        let mut resolved_levels = Vec::with_capacity(source_records.len());
        let mut series_inputs = Vec::with_capacity(source_records.len());
        for (i, (rec, link_map)) in source_records.iter().zip(&archived_links).enumerate() {
            let (id_str, level) = if let Some(retained_id) = rec.id {
                if !link_map.is_empty() {
                    return Err(format!("retained record {retained_id} has non-empty link").into());
                }
                let entry = proofs
                    .get(&retained_id.to_string())
                    .ok_or_else(|| format!("missing proofs.json entry for id {retained_id}"))?;
                if entry.level == EvidenceLevel::Proved {
                    let has_valid_witness = !entry.proofs.is_empty()
                        && entry.proofs.values().all(|v| {
                            v.as_object().is_some_and(|obj| {
                                obj.get("goal").is_some_and(|g| !g.is_null())
                                    && obj.get("witness").is_some_and(|w| !w.is_null())
                            })
                        });
                    if !has_valid_witness {
                        return Err(format!(
                            "proofs.json entry {retained_id} claims proved without structured witnesses"
                        )
                        .into());
                    }
                }
                (format!("v7:{retained_id}"), entry.level)
            } else {
                if link_map.is_empty() {
                    return Err(format!("dependent record at index {i} has empty link").into());
                }
                // Replay every archived dependency through verify::series_links before
                // assigning a derived evidence level.
                let mut trial = Vec::with_capacity(link_map.len() + 1);
                trial.push((rec.row.clone(), BigRational::one()));
                let mut parent_levels = Vec::with_capacity(link_map.len());
                for (&parent_idx, coeff) in link_map {
                    if parent_idx >= i || coeff.is_zero() {
                        return Err(format!(
                            "archived link at index {i} has invalid parent {parent_idx} or zero coeff"
                        )
                        .into());
                    }
                    let parent_rec = &source_records[parent_idx];
                    if parent_rec.id.is_none() {
                        return Err(format!(
                            "archived link at index {i} references non-basis parent {parent_idx}"
                        )
                        .into());
                    }
                    trial.push((parent_rec.row.clone(), -coeff));
                    parent_levels.push(resolved_levels[parent_idx]);
                }
                if check_linear_dependency(&trial).is_none() {
                    return Err(
                        format!("series_links replay rejected archived link at index {i}").into(),
                    );
                }
                let level = combine_parent_levels(&parent_levels);
                (format!("match:{}", i + 1), level)
            };
            resolved_levels.push(level);
            series_inputs.push((id_str, rec.row.clone(), level));
        }

        let mut registry = Self::from_series_records(series_inputs)?;
        registry.lift_laws = load_lift_laws_gz(&laws_path)?;
        Ok(registry)
    }

    /// Build a registry from an explicit list of `(id, row, level)` series records
    /// and the built-in reference PCF library.
    pub fn from_series_records(entries: Vec<(String, SeriesRow, EvidenceLevel)>) -> Result<Self> {
        let mut records = Vec::with_capacity(entries.len());
        let mut id_to_index = BTreeMap::new();
        let mut normal_forms = BTreeMap::new();
        let mut pivots: BTreeMap<SeriesAtom, (SeriesVector, BTreeMap<usize, BigRational>)> =
            BTreeMap::new();

        for (id, row, level) in entries {
            let vector = normalize_series_row(&row)?;
            let idx = records.len();
            if id_to_index.insert(id.clone(), idx).is_some() {
                return Err(format!("duplicate series record id: {id}").into());
            }
            normal_forms
                .entry(vector.clone())
                .or_insert_with(|| id.clone());

            let mut x = vector.clone();
            let mut combo = BTreeMap::from([(idx, BigRational::one())]);
            while let Some((col, factor)) = x.first_key_value().map(|(k, v)| (k.clone(), v.clone()))
            {
                if let Some((base, recipe)) = pivots.get(&col) {
                    subtract_map(&mut x, base, &factor);
                    subtract_map(&mut combo, recipe, &factor);
                } else {
                    for val in x.values_mut().chain(combo.values_mut()) {
                        *val /= &factor;
                    }
                    pivots.insert(col, (std::mem::take(&mut x), std::mem::take(&mut combo)));
                    break;
                }
            }

            records.push(IndexedSeriesRecord {
                id,
                row,
                level,
                vector,
            });
        }

        let library = reference_pcf_library();
        let (pcf_index, pcf_classes) = build_pcf_index(&library)?;

        Ok(Self {
            records,
            id_to_index,
            normal_forms,
            pivots,
            lift_laws: BTreeMap::new(),
            pcf_index,
            pcf_classes,
        })
    }

    /// Return all indexed series records.
    pub fn records(&self) -> &[IndexedSeriesRecord] {
        &self.records
    }

    /// Return the exact normal-form map to canonical record IDs.
    pub fn normal_forms(&self) -> &BTreeMap<SeriesVector, String> {
        &self.normal_forms
    }

    /// Return the Gaussian-elimination pivot basis size.
    pub fn basis_rank(&self) -> usize {
        self.pivots.len()
    }

    /// Return the loaded canonical lift-law map.
    pub fn lift_laws(&self) -> &BTreeMap<LiftParams, LiftWitness> {
        &self.lift_laws
    }

    /// Return all indexed reference PCF classes.
    pub fn pcf_classes(&self) -> &[PcfReferenceClass] {
        &self.pcf_classes
    }

    /// Return the PCF tail-key lookup index.
    pub fn pcf_index(&self) -> &BTreeMap<PcfTailKey, (usize, usize)> {
        &self.pcf_index
    }

    /// Classify a candidate [`SeriesRow`] against the indexed series basis.
    ///
    /// Every `ExactMatch` and `LinearCombination` verdict is independently replayed
    /// through [`check_linear_dependency`].
    pub fn classify_series(&self, candidate: &SeriesRow) -> Result<SeriesDedupeVerdict> {
        let vector = normalize_series_row(candidate)?;

        if let Some(record_id) = self.normal_forms.get(&vector) {
            let idx = *self
                .id_to_index
                .get(record_id)
                .ok_or("normal_forms references unknown record id")?;
            let existing = &self.records[idx];
            let trial = [
                (candidate.clone(), BigRational::one()),
                (existing.row.clone(), -BigRational::one()),
            ];
            if check_linear_dependency(&trial).is_none() {
                return Err("series_links replay rejected exact normal-form match".into());
            }
            return Ok(SeriesDedupeVerdict::ExactMatch {
                record_id: existing.id.clone(),
                level: existing.level,
            });
        }

        let mut x = vector;
        let mut recipe_acc: BTreeMap<usize, BigRational> = BTreeMap::new();
        while let Some((col, factor)) = x.first_key_value().map(|(k, v)| (k.clone(), v.clone())) {
            let Some((base, recipe)) = self.pivots.get(&col) else {
                return Ok(SeriesDedupeVerdict::Independent);
            };
            subtract_map(&mut x, base, &factor);
            add_scaled_map(&mut recipe_acc, recipe, &factor);
        }

        recipe_acc.retain(|_, coeff| !coeff.is_zero());
        if recipe_acc.is_empty() {
            return Err("zero linear combination derived for non-empty series".into());
        }

        let mut trial = Vec::with_capacity(recipe_acc.len() + 1);
        trial.push((candidate.clone(), BigRational::one()));
        let mut terms = Vec::with_capacity(recipe_acc.len());
        let mut parent_levels = Vec::with_capacity(recipe_acc.len());
        for (parent_idx, coeff) in recipe_acc {
            let parent = self
                .records
                .get(parent_idx)
                .ok_or("pivot recipe references out-of-bounds record")?;
            parent_levels.push(parent.level);
            trial.push((parent.row.clone(), -&coeff));
            terms.push((parent.id.clone(), coeff));
        }

        if check_linear_dependency(&trial).is_none() {
            return Err("series_links replay rejected derived linear combination".into());
        }

        let derived_level = combine_parent_levels(&parent_levels);

        Ok(SeriesDedupeVerdict::LinearCombination {
            terms,
            derived_level,
        })
    }

    /// Classify a lift-law parameter triple `(j, m, d)` using [`normalize_lift_params`].
    pub fn classify_lift_triple(&self, params: &LiftParams) -> LiftDedupeVerdict {
        let Some((canonical, g)) = normalize_lift_params(params) else {
            return LiftDedupeVerdict::OutsideCatalog {
                canonical: *params,
                g: 0,
            };
        };
        if !self.lift_laws.contains_key(&canonical) {
            return LiftDedupeVerdict::OutsideCatalog { canonical, g };
        }
        if g == 1 {
            LiftDedupeVerdict::Canonical { params: canonical }
        } else {
            let g_big = BigInt::from(g);
            let scale = BigRational::new(BigInt::one(), &g_big * &g_big);
            LiftDedupeVerdict::Scaled {
                canonical,
                g,
                scale,
            }
        }
    }

    /// Verify all 973 bounded lift-law triples against loaded canonical witnesses and [`check_lift_law`].
    pub fn verify_full_lift_domain(&self) -> Result<(usize, usize, usize)> {
        let domain = lift_domain();
        let mut canonical_count = 0usize;
        let mut scaled_count = 0usize;
        for params in &domain {
            match self.classify_lift_triple(params) {
                LiftDedupeVerdict::Canonical { params: base } => {
                    let witness = self
                        .lift_laws
                        .get(&base)
                        .ok_or("missing canonical lift witness")?;
                    if check_lift_law(params, witness).is_none() {
                        return Err(format!("check_lift_law failed for {params:?}").into());
                    }
                    canonical_count += 1;
                }
                LiftDedupeVerdict::Scaled {
                    canonical,
                    g,
                    scale: _,
                } => {
                    let base = self
                        .lift_laws
                        .get(&canonical)
                        .ok_or("missing canonical parent lift witness")?;
                    let scaled_witness = scale_lift_witness(base, g)
                        .ok_or_else(|| format!("scale_lift_witness failed for {params:?}"))?;
                    if check_lift_law(params, &scaled_witness).is_none() {
                        return Err(format!("check_lift_law failed for scaled {params:?}").into());
                    }
                    scaled_count += 1;
                }
                LiftDedupeVerdict::OutsideCatalog { .. } => {
                    return Err(format!("domain triple outside catalog: {params:?}").into());
                }
            }
        }
        Ok((domain.len(), canonical_count, scaled_count))
    }

    /// Classify a candidate [`PcfCandidate`] at tail offset [`PCF_QUERY_OFFSET`] (`24`)
    /// against reference classes indexed over [`PCF_SHIFT_WINDOW`] (`12..=36`).
    pub fn classify_pcf(&self, candidate: &PcfCandidate) -> PcfDedupeVerdict {
        let Some(key) = pcf_tail_key(candidate, PCF_QUERY_OFFSET) else {
            return PcfDedupeVerdict::UncertifiedTail;
        };
        if let Some(&(class_id, ref_j)) = self.pcf_index.get(&key) {
            let source = self.pcf_classes[class_id].source.clone();
            PcfDedupeVerdict::KnownEquivalent {
                class_id,
                source,
                offsets: [ref_j, PCF_QUERY_OFFSET],
            }
        } else {
            PcfDedupeVerdict::NoMatchWithinBounds {
                shift_window: PCF_SHIFT_WINDOW,
            }
        }
    }
}
