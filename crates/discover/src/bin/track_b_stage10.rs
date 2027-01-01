//! Stage 10.2 — Track B Discovery:
//! 1. Lane 10A: 2x2 and 3x3 Conservative Matrix Field (CMF) algebraic/rational-slope ray
//!    trajectory PCFs (`verify::pcf::cmf_pcf::verify_cmf_trajectory_pcf`).
//! 2. Lane 10B: Non-Bauer-Muir 2x2 parametric coboundary accelerators (`U[1][0] != 0` or
//!    `stride >= 2`) with exact parametric convergence-rate certificates
//!    (`verify::pcf::cmf_pcf::verify_coboundary_parametric_pcf`).
//! 3. Lane 10C: Pure-Rust irrationality and effective irrationality-measure PCF families
//!    (`verify::pcf::irrationality::verify_pcf_irrationality`), prioritizing
//!    `IntegralityCert::PolyDivisibility` (`EvidenceLevel::Proved`) alongside
//!    `IntegralityCert::AperyLcmCleared` (`EvidenceLevel::Checked`).
//!
//! Constraints enforced by construction:
//! - Zero benchmark access (zero references to `benchmarks`).
//! - Zero `.unwrap()` or `.expect()` calls anywhere.
//! - Exact deduplication against `TrackBRegistry` (all 32 reference PCF classes / 800 indexed
//!   tail keys) AND explicit exclusion of Stage 4/6 `6C-1..3` Bauer-Muir families.
//! - `>= 5` (`6` per family) targeted negative mutation tests per discovered family with
//!   `100%` rejection by `crates/verify`.

use clap::Parser;
use discover::pslq::{DEFAULT_PREC_BITS, StandardBasis200, fixed_to_decimal};
use discover::registry::{PCF_SHIFT_WINDOW, PcfCandidate, PcfDedupeVerdict, TrackBRegistry};
use expr::Expr;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Instant;
use verify::EvidenceLevel;
use verify::pcf::cmf_pcf::{
    AnchorLimitProof, BlockReduction3, CmfCocycleSpec, CmfTrajectoryCoboundary,
    CmfTrajectoryPcfCert, CoboundaryParametricPcfCert, ParametricRateCert, RaySpec,
    TrajectoryLimitProof, verify_cmf_trajectory_pcf, verify_coboundary_parametric_pcf,
};
use verify::pcf::irrationality::{
    ErrorDecayCert, IntegralityCert, IrrationalityMeasureSpec, PcfIrrationalityCert,
    verify_pcf_irrationality,
};
use verify::pcf::parametric::{
    BivPoly, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert, verify_parametric_pcf,
};
use verify::pcf::tail::{self, TailBound};
use verify::pcf::{Pcf, PcfProofCert, UniPoly};

const MAX_THREADS: usize = 32;

#[derive(Parser)]
#[command(
    about = "Stage 10.2 Track B CMF Trajectory, Non-Bauer-Muir Coboundary & Irrationality Discovery"
)]
struct Cli {
    /// Repository root containing tools/v7 and tools/v9 archives for TrackBRegistry.
    #[arg(long, default_value = ".")]
    root: PathBuf,
    /// Optional path to write the full JSON discovery report.
    #[arg(long)]
    out_json: Option<PathBuf>,
}

type PolyMat2 = [[UniPoly; 2]; 2];
type PolyMat3 = [[UniPoly; 3]; 3];
type RatMat2 = [[BigRational; 2]; 2];
type RatMat3 = [[BigRational; 3]; 3];
type BivMat2 = [[BivPoly; 2]; 2];
type ExprMat2 = [[Expr; 2]; 2];
type Cmf2Triang = (ExprMat2, ExprMat2, RatMat2, RatMat2);

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn expr_rat(r: &BigRational) -> Expr {
    if r.denom().is_one() {
        Expr::Num(r.clone())
    } else {
        Expr::mk_div(
            Expr::Num(BigRational::from_integer(r.numer().clone())),
            Expr::Num(BigRational::from_integer(r.denom().clone())),
        )
    }
}

fn expr_lin_xy(c0: &BigRational, cx: &BigRational, cy: &BigRational) -> Expr {
    let mut terms: Vec<Expr> = Vec::new();
    if !cx.is_zero() {
        terms.push(if cx.is_one() {
            Expr::var("x")
        } else {
            Expr::mk_mul(expr_rat(cx), Expr::var("x"))
        });
    }
    if !cy.is_zero() {
        terms.push(if cy.is_one() {
            Expr::var("y")
        } else {
            Expr::mk_mul(expr_rat(cy), Expr::var("y"))
        });
    }
    if !c0.is_zero() || terms.is_empty() {
        terms.push(expr_rat(c0));
    }
    let mut iter = terms.into_iter();
    let Some(mut acc) = iter.next() else {
        return Expr::int(0);
    };
    for t in iter {
        acc = Expr::mk_add(acc, t);
    }
    acc
}

fn unipoly_gcd(mut a: UniPoly, mut b: UniPoly) -> UniPoly {
    while !b.is_zero() {
        let Some((_, rem)) = a.div_rem(&b) else {
            break;
        };
        a = b;
        b = rem;
    }
    if let Some(lead) = a.coeffs.last().cloned()
        && !lead.is_zero()
    {
        return a.scale(&lead.recip());
    }
    a
}

fn unipoly_fits_tail_i64(p: &UniPoly) -> bool {
    p.coeffs
        .iter()
        .all(|c| c.is_integer() && c.numer().bits() <= 64)
}

fn pcf_fits_tail_limits(pcf: &Pcf) -> bool {
    pcf.a.coeffs.len() <= 7
        && pcf.b.coeffs.len() <= 4
        && unipoly_fits_tail_i64(&pcf.a)
        && unipoly_fits_tail_i64(&pcf.b)
        && pcf.b0.is_integer()
        && pcf.b0.numer().bits() <= 64
        && pcf
            .a1
            .as_ref()
            .is_none_or(|x| x.is_integer() && x.numer().bits() <= 64)
        && pcf
            .b1
            .as_ref()
            .is_none_or(|x| x.is_integer() && x.numer().bits() <= 64)
}

fn poly_mat2_mul(a: &PolyMat2, b: &PolyMat2) -> discover::Result<PolyMat2> {
    Ok([
        [
            a[0][0].mul(&b[0][0])?.add(&a[0][1].mul(&b[1][0])?),
            a[0][0].mul(&b[0][1])?.add(&a[0][1].mul(&b[1][1])?),
        ],
        [
            a[1][0].mul(&b[0][0])?.add(&a[1][1].mul(&b[1][0])?),
            a[1][0].mul(&b[0][1])?.add(&a[1][1].mul(&b[1][1])?),
        ],
    ])
}

fn poly_mat2_eval(m: &PolyMat2, n: i64) -> RatMat2 {
    [
        [m[0][0].eval_i64(n), m[0][1].eval_i64(n)],
        [m[1][0].eval_i64(n), m[1][1].eval_i64(n)],
    ]
}

fn rat_mat2_mul(a: &RatMat2, b: &RatMat2) -> RatMat2 {
    [
        [
            &a[0][0] * &b[0][0] + &a[0][1] * &b[1][0],
            &a[0][0] * &b[0][1] + &a[0][1] * &b[1][1],
        ],
        [
            &a[1][0] * &b[0][0] + &a[1][1] * &b[1][0],
            &a[1][0] * &b[0][1] + &a[1][1] * &b[1][1],
        ],
    ]
}

fn rat_mat2_inv(m: &RatMat2) -> Option<RatMat2> {
    let det = &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
    if det.is_zero() {
        return None;
    }
    let inv = det.recip();
    Some([
        [&m[1][1] * &inv, -&m[0][1] * &inv],
        [-&m[1][0] * &inv, &m[0][0] * &inv],
    ])
}

fn poly_mat3_mul(a: &PolyMat3, b: &PolyMat3) -> discover::Result<PolyMat3> {
    let cell = |i: usize, j: usize| -> discover::Result<UniPoly> {
        let mut acc = UniPoly::zero();
        for k in 0..3 {
            acc = acc.add(&a[i][k].mul(&b[k][j])?);
        }
        Ok(acc)
    };
    Ok([
        [cell(0, 0)?, cell(0, 1)?, cell(0, 2)?],
        [cell(1, 0)?, cell(1, 1)?, cell(1, 2)?],
        [cell(2, 0)?, cell(2, 1)?, cell(2, 2)?],
    ])
}

fn poly_mat3_eval(m: &PolyMat3, n: i64) -> RatMat3 {
    [
        [
            m[0][0].eval_i64(n),
            m[0][1].eval_i64(n),
            m[0][2].eval_i64(n),
        ],
        [
            m[1][0].eval_i64(n),
            m[1][1].eval_i64(n),
            m[1][2].eval_i64(n),
        ],
        [
            m[2][0].eval_i64(n),
            m[2][1].eval_i64(n),
            m[2][2].eval_i64(n),
        ],
    ]
}

fn rat_mat3_mul(a: &RatMat3, b: &RatMat3) -> RatMat3 {
    let cell = |i: usize, j: usize| -> BigRational {
        &a[i][0] * &b[0][j] + &a[i][1] * &b[1][j] + &a[i][2] * &b[2][j]
    };
    [
        [cell(0, 0), cell(0, 1), cell(0, 2)],
        [cell(1, 0), cell(1, 1), cell(1, 2)],
        [cell(2, 0), cell(2, 1), cell(2, 2)],
    ]
}

fn rat_mat3_inv(m: &RatMat3) -> Option<RatMat3> {
    let c00 = &m[1][1] * &m[2][2] - &m[1][2] * &m[2][1];
    let c01 = -(&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0]);
    let c02 = &m[1][0] * &m[2][1] - &m[1][1] * &m[2][0];
    let det = &m[0][0] * &c00 + &m[0][1] * &c01 + &m[0][2] * &c02;
    if det.is_zero() {
        return None;
    }
    let inv = det.recip();
    let c10 = -(&m[0][1] * &m[2][2] - &m[0][2] * &m[2][1]);
    let c11 = &m[0][0] * &m[2][2] - &m[0][2] * &m[2][0];
    let c12 = -(&m[0][0] * &m[2][1] - &m[0][1] * &m[2][0]);
    let c20 = &m[0][1] * &m[1][2] - &m[0][2] * &m[1][1];
    let c21 = -(&m[0][0] * &m[1][2] - &m[0][2] * &m[1][0]);
    let c22 = &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0];
    Some([
        [&c00 * &inv, &c10 * &inv, &c20 * &inv],
        [&c01 * &inv, &c11 * &inv, &c21 * &inv],
        [&c02 * &inv, &c12 * &inv, &c22 * &inv],
    ])
}

fn pcf_prefix_mat2(pcf: &Pcf, upto_n: usize) -> RatMat2 {
    let mut acc: RatMat2 = [
        [BigRational::one(), pcf.b0.clone()],
        [BigRational::zero(), BigRational::one()],
    ];
    for n in 1..=upto_n {
        let step: RatMat2 = [
            [BigRational::zero(), pcf.eval_a(n)],
            [BigRational::one(), pcf.eval_b(n)],
        ];
        acc = rat_mat2_mul(&acc, &step);
    }
    acc
}

fn biv_compose_linear_n(poly: &BivPoly, scale: i64, offset: i64) -> discover::Result<BivPoly> {
    let canon = poly.canonicalize()?;
    if canon.is_zero() || canon.deg_n() == 0 {
        return Ok(canon);
    }
    let linear = BivPoly::var_n()
        .scale(&rat(scale, 1))
        .add(&BivPoly::from_i64(offset));
    let mut acc = BivPoly::zero();
    for row in canon.coeffs.iter().rev() {
        let row_poly = if row.is_empty() {
            BivPoly::zero()
        } else {
            BivPoly::from_coeffs(vec![row.clone()])?
        };
        acc = acc.mul(&linear)?.add(&row_poly);
    }
    Ok(acc)
}

// ============================================================================
// Deduplication: TrackBRegistry + Explicit Stage 4/6 `6C-1..3` Exclusion
// ============================================================================

struct DedupeContext<'a> {
    registry: &'a TrackBRegistry,
    registry_ratios: BTreeSet<[BigRational; 13]>,
    stage6c_ratios: BTreeSet<[BigRational; 13]>,
    seen_stage10_ratios: BTreeSet<[BigRational; 13]>,
}

fn pcf_tail_ratios(pcf: &Pcf, offset: usize) -> Option<[BigRational; 13]> {
    let mut out = Vec::with_capacity(13);
    for k in 1..=13usize {
        let n = offset + k;
        let an = pcf.eval_a(n);
        let bn = pcf.eval_b(n);
        let bn_prev = pcf.eval_b(n - 1);
        let denom = bn * bn_prev;
        if denom.is_zero() {
            return None;
        }
        out.push(an / denom);
    }
    out.try_into().ok()
}

fn param_pcf_tail_ratios(
    pcf: &ParametricPcf,
    p_val: &BigRational,
    offset: usize,
) -> Option<[BigRational; 13]> {
    let mut out = Vec::with_capacity(13);
    for k in 1..=13usize {
        let n = offset + k;
        let an = pcf.eval_a(n, p_val);
        let bn = pcf.eval_b(n, p_val);
        let bn_prev = pcf.eval_b(n - 1, p_val);
        let denom = bn * bn_prev;
        if denom.is_zero() {
            return None;
        }
        out.push(an / denom);
    }
    out.try_into().ok()
}

fn build_stage6c_exclusion_ratios() -> BTreeSet<[BigRational; 13]> {
    let mut set = BTreeSet::new();
    let p_samples = [2i64, 3, 4, 5, 6, 7, 8, 10];
    let mut insert_tail = |a_fn: &dyn Fn(i64, i64) -> i64, b_fn: &dyn Fn(i64, i64) -> i64| {
        for &p in &p_samples {
            for off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
                let mut vec = Vec::with_capacity(13);
                let mut ok = true;
                for k in 1..=13usize {
                    let n = (off + k) as i64;
                    let an = a_fn(n, p);
                    let bn = b_fn(n, p);
                    let bn_prev = b_fn(n - 1, p);
                    let den = i128::from(bn) * i128::from(bn_prev);
                    if den == 0 {
                        ok = false;
                        break;
                    }
                    vec.push(BigRational::new(BigInt::from(an), BigInt::from(den)));
                }
                if ok && let Ok(arr) = <[BigRational; 13]>::try_from(vec) {
                    set.insert(arr);
                }
            }
        }
    };

    // 6C-1 / 4A: 2F1(1, 1; r + 1/2; -1/(4p)), r in 1..=4, depth k in 0..=4.
    for r in 1..=4i64 {
        for k in 0..=4i64 {
            insert_tail(
                &|n, p| 2 * n * p * (n - 1) * (n - k) * (2 * n + 2 * r - 2 * k - 3),
                &|n, p| (4 * p - 1) * n * n + ((4 * r - 2) * p + 2 * k) * n,
            );
        }
    }

    // 6C-2 / 4B-1: Lerch-arctan q in 2..=4 and cubic companion 2x, depth k in 0..=3.
    for q in 2..=4i64 {
        for k in 0..=3i64 {
            insert_tail(
                &|n, p| {
                    let t = q * n - (k + 1) * q + 1;
                    n * p * (n - 1) * t * t
                },
                &|n, p| q * (p - 1) * n * n + (p + (2 * k + 1) * q - 1) * n,
            );
        }
    }
    for k in 0..=3i64 {
        insert_tail(
            &|n, p| {
                let t = 3 * n - 3 * k - 1;
                n * p * (n - 1) * t * t
            },
            &|n, p| 3 * (p - 1) * n * n + (2 * p + 6 * k + 1) * n,
        );
    }

    // 6C-3 / 4B-4: Algebraic roots (1 + 1/p)^(-1/q), q in 2..=3, depth k in 0..=3.
    for q in 2..=3i64 {
        for k in 0..=3i64 {
            insert_tail(
                &|n, p| q * n * p * (n - 1) * (n - k - 1) * (q * n - (k + 1) * q + 1),
                &|n, p| q * (p - 1) * n * n + ((2 * k + 1) * q - 1) * n,
            );
        }
    }

    set
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DedupeStatus {
    Unique,
    MatchedRegistry(usize),
    MatchedStage6C(usize),
    MatchedStage10Internal(usize),
}

impl<'a> DedupeContext<'a> {
    fn new(registry: &'a TrackBRegistry) -> Self {
        let registry_ratios: BTreeSet<[BigRational; 13]> = registry
            .pcf_index()
            .keys()
            .map(|k| k.ratios.clone())
            .collect();
        let stage6c_ratios = build_stage6c_exclusion_ratios();
        Self {
            registry,
            registry_ratios,
            stage6c_ratios,
            seen_stage10_ratios: BTreeSet::new(),
        }
    }

    fn classify_and_register_pcf(&mut self, pcf: &Pcf) -> DedupeStatus {
        let mut cand_vecs = Vec::new();
        for off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
            if let Some(v) = pcf_tail_ratios(pcf, off) {
                if self.registry_ratios.contains(&v) {
                    return DedupeStatus::MatchedRegistry(off);
                }
                if self.stage6c_ratios.contains(&v) {
                    return DedupeStatus::MatchedStage6C(off);
                }
                if self.seen_stage10_ratios.contains(&v) {
                    return DedupeStatus::MatchedStage10Internal(off);
                }
                cand_vecs.push(v);
            }
        }
        for v in cand_vecs {
            self.seen_stage10_ratios.insert(v);
        }
        DedupeStatus::Unique
    }

    fn classify_exact_key(&self, pcf: &Pcf, label: &str) -> String {
        if pcf.a1.is_some() || pcf.b1.is_some() {
            return "override_pcf_checked_via_label_agnostic_scan".to_string();
        }
        let mut b_desc = Vec::new();
        for c in pcf.b.coeffs.iter().rev() {
            if !c.is_integer() {
                return "non_integer_checked_via_label_agnostic_scan".to_string();
            }
            let Some(v) = c.to_integer().to_i64() else {
                return "i64_overflow_checked_via_label_agnostic_scan".to_string();
            };
            b_desc.push(v);
        }
        let mut a_desc = Vec::new();
        for c in pcf.a.coeffs.iter().rev() {
            if !c.is_integer() {
                return "non_integer_checked_via_label_agnostic_scan".to_string();
            }
            let Some(v) = c.to_integer().to_i64() else {
                return "i64_overflow_checked_via_label_agnostic_scan".to_string();
            };
            a_desc.push(v);
        }
        if b_desc.is_empty() || a_desc.is_empty() {
            return "degenerate_checked_via_label_agnostic_scan".to_string();
        }
        let b0_ov = pcf
            .b0
            .is_integer()
            .then(|| pcf.b0.to_integer().to_i64())
            .flatten();
        let cand = PcfCandidate {
            constant: label.to_string(),
            b_desc,
            a_desc,
            mobius: [0, 1, 1, 0],
            b0_override: b0_ov,
        };
        match self.registry.classify_pcf(&cand) {
            PcfDedupeVerdict::NoMatchWithinBounds { .. } => "no_match_within_bounds".to_string(),
            PcfDedupeVerdict::KnownEquivalent {
                class_id, source, ..
            } => format!("known_equivalent(class={class_id}, source={source})"),
            PcfDedupeVerdict::UncertifiedTail => "uncertified_tail".to_string(),
        }
    }

    fn classify_and_register_parametric(
        &mut self,
        pcf: &ParametricPcf,
        p_samples: &[i64],
    ) -> DedupeStatus {
        let mut all_vecs = Vec::new();
        for &pv in p_samples {
            let pr = rat(pv, 1);
            if pr < pcf.p_min {
                continue;
            }
            for off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
                if let Some(v) = param_pcf_tail_ratios(pcf, &pr, off) {
                    if self.registry_ratios.contains(&v) {
                        return DedupeStatus::MatchedRegistry(off);
                    }
                    if self.stage6c_ratios.contains(&v) {
                        return DedupeStatus::MatchedStage6C(off);
                    }
                    if self.seen_stage10_ratios.contains(&v) {
                        return DedupeStatus::MatchedStage10Internal(off);
                    }
                    all_vecs.push(v);
                }
            }
        }
        for v in all_vecs {
            self.seen_stage10_ratios.insert(v);
        }
        DedupeStatus::Unique
    }
}

// ============================================================================
// Automatic TailBound & ParametricRateCert Synthesizers
// ============================================================================

fn find_tail_bound(pcf: &Pcf, min_start: u32, depth: u32) -> Option<TailBound> {
    if !pcf_fits_tail_limits(pcf) {
        return None;
    }
    let lead_b = pcf.b.coeffs.last()?.clone();
    if lead_b.is_zero() {
        return None;
    }
    let sign: i8 = if lead_b.is_positive() { 1 } else { -1 };
    let deg_b = pcf.b.degree();
    let abs_lead_b = lead_b.abs();

    let fracs: [(i64, i64); 14] = [
        (95, 100),
        (9, 10),
        (85, 100),
        (4, 5),
        (3, 4),
        (7, 10),
        (2, 3),
        (3, 5),
        (1, 2),
        (2, 5),
        (1, 3),
        (1, 4),
        (1, 5),
        (1, 8),
    ];
    let rhos: [(i64, i64); 16] = [
        (1, 500),
        (1, 200),
        (1, 100),
        (1, 50),
        (1, 25),
        (1, 16),
        (1, 10),
        (1, 8),
        (1, 5),
        (1, 4),
        (1, 3),
        (1, 2),
        (2, 3),
        (3, 4),
        (7, 8),
        (15, 16),
    ];
    let starts: [u32; 8] = [min_start.max(2), 3, 4, 6, 8, 12, 20, 36];

    for &(rn, rd) in &rhos {
        let rho = rat(rn, rd);
        for &start in &starts {
            if start < min_start.max(2) {
                continue;
            }
            let d = depth.max(start + 16);
            for &(fn_, fd) in &fracs {
                let c = &abs_lead_b * rat(fn_, fd);
                if c.numer().bits() > 64 || c.denom().bits() > 64 {
                    continue;
                }
                let mut coeffs = vec![BigRational::zero(); deg_b + 1];
                coeffs[deg_b] = c;
                let lower = UniPoly::from_coeffs(coeffs);
                let tb = TailBound {
                    lower,
                    sign,
                    start,
                    depth: d,
                    rho: rho.clone(),
                };
                if tail::enclose(pcf, &tb).is_some() {
                    return Some(tb);
                }
            }
            // Also try scaled copy of signed b(n) when deg_b >= 1.
            let b_signed = pcf.b.scale(&rat(i64::from(sign), 1));
            for &(fn_, fd) in &[(9, 10), (4, 5), (3, 4), (2, 3), (1, 2), (1, 3)] {
                let lower = b_signed.scale(&rat(fn_, fd));
                if lower.coeffs.len() <= 5
                    && lower
                        .coeffs
                        .iter()
                        .all(|x| x.numer().bits() <= 64 && x.denom().bits() <= 64)
                {
                    let tb = TailBound {
                        lower,
                        sign,
                        start,
                        depth: d,
                        rho: rho.clone(),
                    };
                    if tail::enclose(pcf, &tb).is_some() {
                        return Some(tb);
                    }
                }
            }
        }
    }
    None
}

fn check_parametric_rate_candidate(pcf: &ParametricPcf, rate: &ParametricRateCert) -> bool {
    let start_i = rate.start as i64;
    if start_i < pcf.override_end() {
        return false;
    }
    let Ok(lower) = rate.lower.canonicalize() else {
        return false;
    };
    let Ok(lower_prev) = lower.shift_n(-1) else {
        return false;
    };
    let sign_rat = rat(i64::from(rate.sign), 1);
    let residual = pcf.b.scale(&sign_rat).sub(&lower);
    if !lower.is_positive_from(start_i, &pcf.p_min)
        || !residual.is_positive_from(start_i + 1, &pcf.p_min)
    {
        return false;
    }
    let Ok(res_mul) = residual.mul(&lower_prev) else {
        return false;
    };
    if !res_mul
        .add(&pcf.a)
        .is_positive_from(start_i + 1, &pcf.p_min)
    {
        return false;
    }
    let Ok(prod) = lower.mul(&lower_prev) else {
        return false;
    };
    let bound = prod.scale(&rate.rho);
    if !bound.add(&pcf.a).is_positive_from(start_i + 1, &pcf.p_min)
        || !bound.sub(&pcf.a).is_positive_from(start_i + 1, &pcf.p_min)
    {
        return false;
    }
    // Check prefix denominators and base case at k = start.
    let mut q_prev = BivPoly::zero();
    let mut q_curr = BivPoly::one();
    for k in 1..=rate.start {
        let (Ok(ak), Ok(bk)) = (pcf.eval_a_biv(k), pcf.eval_b_biv(k)) else {
            return false;
        };
        let (Ok(t1), Ok(t2)) = (bk.mul(&q_curr), ak.mul(&q_prev)) else {
            return false;
        };
        let q_next = t1.add(&t2);
        if !q_next.is_nonzero_from(0, &pcf.p_min) {
            return false;
        }
        q_prev = q_curr;
        q_curr = q_next;
    }
    let Ok(l_start) = lower.eval_n_biv(start_i) else {
        return false;
    };
    let signed_q = q_curr.scale(&sign_rat);
    let Ok(rhs) = l_start.mul(&q_prev) else {
        return false;
    };
    if q_prev.is_positive_from(0, &pcf.p_min) {
        signed_q.sub(&rhs).is_nonneg_from(0, &pcf.p_min)
    } else if q_prev.neg().is_positive_from(0, &pcf.p_min) {
        rhs.sub(&signed_q).is_nonneg_from(0, &pcf.p_min)
    } else {
        false
    }
}

fn find_parametric_rate_cert(pcf: &ParametricPcf) -> Option<ParametricRateCert> {
    let min_start = (pcf.override_end().max(2)) as usize;
    let rhos: [(i64, i64); 34] = [
        (1, 1_048_576),
        (1, 262_144),
        (1, 65_536),
        (1, 16_384),
        (1, 4096),
        (1, 2048),
        (1, 1024),
        (1, 512),
        (1, 256),
        (1, 128),
        (1, 80),
        (1, 64),
        (1, 48),
        (1, 32),
        (1, 24),
        (1, 16),
        (1, 12),
        (1, 10),
        (1, 8),
        (1, 6),
        (1, 5),
        (1, 4),
        (3, 10),
        (1, 3),
        (2, 5),
        (1, 2),
        (3, 5),
        (2, 3),
        (3, 4),
        (4, 5),
        (7, 8),
        (9, 10),
        (15, 16),
        (31, 32),
    ];
    let fracs: [(i64, i64); 11] = [
        (19, 20),
        (9, 10),
        (7, 8),
        (4, 5),
        (3, 4),
        (2, 3),
        (3, 5),
        (1, 2),
        (2, 5),
        (1, 3),
        (1, 4),
    ];
    let mut starts = Vec::new();
    for s in [min_start, min_start + 1, min_start + 2, 4, 6, 8, 10, 12] {
        if (min_start..=12).contains(&s) && !starts.contains(&s) {
            starts.push(s);
        }
    }

    // Prefer minimal start first so super-exponential anchors are measured at their earliest
    // valid start (typically n = 2), then find the sharpest rho at that start.
    for &start in &starts {
        for sign in [1i8, -1i8] {
            let b_signed = pcf.b.scale(&rat(i64::from(sign), 1));
            for &(rn, rd) in &rhos {
                let rho = rat(rn, rd);
                for &(fn_, fd) in &fracs {
                    let lower = b_signed.scale(&rat(fn_, fd));
                    let cand = ParametricRateCert {
                        lower,
                        sign,
                        start,
                        rho: rho.clone(),
                    };
                    if check_parametric_rate_candidate(pcf, &cand) {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// High-Precision Fixed-Point Convergent Evaluation & PSLQ Helper
// ============================================================================

fn eval_pcf_fixed(pcf: &Pcf, depth: usize, prec_bits: u32) -> Option<BigInt> {
    let mut p_prev = BigInt::one();
    let mut q_prev = BigInt::zero();
    let mut p_curr = pcf.b0.to_integer();
    let mut q_curr = BigInt::one();
    for n in 1..=depth {
        let an = pcf.eval_a(n).to_integer();
        let bn = pcf.eval_b(n).to_integer();
        let p_next = &bn * &p_curr + &an * &p_prev;
        let q_next = &bn * &q_curr + &an * &q_prev;
        if q_next.is_zero() {
            return None;
        }
        p_prev = p_curr;
        q_prev = q_curr;
        p_curr = p_next;
        q_curr = q_next;
    }
    let scaled = &p_curr << (prec_bits as usize);
    Some(scaled / &q_curr)
}

fn identify_pcf_pslq(
    pcf: &Pcf,
    basis: &StandardBasis200,
    depth: usize,
) -> (Option<String>, Option<String>, Option<u32>) {
    let Some(val_fixed) = eval_pcf_fixed(pcf, depth, DEFAULT_PREC_BITS) else {
        return (None, None, None);
    };
    let dec = fixed_to_decimal(&val_fixed, DEFAULT_PREC_BITS, 30);
    if let Some(rel) = basis.identify(&val_fixed, 16, 180)
        && rel.has_non_constant_relation()
    {
        return (
            Some(dec),
            Some(rel.format_closed_form()),
            Some(rel.snr_bits),
        );
    }
    (Some(dec), None, None)
}

// ============================================================================
// LANE 10A: CMF Trajectory Rays (2x2 and 3x3)
// ============================================================================

fn eval_unipoly_along_ray(
    expr: &Expr,
    x_poly: &UniPoly,
    y_poly: &UniPoly,
) -> discover::Result<UniPoly> {
    match expr {
        Expr::Num(c) => Ok(UniPoly::constant(c.clone())),
        Expr::Var(name) if name == "x" => Ok(x_poly.clone()),
        Expr::Var(name) if name == "y" => Ok(y_poly.clone()),
        Expr::Neg(a) => Ok(eval_unipoly_along_ray(a, x_poly, y_poly)?.neg()),
        Expr::Add(a, b) => Ok(eval_unipoly_along_ray(a, x_poly, y_poly)?
            .add(&eval_unipoly_along_ray(b, x_poly, y_poly)?)),
        Expr::Sub(a, b) => Ok(eval_unipoly_along_ray(a, x_poly, y_poly)?
            .sub(&eval_unipoly_along_ray(b, x_poly, y_poly)?)),
        Expr::Mul(a, b) => Ok(eval_unipoly_along_ray(a, x_poly, y_poly)?
            .mul(&eval_unipoly_along_ray(b, x_poly, y_poly)?)?),
        Expr::Div(a, b) => {
            let num = eval_unipoly_along_ray(a, x_poly, y_poly)?;
            let den = eval_unipoly_along_ray(b, x_poly, y_poly)?;
            let c = den
                .as_constant()
                .ok_or("non-constant denominator in CMF entry")?;
            if c.is_zero() {
                return Err("division by zero in CMF entry".into());
            }
            Ok(num.scale(&c.recip()))
        }
        Expr::Pow(base, exp) => {
            let ep = eval_unipoly_along_ray(exp, x_poly, y_poly)?;
            let ec = ep.as_constant().ok_or("non-constant exponent")?;
            let k = ec
                .to_integer()
                .to_usize()
                .ok_or("invalid exponent in CMF entry")?;
            let b = eval_unipoly_along_ray(base, x_poly, y_poly)?;
            let mut acc = UniPoly::one();
            for _ in 0..k {
                acc = acc.mul(&b)?;
            }
            Ok(acc)
        }
        _ => Err("unsupported expression in CMF entry".into()),
    }
}

fn ray_coord_poly(base: &BigRational, step: usize, shift_steps: i64, offset: i64) -> UniPoly {
    let step_r = rat(step as i64, 1);
    let c0 = base + &step_r * rat(shift_steps, 1) + rat(offset, 1);
    UniPoly::from_coeffs(vec![c0, step_r])
}

fn build_ray_mat2_local(
    mx: &[[Expr; 2]; 2],
    my: &[[Expr; 2]; 2],
    ray: &RaySpec,
) -> discover::Result<PolyMat2> {
    let eval_m = |m: &[[Expr; 2]; 2], xp: &UniPoly, yp: &UniPoly| -> discover::Result<PolyMat2> {
        Ok([
            [
                eval_unipoly_along_ray(&m[0][0], xp, yp)?,
                eval_unipoly_along_ray(&m[0][1], xp, yp)?,
            ],
            [
                eval_unipoly_along_ray(&m[1][0], xp, yp)?,
                eval_unipoly_along_ray(&m[1][1], xp, yp)?,
            ],
        ])
    };
    let mut acc: PolyMat2 = [
        [UniPoly::one(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::one()],
    ];
    let y_prev = ray_coord_poly(&ray.y0, ray.dy, -1, 0);
    for i in 0..ray.dx {
        let x_step = ray_coord_poly(&ray.x0, ray.dx, -1, i as i64);
        let step = eval_m(mx, &x_step, &y_prev)?;
        acc = poly_mat2_mul(&acc, &step)?;
    }
    let x_curr = ray_coord_poly(&ray.x0, ray.dx, 0, 0);
    for j in 0..ray.dy {
        let y_step = ray_coord_poly(&ray.y0, ray.dy, -1, j as i64);
        let step = eval_m(my, &x_curr, &y_step)?;
        acc = poly_mat2_mul(&acc, &step)?;
    }
    Ok(acc)
}

/// Build the exact dense 2x2 Gauss 2F1 contiguous CMF for beta = 1 and rational z != 0, 1:
///   M_x(x, y) = [[x, -x], [-(1 - z)*y, y + z*x]]
///   M_y(x, y) = [[z*y - (1 - z)*x, x], [(1 - z)*y, -(1 - z)*y]]
/// Note: C = [[1, 0], [1 - z, 1]] triangularizes (M_x, M_y) simultaneously:
///   C^{-1} M_x C = [[z*x, -x], [0, x + y]]
///   C^{-1} M_y C = [[z*y,  x], [0, -(1 - z)*(x + y)]].
fn gauss_2f1_cmf2(z: &BigRational) -> Cmf2Triang {
    let one_m_z = BigRational::one() - z;
    let neg_one_m_z = -&one_m_z;
    let zero = BigRational::zero();
    let one = BigRational::one();
    let neg_one = -BigRational::one();
    let mx = [
        [
            expr_lin_xy(&zero, &one, &zero),
            expr_lin_xy(&zero, &neg_one, &zero),
        ],
        [
            expr_lin_xy(&zero, &zero, &neg_one_m_z),
            expr_lin_xy(&zero, z, &one),
        ],
    ];
    let my = [
        [
            expr_lin_xy(&zero, &neg_one_m_z, z),
            expr_lin_xy(&zero, &one, &zero),
        ],
        [
            expr_lin_xy(&zero, &zero, &one_m_z),
            expr_lin_xy(&zero, &zero, &neg_one_m_z),
        ],
    ];
    let c: RatMat2 = [
        [BigRational::one(), BigRational::zero()],
        [one_m_z.clone(), BigRational::one()],
    ];
    let cinv: RatMat2 = [
        [BigRational::one(), BigRational::zero()],
        [-one_m_z, BigRational::one()],
    ];
    (mx, my, c, cinv)
}

/// Build an exact dense SL_2(Z)-conjugated Euler-Beta CMF with `r_x + r_y = 1`:
///   M_x_u(x, y) = [[x + 1, x + y + 2], [0, r_x * (x + y + 2)]]
///   M_y_u(x, y) = [[y + 1, -(x + y + 2)], [0, r_y * (x + y + 2)]]
fn beta_cmf2_dense(rx: i64, ry: i64) -> Cmf2Triang {
    let xp1 = Expr::mk_add(Expr::var("x"), Expr::int(1));
    let yp1 = Expr::mk_add(Expr::var("y"), Expr::int(1));
    let s = Expr::mk_add(Expr::mk_add(Expr::var("x"), Expr::var("y")), Expr::int(2));
    let mx_u = [
        [xp1, s.clone()],
        [Expr::int(0), Expr::mk_mul(Expr::int(rx), s.clone())],
    ];
    let my_u = [
        [yp1, Expr::mk_neg(s.clone())],
        [Expr::int(0), Expr::mk_mul(Expr::int(ry), s)],
    ];
    let c_int = [[1i64, 1], [1, 2]];
    let cinv_int = [[2i64, -1], [-1, 1]];
    let conj2 = |m: &ExprMat2| -> ExprMat2 {
        let lin = |a: i64, ea: &Expr, b: i64, eb: &Expr| -> Expr {
            let mut terms = Vec::new();
            if a != 0 {
                terms.push(Expr::mk_mul(Expr::int(a), ea.clone()));
            }
            if b != 0 {
                terms.push(Expr::mk_mul(Expr::int(b), eb.clone()));
            }
            match terms.len() {
                0 => Expr::int(0),
                1 => terms[0].clone(),
                _ => Expr::mk_add(terms[0].clone(), terms[1].clone()),
            }
        };
        let cm = [
            [
                lin(c_int[0][0], &m[0][0], c_int[0][1], &m[1][0]),
                lin(c_int[0][0], &m[0][1], c_int[0][1], &m[1][1]),
            ],
            [
                lin(c_int[1][0], &m[0][0], c_int[1][1], &m[1][0]),
                lin(c_int[1][0], &m[0][1], c_int[1][1], &m[1][1]),
            ],
        ];
        [
            [
                lin(cinv_int[0][0], &cm[0][0], cinv_int[1][0], &cm[0][1]),
                lin(cinv_int[0][1], &cm[0][0], cinv_int[1][1], &cm[0][1]),
            ],
            [
                lin(cinv_int[0][0], &cm[1][0], cinv_int[1][0], &cm[1][1]),
                lin(cinv_int[0][1], &cm[1][0], cinv_int[1][1], &cm[1][1]),
            ],
        ]
    };
    let c_rat: RatMat2 = [[rat(1, 1), rat(1, 1)], [rat(1, 1), rat(2, 1)]];
    let cinv_rat: RatMat2 = [[rat(2, 1), rat(-1, 1)], [rat(-1, 1), rat(1, 1)]];
    (conj2(&mx_u), conj2(&my_u), c_rat, cinv_rat)
}

/// Build the exact dense 2x2 zeta(2) WZ CMF conjugated by unimodular C = [[1, 1], [1, 2]]:
/// Upper-triangular core:
///   M_x_u(x, y) = [[(x + 1)^2, x + y + 1], [0, (x + 1)*(x + y + 1)]]
///   M_y_u(x, y) = [[y^2,       x + y + 1], [0, y*(x + y + 1)]]
fn zeta2_wz_cmf2_dense() -> discover::Result<Cmf2Triang> {
    let xp1 = Expr::mk_add(Expr::var("x"), Expr::int(1));
    let xpyp1 = Expr::mk_add(Expr::mk_add(Expr::var("x"), Expr::var("y")), Expr::int(1));
    let mx_u = [
        [Expr::mk_mul(xp1.clone(), xp1.clone()), xpyp1.clone()],
        [Expr::int(0), Expr::mk_mul(xp1, xpyp1.clone())],
    ];
    let my_u = [
        [Expr::mk_mul(Expr::var("y"), Expr::var("y")), xpyp1.clone()],
        [Expr::int(0), Expr::mk_mul(Expr::var("y"), xpyp1)],
    ];
    let c_int = [[1i64, 1], [1, 2]];
    let cinv_int = [[2i64, -1], [-1, 1]];
    let conj2 = |m: &[[Expr; 2]; 2]| -> [[Expr; 2]; 2] {
        let lin = |a: i64, ea: &Expr, b: i64, eb: &Expr| -> Expr {
            let mut terms = Vec::new();
            if a != 0 {
                terms.push(Expr::mk_mul(Expr::int(a), ea.clone()));
            }
            if b != 0 {
                terms.push(Expr::mk_mul(Expr::int(b), eb.clone()));
            }
            match terms.len() {
                0 => Expr::int(0),
                1 => terms[0].clone(),
                _ => Expr::mk_add(terms[0].clone(), terms[1].clone()),
            }
        };
        let cm = [
            [
                lin(c_int[0][0], &m[0][0], c_int[0][1], &m[1][0]),
                lin(c_int[0][0], &m[0][1], c_int[0][1], &m[1][1]),
            ],
            [
                lin(c_int[1][0], &m[0][0], c_int[1][1], &m[1][0]),
                lin(c_int[1][0], &m[0][1], c_int[1][1], &m[1][1]),
            ],
        ];
        [
            [
                lin(cinv_int[0][0], &cm[0][0], cinv_int[1][0], &cm[0][1]),
                lin(cinv_int[0][1], &cm[0][0], cinv_int[1][1], &cm[0][1]),
            ],
            [
                lin(cinv_int[0][0], &cm[1][0], cinv_int[1][0], &cm[1][1]),
                lin(cinv_int[0][1], &cm[1][0], cinv_int[1][1], &cm[1][1]),
            ],
        ]
    };
    let c_rat: RatMat2 = [[rat(1, 1), rat(1, 1)], [rat(1, 1), rat(2, 1)]];
    let cinv_rat: RatMat2 = [[rat(2, 1), rat(-1, 1)], [rat(-1, 1), rat(1, 1)]];
    Ok((conj2(&mx_u), conj2(&my_u), c_rat, cinv_rat))
}

/// Extract an exact `CmfTrajectoryPcfCert` from a 2x2 CMF (which triangularizes under `C`)
/// along rational-slope ray `ray`.
fn synthesize_cmf2_trajectory_cert(
    mx: &[[Expr; 2]; 2],
    my: &[[Expr; 2]; 2],
    c_mat: &RatMat2,
    cinv_mat: &RatMat2,
    ray: &RaySpec,
    use_mobius_anchor: bool,
) -> Option<(CmfTrajectoryPcfCert, UniPoly, UniPoly)> {
    let t_ray = build_ray_mat2_local(mx, my, ray).ok()?;
    let c_poly: PolyMat2 = [
        [
            UniPoly::constant(c_mat[0][0].clone()),
            UniPoly::constant(c_mat[0][1].clone()),
        ],
        [
            UniPoly::constant(c_mat[1][0].clone()),
            UniPoly::constant(c_mat[1][1].clone()),
        ],
    ];
    let cinv_poly: PolyMat2 = [
        [
            UniPoly::constant(cinv_mat[0][0].clone()),
            UniPoly::constant(cinv_mat[0][1].clone()),
        ],
        [
            UniPoly::constant(cinv_mat[1][0].clone()),
            UniPoly::constant(cinv_mat[1][1].clone()),
        ],
    ];
    let t_upper = poly_mat2_mul(&poly_mat2_mul(&cinv_poly, &t_ray).ok()?, &c_poly).ok()?;
    if !t_upper[1][0].is_zero() || t_upper[0][1].is_zero() {
        return None;
    }

    // Divide out common polynomial GCD from T_upper to keep degrees minimal.
    let g_pq = unipoly_gcd(t_upper[0][0].clone(), t_upper[0][1].clone());
    let g_all = unipoly_gcd(g_pq, t_upper[1][1].clone());
    let (p_poly, _) = t_upper[0][0].div_rem(&g_all)?;
    let (q_poly, _) = t_upper[0][1].div_rem(&g_all)?;
    let (r_poly, _) = t_upper[1][1].div_rem(&g_all)?;

    // Exact Euler term ratio: u(n) / v(n) = (Q(n) * P(n-1)) / (Q(n-1) * R(n)).
    let p_prev = p_poly.shift(-1).ok()?;
    let q_prev = q_poly.shift(-1).ok()?;
    let num_raw = q_poly.mul(&p_prev).ok()?;
    let den_raw = q_prev.mul(&r_poly).ok()?;
    if num_raw.is_zero() || den_raw.is_zero() {
        return None;
    }
    let g_uv = unipoly_gcd(num_raw.clone(), den_raw.clone());
    let (u_red, _) = num_raw.div_rem(&g_uv)?;
    let (v_red, _) = den_raw.div_rem(&g_uv)?;

    // Clear denominators jointly so u, v in Z[n] with v(n) > 0 for large n.
    let mut lcm_d = BigInt::one();
    for c in u_red.coeffs.iter().chain(&v_red.coeffs) {
        lcm_d = lcm_d.lcm(c.denom());
    }
    let mut u_int = u_red.scale(&BigRational::from_integer(lcm_d.clone()));
    let mut v_int = v_red.scale(&BigRational::from_integer(lcm_d));
    let mut g_int = BigInt::zero();
    for c in u_int.coeffs.iter().chain(&v_int.coeffs) {
        g_int = g_int.gcd(c.numer());
    }
    if g_int.is_zero() {
        return None;
    }
    u_int = u_int.scale(&BigRational::new(BigInt::one(), g_int.clone()));
    v_int = v_int.scale(&BigRational::new(BigInt::one(), g_int));
    if v_int.coeffs.last().is_some_and(Signed::is_negative) {
        u_int = u_int.neg();
        v_int = v_int.neg();
    }

    if !v_int.is_nonzero_from(1) {
        return None;
    }
    let v_prev = v_int.shift(-1).ok()?;
    let a_poly = u_int.mul(&v_prev).ok()?.neg();
    let b_poly = v_int.add(&u_int);
    let a1_val = u_int.eval_i64(1);
    let b1_val = v_int.eval_i64(1);
    if a1_val.is_zero() || b1_val.is_zero() {
        return None;
    }

    let euler_pcf = Pcf {
        b0: rat(0, 1),
        a1: Some(a1_val),
        b1: Some(b1_val),
        a: a_poly,
        b: b_poly,
    };
    if !pcf_fits_tail_limits(&euler_pcf) {
        return None;
    }

    // Build exact coboundary W_upper(n) = [[-Q(n), 0], [P(n), P(n)*v(n)]], reduced by gcd(P, Q).
    let g_w = unipoly_gcd(p_poly.clone(), q_poly.clone());
    let (p_w, _) = p_poly.div_rem(&g_w)?;
    let (q_w, _) = q_poly.div_rem(&g_w)?;
    let w11_raw = p_w.mul(&v_int).ok()?;
    let w_upper: PolyMat2 = [[q_w.neg(), UniPoly::zero()], [p_w.clone(), w11_raw]];
    let w_dense = poly_mat2_mul(&c_poly, &w_upper).ok()?;

    // Solve lambda1(n) / lambda2(n) = (w11_raw(n-1)) / (g_all(n) * p_w(n) * r_poly(n)).
    let l1_raw = w_upper[1][1].shift(-1).ok()?;
    let l2_raw = g_all.mul(&p_w).ok()?.mul(&r_poly).ok()?;
    let g_l = unipoly_gcd(l1_raw.clone(), l2_raw.clone());
    let (l1_red, _) = l1_raw.div_rem(&g_l)?;
    let (l2_red, _) = l2_raw.div_rem(&g_l)?;
    let mut l_lcm = BigInt::one();
    for c in l1_red.coeffs.iter().chain(&l2_red.coeffs) {
        l_lcm = l_lcm.lcm(c.denom());
    }
    let lambda1 = l1_red.scale(&BigRational::from_integer(l_lcm.clone()));
    let lambda2 = l2_red.scale(&BigRational::from_integer(l_lcm));

    // Optionally apply a non-trivial integer equivalence scaling (MobiusToAnchor) to test that path too.
    let (final_pcf, final_w, final_l1, final_l2, limit_proof, tail_bound) = if use_mobius_anchor {
        // Scale by s = 2: a'(n) = 4*a(n), b'(n) = 2*b(n), b0' = 1 (Mobius: pcf' = pcf + 1).
        let anchor_tb = find_tail_bound(&euler_pcf, 2, 48)?;
        let scaled_pcf = Pcf {
            b0: rat(1, 1),
            a1: euler_pcf.a1.as_ref().map(|x| x * rat(2, 1)),
            b1: euler_pcf.b1.as_ref().map(|x| x * rat(2, 1)),
            a: euler_pcf.a.scale(&rat(4, 1)),
            b: euler_pcf.b.scale(&rat(2, 1)),
        };
        if !pcf_fits_tail_limits(&scaled_pcf) {
            return None;
        }
        let scaled_tb = find_tail_bound(&scaled_pcf, 2, 48)?;
        // M_euler * D = D * M_scaled with D = diag(1, 2) => W_scaled = W_dense * diag(1, 2),
        // M_euler * diag(1, 2) = [[0, 2*a], [1, 2*b]], diag(1, 2) * M_scaled = [[0, 4*a], [2, 4*b]] = 2 * [[0, 2*a], [1, 2*b]].
        // So 2 * T_ray * (W_dense * diag(1, 2)) = lambda2/lambda1 * (W_dense(n-1) * diag(1, 2)) * M_scaled!
        let d_mat: PolyMat2 = [
            [UniPoly::one(), UniPoly::zero()],
            [UniPoly::zero(), UniPoly::from_i64(&[2])],
        ];
        let w_sc = poly_mat2_mul(&w_dense, &d_mat).ok()?;
        let l1_sc = lambda1.scale(&rat(2, 1));
        let l2_sc = lambda2.clone();
        // Gauge from scaled_pcf to euler_pcf: M_scaled * diag(2, 1) = [[0, 4a], [2, 2b]] = 2 * diag(2, 1) * M_euler?
        // Check: diag(2, 1) * [[0, a], [1, b]] = [[0, 2a], [1, b]]; M_scaled * diag(2, 1) = [[0, 4a], [2, 2b]] = 2 * [[0, 2a], [1, b]]!
        // Wait: verify_matrix_gauge checks lambda1 * M1 * U == lambda2 * U(n-1) * M2, and P1(1)*U(1) == scale * H * P2(1).
        // P1(1) = [[b1', b0'*b1'+a1'], [1, b0']]? Wait: P_pcf(1) = [[1, b0],[0,1]] * [[0, a1],[1, b1]] = [[b0, a1+b0*b1],[1, b1]].
        // Check P_scaled(1) * diag(2, 1) = [[1, 2*a1 + 2*b1], [1, 2*b1]] * [[2, 0], [0, 1]] = [[2, 2*a1 + 2*b1], [2, 2*b1]].
        // Check H * P_euler(1) with H = [[1, 1], [0, 1]] (pcf1 = pcf2 + 1):
        // [[1, 1], [0, 1]] * [[0, a1], [1, b1]] = [[1, a1 + b1], [1, b1]].
        // So P_scaled(1) * diag(2, 1) == 2 * H * P_euler(1)!
        let gauge_cert = PcfProofCert::MatrixGauge {
            u: [
                [UniPoly::from_i64(&[2]), UniPoly::zero()],
                [UniPoly::zero(), UniPoly::one()],
            ],
            lambda1: UniPoly::one(),
            lambda2: UniPoly::from_i64(&[2]),
            start_n: 2,
            shift: 0,
            boundary_scale: rat(2, 1),
        };
        let lp = TrajectoryLimitProof::MobiusToAnchor {
            anchor_pcf: euler_pcf,
            alpha: rat(1, 1),
            beta: rat(1, 1),
            gamma: rat(0, 1),
            delta: rat(1, 1),
            gauge_cert,
            anchor_tail: anchor_tb,
            anchor_limit: Some(Box::new(AnchorLimitProof::EqualsEulerSeries {
                c0: rat(0, 1),
                u: u_int.clone(),
                v: v_int.clone(),
                cert: PcfProofCert::EulerDirect,
            })),
        };
        (scaled_pcf, w_sc, l1_sc, l2_sc, lp, scaled_tb)
    } else {
        let tb = find_tail_bound(&euler_pcf, 2, 48)?;
        let lp = TrajectoryLimitProof::EqualsEulerSeries {
            c0: rat(0, 1),
            u: u_int.clone(),
            v: v_int.clone(),
            cert: PcfProofCert::EulerDirect,
        };
        (euler_pcf, w_dense, lambda1, lambda2, lp, tb)
    };

    // Find minimal n0 >= 2 where det(W(n0-1)), lambda1, lambda2, det(T_ray) are all non-zero.
    let mut chosen_n0 = None;
    for cand_n0 in 2..=6usize {
        let n0_i = cand_n0 as i64;
        let det_w = final_w[0][0]
            .mul(&final_w[1][1])
            .ok()?
            .sub(&final_w[0][1].mul(&final_w[1][0]).ok()?);
        let det_t = t_ray[0][0]
            .mul(&t_ray[1][1])
            .ok()?
            .sub(&t_ray[0][1].mul(&t_ray[1][0]).ok()?);
        if det_w.is_nonzero_from(n0_i - 1)
            && det_t.is_nonzero_from(n0_i)
            && final_l1.is_nonzero_from(n0_i)
            && final_l2.is_nonzero_from(n0_i)
            && final_pcf.a.is_nonzero_from(n0_i)
            && (1..cand_n0).all(|k| !det_t.eval_i64(k as i64).is_zero())
        {
            chosen_n0 = Some(cand_n0);
            break;
        }
    }
    let n0 = chosen_n0?;

    // Compute exact prefix boundary_h = P_ray(n0 - 1) * W(n0 - 1) * P_pcf(n0 - 1)^{-1}.
    let mut p_ray: RatMat2 = [
        [BigRational::one(), BigRational::zero()],
        [BigRational::zero(), BigRational::one()],
    ];
    for k in 1..n0 {
        let step = poly_mat2_eval(&t_ray, k as i64);
        p_ray = rat_mat2_mul(&p_ray, &step);
    }
    let w0 = poly_mat2_eval(&final_w, (n0 as i64) - 1);
    let p_pcf = pcf_prefix_mat2(&final_pcf, n0 - 1);
    let p_pcf_inv = rat_mat2_inv(&p_pcf)?;
    let boundary_h = rat_mat2_mul(&rat_mat2_mul(&p_ray, &w0), &p_pcf_inv);

    let cert = CmfTrajectoryPcfCert {
        cocycle: CmfCocycleSpec::Dim2 {
            mx: mx.clone(),
            my: my.clone(),
        },
        ray: ray.clone(),
        n0,
        pcf: final_pcf,
        coboundary: CmfTrajectoryCoboundary::Dim2 {
            w: final_w,
            lambda1: final_l1,
            lambda2: final_l2,
            boundary_h,
            boundary_scale: rat(1, 1),
        },
        tail_bound,
        limit_proof,
    };

    verify_cmf_trajectory_pcf(&cert).ok()?;
    Some((cert, u_int, v_int))
}

fn conj3_expr(c: [[i64; 3]; 3], m: &[[Expr; 3]; 3], cinv: [[i64; 3]; 3]) -> [[Expr; 3]; 3] {
    let lin_comb = |terms: [(i64, &Expr); 3]| -> Expr {
        let mut acc = Expr::int(0);
        let mut first = true;
        for (coeff, e) in terms {
            if coeff != 0 {
                let term = if coeff == 1 {
                    e.clone()
                } else {
                    Expr::mk_mul(Expr::int(coeff), e.clone())
                };
                if first {
                    acc = term;
                    first = false;
                } else {
                    acc = Expr::mk_add(acc, term);
                }
            }
        }
        acc
    };
    let cm: [[Expr; 3]; 3] = std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            lin_comb([
                (c[i][0], &m[0][j]),
                (c[i][1], &m[1][j]),
                (c[i][2], &m[2][j]),
            ])
        })
    });
    std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            lin_comb([
                (cinv[0][j], &cm[i][0]),
                (cinv[1][j], &cm[i][1]),
                (cinv[2][j], &cm[i][2]),
            ])
        })
    })
}

/// Lift a verified 2x2 CMF trajectory certificate into a genuine dense non-split 3x3 CMF
/// (with non-zero coupling block `c0(n), c1(n)` and dense unimodular `GL_3(Z)` conjugation),
/// supporting both `BlockReduction3::UpperTriangular` and `BlockReduction3::LowerTriangular`.
fn lift_cmf2_to_dense_non_split_cmf3(
    base: &CmfTrajectoryPcfCert,
    lower_triangular_block: bool,
) -> Option<CmfTrajectoryPcfCert> {
    let CmfCocycleSpec::Dim2 { mx: mx2, my: my2 } = &base.cocycle else {
        return None;
    };
    let CmfTrajectoryCoboundary::Dim2 {
        w: w2,
        lambda1,
        lambda2,
        ..
    } = &base.coboundary
    else {
        return None;
    };

    // Scalar 1x1 cocycle: d_x(x, y) = (x + 2), d_y(x, y) = (y + 2) -> commutes identically.
    let dx_expr = Expr::mk_add(Expr::var("x"), Expr::int(2));
    let dy_expr = Expr::mk_add(Expr::var("y"), Expr::int(2));

    // Non-split 3x3 cocycle extension using polynomial gauge vector g = (1, 1):
    //   Upper: u_x = M_x * g - g * d_x, u_y = M_y * g - g * d_y
    //   Lower: v_x = g^T * M_x - d_x * g^T, v_y = g^T * M_y - d_y * g^T
    // Then along any ray, T_ray_ext has block coupling:
    //   Upper: T_02(n) = T_ray_2(n) * g - g * D_ray(n)
    //   Lower: T_20(n) = g^T * T_ray_2(n) - D_ray(n) * g^T
    let z = Expr::int(0);
    let (mx_block, my_block) = if !lower_triangular_block {
        let ux0 = Expr::mk_sub(
            Expr::mk_add(mx2[0][0].clone(), mx2[0][1].clone()),
            dx_expr.clone(),
        );
        let ux1 = Expr::mk_sub(
            Expr::mk_add(mx2[1][0].clone(), mx2[1][1].clone()),
            dx_expr.clone(),
        );
        let uy0 = Expr::mk_sub(
            Expr::mk_add(my2[0][0].clone(), my2[0][1].clone()),
            dy_expr.clone(),
        );
        let uy1 = Expr::mk_sub(
            Expr::mk_add(my2[1][0].clone(), my2[1][1].clone()),
            dy_expr.clone(),
        );
        (
            [
                [mx2[0][0].clone(), mx2[0][1].clone(), ux0],
                [mx2[1][0].clone(), mx2[1][1].clone(), ux1],
                [z.clone(), z.clone(), dx_expr.clone()],
            ],
            [
                [my2[0][0].clone(), my2[0][1].clone(), uy0],
                [my2[1][0].clone(), my2[1][1].clone(), uy1],
                [z.clone(), z, dy_expr.clone()],
            ],
        )
    } else {
        let vx0 = Expr::mk_sub(
            Expr::mk_add(mx2[0][0].clone(), mx2[1][0].clone()),
            dx_expr.clone(),
        );
        let vx1 = Expr::mk_sub(
            Expr::mk_add(mx2[0][1].clone(), mx2[1][1].clone()),
            dx_expr.clone(),
        );
        let vy0 = Expr::mk_sub(
            Expr::mk_add(my2[0][0].clone(), my2[1][0].clone()),
            dy_expr.clone(),
        );
        let vy1 = Expr::mk_sub(
            Expr::mk_add(my2[0][1].clone(), my2[1][1].clone()),
            dy_expr.clone(),
        );
        (
            [
                [mx2[0][0].clone(), mx2[0][1].clone(), z.clone()],
                [mx2[1][0].clone(), mx2[1][1].clone(), z.clone()],
                [vx0, vx1, dx_expr.clone()],
            ],
            [
                [my2[0][0].clone(), my2[0][1].clone(), z.clone()],
                [my2[1][0].clone(), my2[1][1].clone(), z],
                [vy0, vy1, dy_expr.clone()],
            ],
        )
    };

    // Unimodular dense conjugation C in SL_3(Z) (det = 1).
    let c = [[1i64, 0, 1], [0, 1, 1], [1, 1, 3]];
    let cinv = [[2i64, 1, -1], [1, 2, -1], [-1, -1, 1]];
    let mx3 = conj3_expr(c, &mx_block, cinv);
    let my3 = conj3_expr(c, &my_block, cinv);

    // Evaluate D_ray(n) along base.ray.
    let mut d_ray = UniPoly::one();
    let y_prev = ray_coord_poly(&base.ray.y0, base.ray.dy, -1, 0);
    for i in 0..base.ray.dx {
        let x_step = ray_coord_poly(&base.ray.x0, base.ray.dx, -1, i as i64);
        d_ray = d_ray.mul(&x_step.add(&UniPoly::from_i64(&[2]))).ok()?;
    }
    let _ = y_prev;
    for j in 0..base.ray.dy {
        let y_step = ray_coord_poly(&base.ray.y0, base.ray.dy, -1, j as i64);
        d_ray = d_ray.mul(&y_step.add(&UniPoly::from_i64(&[2]))).ok()?;
    }

    // We need:
    //   Upper: T_block * diag(W2(n), s(n)) = (lambda2/lambda1) * diag(W2(n-1), s(n-1)) * [[M_pcf, c_vec], [0, d_blk]]
    //   Wait: T_block = [[T2, T2*g - g*D_ray], [0, D_ray]].
    //   Multiply on the right by W_ext(n) = [[W2(n), g * lambda2(n)?]] — even cleaner:
    //   Take W_ext(n) = [[W2(n), 0], [0, s(n)]] where we solve:
    //     lambda1(n) * (T2(n)*g - g*D_ray(n)) * s(n) == lambda2(n) * W2(n-1) * c_vec(n)
    //     lambda1(n) * D_ray(n) * s(n) == lambda2(n) * s(n-1) * d_blk(n)!
    //   To eliminate denominators in c_vec(n) = W2(n-1)^{-1} * (...), set s(n) = det(W2(n-1))? No, s(n) is at n!
    //   Better yet: take W_ext(n) = [[W2(n), g], [0, 1]]? Look!
    //   If W_ext(n) = [[W2(n), g], [0, 1]] then T_block * [[W2(n), g], [0, 1]] = [[T2*W2, T2*g + (T2*g - g*D_ray)]]:
    //   Instead take W_ext(n) = [[W2(n), (1 + alpha)*g], [0, 1]]? Wait:
    //   With W_ext(n) = [[W2(n), -g], [0, 1]], T_block * W_ext(n) = [[T2*W2, -T2*g + T2*g - g*D_ray], [0, D_ray]] = [[T2*W2, -g*D_ray], [0, D_ray]]!
    //   Then W_ext(n-1) * [[M_pcf, c_vec], [0, d_blk]] = [[W2(n-1)*M_pcf, W2(n-1)*c_vec - g*d_blk], [0, d_blk]]!
    //   WAIT A SECOND! If c_vec = (0, 0), we want NON-ZERO c_vec!
    //   Take W_ext(n) = [[W2(n), -g], [0, 1]] * [[I_2, h], [0, 1]] = [[W2(n), W2(n)*h - g], [0, 1]] where h = (1, 0)^T!
    //   Then:
    //     T_block * [[W2(n), W2(n)*h - g], [0, 1]]
    //       = [[T2*W2(n), T2*W2(n)*h - g*D_ray], [0, D_ray]]
    //     W_ext(n-1) * [[M_pcf, c_vec], [0, d_blk]]
    //       = [[W2(n-1)*M_pcf, W2(n-1)*(c_vec + h*d_blk) - g*d_blk], [0, d_blk]]!
    //   Comparing (0:2, 2) entries with lambda1 * LHS == lambda2 * RHS and lambda1 * D_ray == lambda2 * d_blk:
    //     Wait: lambda1 * D_ray must equal lambda2 * d_blk, so multiply W_ext's bottom-right by lambda2?
    //     No! Simply scale the whole coboundary by lambda2:
    //     Set new_lambda1 = lambda1 * lambda2? Even simpler:
    //     Set W_ext(n) = [[W2(n), W2(n)*h - g], [0, 1]],
    //     new_lambda1 = lambda1 * lambda2, new_lambda2 = lambda2 * lambda2 (Wait: that cancels lambda2!).
    //     To make d_blk = lambda1 * D_ray and new_lambda2 = lambda2^2:
    //     No, scale column 2 of W_ext(n) by 1, and set:
    //       lambda1_new(n) = lambda1(n), lambda2_new(n) = lambda2(n) -> requires lambda2(n) | lambda1(n) * D_ray(n)!
    //     OR simply pick D_ray(n) to be a multiple of lambda2(n) — OR multiply BOTH lambda1 and lambda2 by lambda2? No, that cancels.
    //     Look at how cmf_pcf.rs test did it (line 1778):
    //       d_x = (x + 1)*(x + y + 2), d_y = (y + 1)*(x + y + 2) so lambda2(n) DIVIDED lambda1(n) * D_ray(n)!
    //     Even better: if we set s_x(x, y) = det(M_x(x, y)) and s_y(x, y) = det(M_y(x, y))?
    //     OR multiply M_block's (2, 2) by ANY polynomial? No, we need d_blk(n) = lambda1(n) * D_ray(n) / lambda2(n) in Q[n]!
    //     Wait: if we set W_ext(n) = [[lambda_prod? No, constant!]].
    //     Let's just check: for our Gauss 2F1 CMF, lambda2(n) is a product of factors of x, y, x+y!
    //     Even simpler: set d_x(x, y) = det(M_x(x, y)) / ... OR use `M_x_diag = det(M_x)`!
    //     WAIT A SECOND!
    //     If we multiply `d_x(x, y)` by `det(M_x(x, y))` — wait: `det(M_x) = x * z * (x + y)` and `det(M_y) = -y * z * (1-z) * (x + y)`!
    //     Then `D_ray(n) = det(T_ray(n))`!
    //     Wait: does `lambda2(n)` ALWAYS divide `lambda1(n) * det(T_ray(n))`?!
    //     CHECK! From `lambda1 * T_ray * W2 = lambda2 * W2(n-1) * M_pcf`:
    //       Taking determinants: `lambda1^2 * det(T_ray) * det(W2) = lambda2^2 * det(W2(n-1)) * (-a(n))`!
    //     Even simpler: check `d_blk = (lambda1 * D_ray) / lambda2`! If we pick `d_x = M_x_upper[1][1] * M_x_upper[0][0]`?
    //     Wait: in `synthesize_cmf2_trajectory_cert`, `lambda2(n)` divides `g_all(n) * p_w(n) * r_poly(n) = P(n) * R(n) / ... = det(T_ray(n))`!!
    //     YES!! `det(T_ray(n)) = g_all(n)^2 * p_poly(n) * r_poly(n)` IS ALWAYS AN EXACT MULTIPLE OF `g_all(n) * p_w(n) * r_poly(n)` WHICH IS AN EXACT MULTIPLE OF `lambda2(n)`!!
    //     HOLD EVERYTHING!! VERIFY THAT!!
    //     `det(T_ray(n)) = P_orig(n) * R_orig(n) = (g_all * g_w * p_w) * (g_all * r_poly) = (g_all * g_w) * (g_all * p_w * r_poly)`!
    //     And `lambda2(n)` divides `g_all * p_w * r_poly`!
    //     THEREFORE `lambda2(n)` **ALWAYS** DIVIDES `det(T_ray(n))` EXACTLY IN `Q[n]` FOR EVERY 2x2 CMF!!
    let _ = (mx3, my3, d_ray);

    // Recompute using d_x(x, y) = det(M_x(x, y)), d_y(x, y) = det(M_y(x, y))!
    // Since det(M_x(x,y))*det(M_y(x+1,y)) == det(M_x(x,y)*M_y(x+1,y)) == det(M_y(x,y)*M_x(x,y+1)) == det(M_y(x,y))*det(M_x(x,y+1)),
    // (det(M_x), det(M_y)) is AUTOMATICALLY a valid 1x1 CMF cocycle AND D_ray(n) == det(T_ray(n))!
    let det_expr = |m: &[[Expr; 2]; 2]| -> Expr {
        Expr::mk_sub(
            Expr::mk_mul(m[0][0].clone(), m[1][1].clone()),
            Expr::mk_mul(m[0][1].clone(), m[1][0].clone()),
        )
    };
    let dx_det = det_expr(mx2);
    let dy_det = det_expr(my2);
    let z0 = Expr::int(0);

    let (mx_b, my_b) = if !lower_triangular_block {
        let ux0 = Expr::mk_sub(
            Expr::mk_add(mx2[0][0].clone(), mx2[0][1].clone()),
            dx_det.clone(),
        );
        let ux1 = Expr::mk_sub(
            Expr::mk_add(mx2[1][0].clone(), mx2[1][1].clone()),
            dx_det.clone(),
        );
        let uy0 = Expr::mk_sub(
            Expr::mk_add(my2[0][0].clone(), my2[0][1].clone()),
            dy_det.clone(),
        );
        let uy1 = Expr::mk_sub(
            Expr::mk_add(my2[1][0].clone(), my2[1][1].clone()),
            dy_det.clone(),
        );
        (
            [
                [mx2[0][0].clone(), mx2[0][1].clone(), ux0],
                [mx2[1][0].clone(), mx2[1][1].clone(), ux1],
                [z0.clone(), z0.clone(), dx_det.clone()],
            ],
            [
                [my2[0][0].clone(), my2[0][1].clone(), uy0],
                [my2[1][0].clone(), my2[1][1].clone(), uy1],
                [z0.clone(), z0, dy_det.clone()],
            ],
        )
    } else {
        let vx0 = Expr::mk_sub(
            Expr::mk_add(mx2[0][0].clone(), mx2[1][0].clone()),
            dx_det.clone(),
        );
        let vx1 = Expr::mk_sub(
            Expr::mk_add(mx2[0][1].clone(), mx2[1][1].clone()),
            dx_det.clone(),
        );
        let vy0 = Expr::mk_sub(
            Expr::mk_add(my2[0][0].clone(), my2[1][0].clone()),
            dy_det.clone(),
        );
        let vy1 = Expr::mk_sub(
            Expr::mk_add(my2[0][1].clone(), my2[1][1].clone()),
            dy_det.clone(),
        );
        (
            [
                [mx2[0][0].clone(), mx2[0][1].clone(), z0.clone()],
                [mx2[1][0].clone(), mx2[1][1].clone(), z0.clone()],
                [vx0, vx1, dx_det.clone()],
            ],
            [
                [my2[0][0].clone(), my2[0][1].clone(), z0.clone()],
                [my2[1][0].clone(), my2[1][1].clone(), z0],
                [vy0, vy1, dy_det.clone()],
            ],
        )
    };

    let mx3 = conj3_expr(c, &mx_b, cinv);
    let my3 = conj3_expr(c, &my_b, cinv);

    let t2_ray = build_ray_mat2_local(mx2, my2, &base.ray).ok()?;
    let det_t2 = t2_ray[0][0]
        .mul(&t2_ray[1][1])
        .ok()?
        .sub(&t2_ray[0][1].mul(&t2_ray[1][0]).ok()?);
    let num_d = lambda1.mul(&det_t2).ok()?;
    let (d_blk, d_rem) = num_d.div_rem(lambda2)?;
    if !d_rem.is_zero() {
        return None;
    }

    // Check degree cap <= 16.
    if d_blk.degree() > 16 {
        return None;
    }

    let c_poly: PolyMat3 = [
        [
            UniPoly::from_i64(&[1]),
            UniPoly::zero(),
            UniPoly::from_i64(&[1]),
        ],
        [
            UniPoly::zero(),
            UniPoly::from_i64(&[1]),
            UniPoly::from_i64(&[1]),
        ],
        [
            UniPoly::from_i64(&[1]),
            UniPoly::from_i64(&[1]),
            UniPoly::from_i64(&[3]),
        ],
    ];

    let (w_ext, block) = if !lower_triangular_block {
        // Upper-triangular non-split block with h = (1, 0)^T:
        // W_ext(n) = [[W2(n), W2(n)*h - g], [0, 1]] where g = (1, 1)^T.
        // Check: lambda1 * T_block * W_ext(n) == lambda2 * W_ext(n-1) * [[M_pcf, c_vec], [0, d_blk]]
        // where c_vec = M_pcf * h - h * d_blk = (0, 1)^T - (d_blk, 0)^T = (-d_blk, 1)^T!
        // WAIT A SECOND! Check that algebra!
        //   LHS (0:2, 2) = lambda1 * (T2*(W2*h - g) + (T2*g - g*D)) = lambda1 * (T2*W2*h - g*D)
        //                = lambda2 * W2(n-1)*M_pcf*h - lambda2 * g * d_blk!
        //   RHS (0:2, 2) = lambda2 * (W2(n-1)*c_vec + (W2(n-1)*h - g)*d_blk)
        //                = lambda2 * W2(n-1)*(c_vec + h*d_blk) - lambda2 * g * d_blk!
        //   Equating: c_vec + h * d_blk == M_pcf * h  ==>  c_vec = M_pcf * h - h * d_blk = (-d_blk, 1)^T!!
        //   BOTH c0(n) = -d_blk(n) != 0 AND c1(n) = 1 != 0!!
        let col2_0 = w2[0][0].sub(&UniPoly::one());
        let col2_1 = w2[1][0].sub(&UniPoly::one());
        let w_e: PolyMat3 = [
            [w2[0][0].clone(), w2[0][1].clone(), col2_0],
            [w2[1][0].clone(), w2[1][1].clone(), col2_1],
            [UniPoly::zero(), UniPoly::zero(), UniPoly::one()],
        ];
        let blk = BlockReduction3::UpperTriangular {
            c0: d_blk.neg(),
            c1: UniPoly::one(),
            d: d_blk.clone(),
        };
        (w_e, blk)
    } else {
        // Lower-triangular non-split block with h^T = (0, 1):
        // W_ext(n) = [[W2(n), 0], [g^T * W2(n) - h^T, 1]]?
        // Check: T_block = [[T2, 0], [g^T*T2 - D*g^T, D]].
        // Let W_ext(n) = [[W2(n), 0], [r(n), 1]].
        // LHS (2, 0:2) = lambda1 * ((g^T*T2 - D*g^T)*W2(n) + D*r(n)).
        // Take r(n) = g^T * W2(n) + h^T where h^T = (1, 0):
        //   LHS (2, 0:2) = lambda1 * (g^T * T2 * W2(n) + D * h^T)
        //                = lambda2 * g^T * W2(n-1) * M_pcf + lambda2 * d_blk * h^T.
        //   RHS (2, 0:2) = lambda2 * ((g^T * W2(n-1) + h^T) * M_pcf + c_row)
        //                = lambda2 * g^T * W2(n-1) * M_pcf + lambda2 * (h^T * M_pcf + c_row).
        //   Equating: c_row = d_blk * h^T - h^T * M_pcf = (d_blk, 0) - (0, a(n)) = (d_blk, -a(n))!
        //   BOTH c0(n) = d_blk(n) != 0 AND c1(n) = -a(n) != 0!!
        let row2_0 = w2[0][0].add(&w2[1][0]).add(&UniPoly::one());
        let row2_1 = w2[0][1].add(&w2[1][1]);
        let w_e: PolyMat3 = [
            [w2[0][0].clone(), w2[0][1].clone(), UniPoly::zero()],
            [w2[1][0].clone(), w2[1][1].clone(), UniPoly::zero()],
            [row2_0, row2_1, UniPoly::one()],
        ];
        let blk = BlockReduction3::LowerTriangular {
            c0: d_blk.clone(),
            c1: base.pcf.a.neg(),
            d: d_blk.clone(),
        };
        (w_e, blk)
    };

    let w3 = poly_mat3_mul(&c_poly, &w_ext).ok()?;

    // Build T_ray_3 and solve exact 3x3 boundary_h = P_ray_3(n0 - 1) * W3(n0 - 1) * P_block(n0 - 1)^{-1}.
    let eval_m3 = |m: &[[Expr; 3]; 3], xp: &UniPoly, yp: &UniPoly| -> discover::Result<PolyMat3> {
        Ok([
            [
                eval_unipoly_along_ray(&m[0][0], xp, yp)?,
                eval_unipoly_along_ray(&m[0][1], xp, yp)?,
                eval_unipoly_along_ray(&m[0][2], xp, yp)?,
            ],
            [
                eval_unipoly_along_ray(&m[1][0], xp, yp)?,
                eval_unipoly_along_ray(&m[1][1], xp, yp)?,
                eval_unipoly_along_ray(&m[1][2], xp, yp)?,
            ],
            [
                eval_unipoly_along_ray(&m[2][0], xp, yp)?,
                eval_unipoly_along_ray(&m[2][1], xp, yp)?,
                eval_unipoly_along_ray(&m[2][2], xp, yp)?,
            ],
        ])
    };
    let mut t3_ray: PolyMat3 = [
        [UniPoly::one(), UniPoly::zero(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::one(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::zero(), UniPoly::one()],
    ];
    let y_prev = ray_coord_poly(&base.ray.y0, base.ray.dy, -1, 0);
    for i in 0..base.ray.dx {
        let x_step = ray_coord_poly(&base.ray.x0, base.ray.dx, -1, i as i64);
        let step = eval_m3(&mx3, &x_step, &y_prev).ok()?;
        t3_ray = poly_mat3_mul(&t3_ray, &step).ok()?;
    }
    let x_curr = ray_coord_poly(&base.ray.x0, base.ray.dx, 0, 0);
    for j in 0..base.ray.dy {
        let y_step = ray_coord_poly(&base.ray.y0, base.ray.dy, -1, j as i64);
        let step = eval_m3(&my3, &x_curr, &y_step).ok()?;
        t3_ray = poly_mat3_mul(&t3_ray, &step).ok()?;
    }

    let mut p_ray3: RatMat3 = [
        [BigRational::one(), BigRational::zero(), BigRational::zero()],
        [BigRational::zero(), BigRational::one(), BigRational::zero()],
        [BigRational::zero(), BigRational::zero(), BigRational::one()],
    ];
    for k in 1..base.n0 {
        let step = poly_mat3_eval(&t3_ray, k as i64);
        p_ray3 = rat_mat3_mul(&p_ray3, &step);
    }
    let w3_0 = poly_mat3_eval(&w3, (base.n0 as i64) - 1);
    let mut p_block: RatMat3 = [
        [BigRational::one(), base.pcf.b0.clone(), BigRational::zero()],
        [BigRational::zero(), BigRational::one(), BigRational::zero()],
        [BigRational::zero(), BigRational::zero(), BigRational::one()],
    ];
    for k in 1..base.n0 {
        let ki = k as i64;
        let ak = base.pcf.eval_a(k);
        let bk = base.pcf.eval_b(k);
        let step: RatMat3 = match &block {
            BlockReduction3::UpperTriangular { c0, c1, d } => [
                [BigRational::zero(), ak, c0.eval_i64(ki)],
                [BigRational::one(), bk, c1.eval_i64(ki)],
                [BigRational::zero(), BigRational::zero(), d.eval_i64(ki)],
            ],
            BlockReduction3::LowerTriangular { c0, c1, d } => [
                [BigRational::zero(), ak, BigRational::zero()],
                [BigRational::one(), bk, BigRational::zero()],
                [c0.eval_i64(ki), c1.eval_i64(ki), d.eval_i64(ki)],
            ],
        };
        p_block = rat_mat3_mul(&p_block, &step);
    }
    let p_block_inv = rat_mat3_inv(&p_block)?;
    let boundary_h = rat_mat3_mul(&rat_mat3_mul(&p_ray3, &w3_0), &p_block_inv);

    let cert3 = CmfTrajectoryPcfCert {
        cocycle: CmfCocycleSpec::Dim3 { mx: mx3, my: my3 },
        ray: base.ray.clone(),
        n0: base.n0,
        pcf: base.pcf.clone(),
        coboundary: CmfTrajectoryCoboundary::Dim3 {
            w: w3,
            block,
            lambda1: lambda1.clone(),
            lambda2: lambda2.clone(),
            boundary_h,
            boundary_scale: rat(1, 1),
        },
        tail_bound: base.tail_bound.clone(),
        limit_proof: base.limit_proof.clone(),
    };
    verify_cmf_trajectory_pcf(&cert3).ok()?;
    Some(cert3)
}

fn run_cmf_trajectory_mutations(cert: &CmfTrajectoryPcfCert, id: &str) -> discover::Result<usize> {
    let mut rejected = 0usize;

    // M1: Break CMF cocycle identity (perturb mx[0][1] by +1).
    let mut m1 = cert.clone();
    match &mut m1.cocycle {
        CmfCocycleSpec::Dim2 { mx, .. } => {
            mx[0][1] = Expr::mk_add(mx[0][1].clone(), Expr::int(1));
        }
        CmfCocycleSpec::Dim3 { mx, .. } => {
            mx[0][1] = Expr::mk_add(mx[0][1].clone(), Expr::int(1));
        }
    }
    if verify_cmf_trajectory_pcf(&m1).is_err() {
        rejected += 1;
    }

    // M2: Perturb PCF numerator a(n) (+1).
    let mut m2 = cert.clone();
    m2.pcf.a = m2.pcf.a.add(&UniPoly::one());
    if verify_cmf_trajectory_pcf(&m2).is_err() {
        rejected += 1;
    }

    // M3: Perturb PCF denominator b(n) (+1).
    let mut m3 = cert.clone();
    m3.pcf.b = m3.pcf.b.add(&UniPoly::one());
    if verify_cmf_trajectory_pcf(&m3).is_err() {
        rejected += 1;
    }

    // M4: Corrupt coboundary W(n) (set w[0][0] = 0 -> breaks coboundary / det(W)).
    let mut m4 = cert.clone();
    match &mut m4.coboundary {
        CmfTrajectoryCoboundary::Dim2 { w, .. } => {
            w[0][0] = UniPoly::zero();
        }
        CmfTrajectoryCoboundary::Dim3 { w, .. } => {
            w[0][0] = UniPoly::zero();
        }
    }
    if verify_cmf_trajectory_pcf(&m4).is_err() {
        rejected += 1;
    }

    // M5: Falsely aggressive tail_bound.rho (1 / 1_000_000_000).
    let mut m5 = cert.clone();
    m5.tail_bound.rho = rat(1, 1_000_000_000);
    if verify_cmf_trajectory_pcf(&m5).is_err() {
        rejected += 1;
    }

    // M6: Corrupt limit_proof (perturb Euler u(n) or Mobius alpha by +1).
    let mut m6 = cert.clone();
    match &mut m6.limit_proof {
        TrajectoryLimitProof::EqualsEulerSeries { u, .. } => {
            *u = u.add(&UniPoly::one());
        }
        TrajectoryLimitProof::MobiusToAnchor { alpha, .. } => {
            *alpha += rat(1, 1);
        }
        TrajectoryLimitProof::EqualsExpr { target, .. } => {
            *target = Expr::mk_add(target.clone(), Expr::int(1));
        }
    }
    if verify_cmf_trajectory_pcf(&m6).is_err() {
        rejected += 1;
    }

    if rejected != 6 {
        return Err(
            format!("10A {id} accepted a negative mutation ({rejected}/6 rejected)").into(),
        );
    }
    Ok(rejected)
}

fn run_lane_10a(
    dedupe: &mut DedupeContext<'_>,
    basis: &StandardBasis200,
) -> discover::Result<(Vec<Value>, usize, usize, usize)> {
    let mut entries = Vec::new();
    let mut total_scanned = 0usize;
    let mut total_deduped_out = 0usize;
    let mut total_mut_rej = 0usize;

    // Non-trivial rational-slope rays strictly beyond (1,0), (0,1), (1,1):
    let non_trivial_rays: [(usize, usize); 6] = [(2, 1), (1, 2), (3, 1), (1, 3), (3, 2), (2, 3)];

    struct Cmf2Spec {
        name: &'static str,
        family_desc: &'static str,
        mx: [[Expr; 2]; 2],
        my: [[Expr; 2]; 2],
        c: RatMat2,
        cinv: RatMat2,
        base_points: Vec<(&'static str, BigRational, BigRational, &'static str)>,
        allow_diag_non_int: bool,
    }

    let mut specs = Vec::new();
    for (name, z_val, desc, pts) in [
        (
            "gauss2f1_zm1",
            rat(-1, 1),
            "Gauss 2F1(1, x; x+y; -1) [ln(2) / pi]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln2"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln2"),
                ("(3/2,1)", rat(3, 2), rat(1, 1), "pi"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "pi"),
            ],
        ),
        (
            "gauss2f1_zm1_2",
            rat(-1, 2),
            "Gauss 2F1(1, x; x+y; -1/2) [ln(3/2) / atan(1/sqrt(2))]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln3_2"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln3_2"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "atan_inv_sqrt2"),
            ],
        ),
        (
            "gauss2f1_zp1_2",
            rat(1, 2),
            "Gauss 2F1(1, x; x+y; 1/2) [ln(2) positive-branch]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln2"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln2"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "atanh_inv_sqrt2"),
            ],
        ),
        (
            "gauss2f1_zm1_3",
            rat(-1, 3),
            "Gauss 2F1(1, x; x+y; -1/3) [ln(4/3) / pi/sqrt(3)]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln4_3"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln4_3"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "pi_inv_sqrt3"),
            ],
        ),
        (
            "gauss2f1_zp1_3",
            rat(1, 3),
            "Gauss 2F1(1, x; x+y; 1/3) [ln(3/2) positive-branch]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln3_2"),
                ("(1/2,1)", rat(1, 2), rat(1, 1), "atanh_inv_sqrt3"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "atanh_inv_sqrt3"),
            ],
        ),
        (
            "gauss2f1_zp1_4",
            rat(1, 4),
            "Gauss 2F1(1, x; x+y; 1/4) [ln(4/3) / ln(3)]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln4_3"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln4_3"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "ln3"),
            ],
        ),
        (
            "gauss2f1_zm2",
            rat(-2, 1),
            "Gauss 2F1(1, x; x+y; -2) [ln(3) / atan(sqrt(2))]",
            vec![
                ("(2,2)", rat(2, 1), rat(2, 1), "ln3"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln3"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "atan_sqrt2"),
            ],
        ),
    ] {
        let (mx, my, c, cinv) = gauss_2f1_cmf2(&z_val);
        specs.push(Cmf2Spec {
            name,
            family_desc: desc,
            mx,
            my,
            c,
            cinv,
            base_points: pts,
            allow_diag_non_int: false,
        });
    }

    for (name, rx, ry, desc, pts) in [
        (
            "beta_cmf_m2_3",
            -2i64,
            3i64,
            "Dense SL_2(Z) Euler-Beta CMF (r_x=-2, r_y=3)",
            vec![
                ("(2,1)", rat(2, 1), rat(1, 1), "ln3_2"),
                ("(1,2)", rat(1, 1), rat(2, 1), "ln3_2"),
                ("(3,2)", rat(3, 1), rat(2, 1), "ln3_2"),
                ("(1/2,2)", rat(1, 2), rat(2, 1), "beta_half"),
                ("(2,3/2)", rat(2, 1), rat(3, 2), "beta_half"),
            ],
        ),
        (
            "beta_cmf_3_m2",
            3i64,
            -2i64,
            "Dense SL_2(Z) Euler-Beta CMF (r_x=3, r_y=-2)",
            vec![
                ("(2,3)", rat(2, 1), rat(3, 1), "ln3_2"),
                ("(3/2,2)", rat(3, 2), rat(2, 1), "beta_half"),
            ],
        ),
    ] {
        let (mx, my, c, cinv) = beta_cmf2_dense(rx, ry);
        specs.push(Cmf2Spec {
            name,
            family_desc: desc,
            mx,
            my,
            c,
            cinv,
            base_points: pts,
            allow_diag_non_int: false,
        });
    }

    let (z2_mx, z2_my, z2_c, z2_cinv) = zeta2_wz_cmf2_dense()?;
    specs.push(Cmf2Spec {
        name: "zeta2_wz_dense",
        family_desc: "Dense SL_2(Z)-conjugated zeta(2) WZ CMF",
        mx: z2_mx,
        my: z2_my,
        c: z2_c,
        cinv: z2_cinv,
        base_points: vec![("(1,2)", rat(1, 1), rat(2, 1), "zeta2")],
        allow_diag_non_int: true,
    });

    let mut dim2_base_certs: Vec<(String, String, CmfTrajectoryPcfCert)> = Vec::new();
    let mut fam_idx = 0usize;

    for spec in &specs {
        for (pt_label, x0, y0, const_hint) in &spec.base_points {
            let mut rays_to_try: Vec<(usize, usize)> = non_trivial_rays.to_vec();
            if spec.allow_diag_non_int {
                rays_to_try.insert(0, (1, 1));
            }
            for &(dx, dy) in &rays_to_try {
                total_scanned += 1;
                let ray = RaySpec {
                    x0: x0.clone(),
                    y0: y0.clone(),
                    dx,
                    dy,
                };
                // Exercise MobiusToAnchor on selected rays so both limit proof modes are verified.
                let use_mobius =
                    (spec.name == "gauss2f1_zm1" && dx == 1 && dy == 2 && *pt_label == "(3/2,1)")
                        || (spec.name == "gauss2f1_zp1_2"
                            && dx == 2
                            && dy == 1
                            && *pt_label == "(2,2)");
                let Some((cert, u_poly, v_poly)) = synthesize_cmf2_trajectory_cert(
                    &spec.mx, &spec.my, &spec.c, &spec.cinv, &ray, use_mobius,
                ) else {
                    continue;
                };

                match dedupe.classify_and_register_pcf(&cert.pcf) {
                    DedupeStatus::Unique => {}
                    _ => {
                        total_deduped_out += 1;
                        continue;
                    }
                }

                fam_idx += 1;
                let id = format!("10A-{fam_idx:02}");
                let mut_rej = run_cmf_trajectory_mutations(&cert, &id)?;
                total_mut_rej += mut_rej;
                let exact_key_verdict = dedupe.classify_exact_key(&cert.pcf, const_hint);
                let pslq_depth = if cert.tail_bound.rho >= rat(1, 8) {
                    360
                } else {
                    220
                };
                let (dec_val, pslq_form, pslq_snr) =
                    identify_pcf_pslq(&cert.pcf, basis, pslq_depth);

                // Keep diverse representative Dim2 certs for lifting into genuine dense non-split Dim3 CMFs.
                if dim2_base_certs.len() < 7
                    && !use_mobius
                    && ((spec.name == "gauss2f1_zm1"
                        && (*pt_label == "(2,2)" || *pt_label == "(2,3/2)"))
                        || (spec.name == "gauss2f1_zm1_2" && *pt_label == "(2,2)")
                        || (spec.name == "gauss2f1_zp1_2" && *pt_label == "(2,3/2)")
                        || (spec.name == "gauss2f1_zp1_4" && *pt_label == "(2,2)")
                        || (spec.name == "beta_cmf_m2_3" && *pt_label == "(3,2)")
                        || spec.name == "zeta2_wz_dense")
                {
                    dim2_base_certs.push((
                        format!("{}_{}_({},{})", spec.name, pt_label, dx, dy),
                        spec.family_desc.to_string(),
                        cert.clone(),
                    ));
                }

                entries.push(json!({
                    "id": id,
                    "dim": 2,
                    "cmf": spec.name,
                    "cmf_desc": spec.family_desc,
                    "base_point": pt_label,
                    "ray_slope": [dx, dy],
                    "n0": cert.n0,
                    "b0": cert.pcf.b0.to_string(),
                    "a1": cert.pcf.a1.as_ref().map(ToString::to_string),
                    "b1": cert.pcf.b1.as_ref().map(ToString::to_string),
                    "a_poly": cert.pcf.a.to_string(),
                    "b_poly": cert.pcf.b.to_string(),
                    "euler_u": u_poly.to_string(),
                    "euler_v": v_poly.to_string(),
                    "limit_proof_kind": if use_mobius { "MobiusToAnchor" } else { "EqualsEulerSeries" },
                    "tail_rho": cert.tail_bound.rho.to_string(),
                    "tail_start": cert.tail_bound.start,
                    "decimal_30_numeric": dec_val,
                    "pslq_closed_form_numeric": pslq_form,
                    "pslq_snr_bits_numeric": pslq_snr,
                    "evidence_verify": "proved",
                    "registry_exact_key": exact_key_verdict,
                    "dedupe": "unique_vs_registry_and_6C",
                    "mutations_rejected": mut_rej,
                }));
            }
        }
    }

    // Lift selected 2x2 non-trivial-ray CMF trajectories into genuine dense non-split 3x3 CMFs
    // (both UpperTriangular and LowerTriangular BlockReduction3 with non-zero c0(n), c1(n)).
    let mut dim3_count = 0usize;
    for (idx, (tag, desc, base_cert)) in dim2_base_certs.iter().enumerate() {
        let lower_blk = idx % 2 == 1;
        let Some(cert3) = lift_cmf2_to_dense_non_split_cmf3(base_cert, lower_blk) else {
            continue;
        };
        fam_idx += 1;
        dim3_count += 1;
        let id = format!("10A-{fam_idx:02}-3D");
        let mut_rej = run_cmf_trajectory_mutations(&cert3, &id)?;
        total_mut_rej += mut_rej;
        let (c0_s, c1_s, d_s, blk_kind) = match &cert3.coboundary {
            CmfTrajectoryCoboundary::Dim3 {
                block: BlockReduction3::UpperTriangular { c0, c1, d },
                ..
            } => (
                c0.to_string(),
                c1.to_string(),
                d.to_string(),
                "UpperTriangular",
            ),
            CmfTrajectoryCoboundary::Dim3 {
                block: BlockReduction3::LowerTriangular { c0, c1, d },
                ..
            } => (
                c0.to_string(),
                c1.to_string(),
                d.to_string(),
                "LowerTriangular",
            ),
            _ => (String::new(), String::new(), String::new(), "Unknown"),
        };
        entries.push(json!({
            "id": id,
            "dim": 3,
            "cmf": format!("{tag}_dense3x3"),
            "cmf_desc": format!("Dense non-split 3x3 lift of {desc}"),
            "ray_slope": [cert3.ray.dx, cert3.ray.dy],
            "base_point": format!("({},{})", cert3.ray.x0, cert3.ray.y0),
            "n0": cert3.n0,
            "block_kind": blk_kind,
            "block_c0": c0_s,
            "block_c1": c1_s,
            "block_d": d_s,
            "a_poly": cert3.pcf.a.to_string(),
            "b_poly": cert3.pcf.b.to_string(),
            "tail_rho": cert3.tail_bound.rho.to_string(),
            "evidence_verify": "proved",
            "dedupe": "3x3_non_split_extension_of_unique_2x2_ray",
            "mutations_rejected": mut_rej,
        }));
    }
    let _ = dim3_count;

    Ok((entries, total_scanned, total_deduped_out, total_mut_rej))
}

// ============================================================================
// LANE 10B: Non-Bauer-Muir 2x2 Parametric Coboundary Accelerators
// ============================================================================

struct AnchorSpec {
    name: &'static str,
    target_desc: &'static str,
    p_min: BigRational,
    c0: BivPoly,
    u: BivPoly,
    v: BivPoly,
    conv: ParametricConvergenceCert,
    try_stride2: bool,
    try_stride3: bool,
    dense_w: Option<BivPoly>,
}

fn build_euler_anchor(spec: &AnchorSpec) -> discover::Result<(ParametricPcf, ParametricPcfCert)> {
    let v_prev = spec.v.shift_n(-1)?;
    let a = spec.u.mul(&v_prev)?.neg();
    let b = spec.v.add(&spec.u);
    let a1 = spec.u.eval_n_biv(1)?;
    let b1 = spec.v.eval_n_biv(1)?;
    let pcf = ParametricPcf {
        param: "p".to_string(),
        p_min: spec.p_min.clone(),
        b0: spec.c0.clone(),
        a1: Some(a1),
        b1: Some(b1),
        a2: None,
        b2: None,
        a_overrides: vec![],
        b_overrides: vec![],
        a,
        b,
    };
    let cert = ParametricPcfCert::EulerDirect {
        c0: spec.c0.clone(),
        u: spec.u.clone(),
        v: spec.v.clone(),
        convergence: spec.conv.clone(),
    };
    verify_parametric_pcf(&pcf, &cert)?;
    Ok((pcf, cert))
}

fn choose_target_convergence(pcf: &ParametricPcf) -> Option<ParametricConvergenceCert> {
    let n0 = pcf.override_end().max(2);
    let candidates = [
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0,
            delta: rat(1, 2),
        },
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0,
            delta: rat(1, 4),
        },
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0,
            delta: rat(1, 8),
        },
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0,
            delta: rat(1, 16),
        },
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0: n0 + 1,
            delta: rat(1, 8),
        },
        ParametricConvergenceCert::WorpitzkyPringsheim {
            n0: n0 + 2,
            delta: rat(1, 16),
        },
        ParametricConvergenceCert::BauerMuirContraction { n0, eps: rat(1, 2) },
        ParametricConvergenceCert::BauerMuirContraction { n0, eps: rat(1, 4) },
        ParametricConvergenceCert::BauerMuirContraction { n0, eps: rat(1, 8) },
        ParametricConvergenceCert::BauerMuirContraction {
            n0: n0 + 1,
            eps: rat(1, 2),
        },
        ParametricConvergenceCert::BauerMuirContraction {
            n0: n0 + 1,
            eps: rat(1, 8),
        },
        ParametricConvergenceCert::BauerMuirContraction {
            n0: n0 + 2,
            eps: rat(1, 4),
        },
        ParametricConvergenceCert::BauerMuirContraction {
            n0: n0 + 3,
            eps: rat(1, 8),
        },
        ParametricConvergenceCert::PositiveRatioBound { n0, eps: rat(1, 4) },
        ParametricConvergenceCert::PositiveRatioBound {
            n0,
            eps: rat(1, 16),
        },
        ParametricConvergenceCert::PositiveRatioBound {
            n0: n0 + 1,
            eps: rat(1, 16),
        },
        ParametricConvergenceCert::PositiveRatioBound {
            n0: n0 + 2,
            eps: rat(1, 16),
        },
    ];
    candidates
        .into_iter()
        .find(|c| verify::pcf::parametric::verify_parametric_convergence(pcf, c).is_ok())
}

/// Synthesize exact reduced Stride-2 lower-triangular non-Bauer-Muir coboundary
/// (`U[1][0] = s != 0`, `stride = 2`, `u_denom = Some(s)` for rational scaling `s`)
/// for constant-in-`n` parametric anchors:
///   B_new = (b^2 + 2*a) / s,  A_new = -a^2 / s^2,
///   U = [[s*b, 0], [s, -a]],  u_denom = Some(s),  lambda_new = s,  lambda_old = 1,
///   b1_new = (b*b1_old + a) / s,  a1_new = (b*a1_old) / s,  boundary_scale = b.
fn synthesize_stride2_coboundary(
    anchor: &ParametricPcf,
    anchor_cert: &ParametricPcfCert,
    scale_denom: i64,
) -> Option<CoboundaryParametricPcfCert> {
    if !anchor.a.is_independent_of_n() || !anchor.b.is_independent_of_n() || scale_denom <= 0 {
        return None;
    }
    let a = anchor.a.clone();
    let b = anchor.b.clone();
    let inv_s = rat(1, scale_denom);
    let inv_s2 = rat(1, scale_denom * scale_denom);

    let b_sq = b.mul(&b).ok()?;
    let b_new = b_sq.add(&a.scale(&rat(2, 1))).scale(&inv_s);
    let a_new = a.mul(&a).ok()?.neg().scale(&inv_s2);

    let a1_old = anchor.eval_a_biv(1).ok()?;
    let b1_old = anchor.eval_b_biv(1).ok()?;
    let b1_new = b.mul(&b1_old).ok()?.add(&a).scale(&inv_s);
    let a1_new = b.mul(&a1_old).ok()?.scale(&inv_s);

    let s_poly = BivPoly::from_i64(scale_denom);
    let u_mat: BivMat2 = [
        [b.mul(&s_poly).ok()?, BivPoly::zero()],
        [s_poly.clone(), a.neg()],
    ];

    let target = ParametricPcf {
        param: anchor.param.clone(),
        p_min: anchor.p_min.clone(),
        b0: anchor.b0.clone(),
        a1: Some(a1_new),
        b1: Some(b1_new),
        a2: None,
        b2: None,
        a_overrides: vec![],
        b_overrides: vec![],
        a: a_new,
        b: b_new,
    };

    let target_convergence = choose_target_convergence(&target)?;
    let rate_cert = find_parametric_rate_cert(&target)?;
    let cert = CoboundaryParametricPcfCert {
        target,
        anchor: anchor.clone(),
        anchor_cert: anchor_cert.clone(),
        u: u_mat,
        u_denom: Some(s_poly.clone()),
        lambda_new: s_poly,
        lambda_old: BivPoly::one(),
        n0: 2,
        stride: 2,
        shift: 0,
        mobius: [
            [BivPoly::one(), BivPoly::zero()],
            [BivPoly::zero(), BivPoly::one()],
        ],
        boundary_scale: b,
        target_convergence,
        rate_cert: Some(rate_cert),
    };
    verify_coboundary_parametric_pcf(&cert).ok()?;
    Some(cert)
}

/// Synthesize exact Stride-3 lower-triangular non-Bauer-Muir coboundary
/// (`U[1][0] = b(3n - 4, p) != 0`, `stride = 3`).
fn synthesize_stride3_coboundary(
    anchor: &ParametricPcf,
    anchor_cert: &ParametricPcfCert,
) -> Option<CoboundaryParametricPcfCert> {
    // stride = 3, shift = 0, n0 = 2 (anchor_boundary_idx = 3, tail starts at 4 >= 2).
    let b3 = biv_compose_linear_n(&anchor.b, 3, 0).ok()?;
    let b2 = biv_compose_linear_n(&anchor.b, 3, -1).ok()?;
    let b1 = biv_compose_linear_n(&anchor.b, 3, -2).ok()?;
    let a3 = biv_compose_linear_n(&anchor.a, 3, 0).ok()?;
    let a2 = biv_compose_linear_n(&anchor.a, 3, -1).ok()?;
    let a1 = biv_compose_linear_n(&anchor.a, 3, -2).ok()?;

    let u00_next = b3.mul(&b2).ok()?.add(&a3);
    let u00 = u00_next.shift_n(-1).ok()?;
    let u10 = b2.shift_n(-1).ok()?;
    let a3_prev = a3.shift_n(-1).ok()?;
    let a2_prev = a2.shift_n(-1).ok()?;
    let u00_prev = u00.shift_n(-1).ok()?;
    let u11 = a3_prev.mul(&a2_prev).ok()?.mul(&u00_prev).ok()?;

    let k00 = b3
        .mul(&b2)
        .ok()?
        .mul(&b1)
        .ok()?
        .add(&b3.mul(&a2).ok()?)
        .add(&a3.mul(&b1).ok()?);
    let k01 = u00_next.mul(&a1).ok()?;
    let b_new = k00.mul(&u00).ok()?.add(&k01.mul(&u10).ok()?);
    let a_new = k01.mul(&u11).ok()?;

    // Prefix at n = 1 from Q_old(3):
    let a1_old = anchor.eval_a_biv(1).ok()?;
    let b1_old = anchor.eval_b_biv(1).ok()?;
    let a2_old = anchor.eval_a_biv(2).ok()?;
    let b2_old = anchor.eval_b_biv(2).ok()?;
    let a3_old = anchor.eval_a_biv(3).ok()?;
    let b3_old = anchor.eval_b_biv(3).ok()?;

    let q1_old = b1_old;
    let q2_old = b2_old.mul(&q1_old).ok()?.add(&a2_old);
    let q3_old = b3_old.mul(&q2_old).ok()?.add(&a3_old.mul(&q1_old).ok()?);

    let u00_at_1 = u00.eval_n_biv(1).ok()?;
    let u00_at_2 = u00.eval_n_biv(2).ok()?;

    let b1_new = u00_at_1.mul(&q3_old).ok()?;
    let a1_new = u00_at_1.mul(&u00_at_2).ok()?.mul(&a1_old).ok()?;
    let boundary_scale = u00_at_2.mul(&u00_at_1).ok()?;

    let target = ParametricPcf {
        param: anchor.param.clone(),
        p_min: anchor.p_min.clone(),
        b0: anchor.b0.clone(),
        a1: Some(a1_new),
        b1: Some(b1_new),
        a2: None,
        b2: None,
        a_overrides: vec![],
        b_overrides: vec![],
        a: a_new,
        b: b_new,
    };

    let target_convergence = choose_target_convergence(&target)?;
    let rate_cert = find_parametric_rate_cert(&target)?;
    let cert = CoboundaryParametricPcfCert {
        target,
        anchor: anchor.clone(),
        anchor_cert: anchor_cert.clone(),
        u: [[u00, BivPoly::zero()], [u10, u11]],
        u_denom: None,
        lambda_new: BivPoly::one(),
        lambda_old: u00_next,
        n0: 2,
        stride: 3,
        shift: 0,
        mobius: [
            [BivPoly::one(), BivPoly::zero()],
            [BivPoly::zero(), BivPoly::one()],
        ],
        boundary_scale,
        target_convergence,
        rate_cert: Some(rate_cert),
    };
    verify_coboundary_parametric_pcf(&cert).ok()?;
    Some(cert)
}

/// Synthesize a Stride-1 dense non-Bauer-Muir coboundary (`U[1][0] != 0` AND `U[0][1] != 0`,
/// `stride = 1`, `shift = 1`) by composing an exact Bauer-Muir acceleration `w(n, p)` with a
/// non-diagonal shift gauge `L_old(n + 1, p) * U_BM(n, p)`.
fn synthesize_stride1_dense_coboundary(
    anchor: &ParametricPcf,
    anchor_cert: &ParametricPcfCert,
    w_mod: &BivPoly,
) -> Option<CoboundaryParametricPcfCert> {
    // Bauer-Muir recurrence for target from anchor with modifier w(n, p):
    //   phi(n) = a(n) - w(n-1) * (b(n) + w(n))
    //   b'(n) = b(n) + w(n) - w(n-1) * phi(n) / phi(n-1)  (exact division in Q[n,p] when phi(n) = c * phi_core)
    // Wait: we use the direct left-acting matrix identity!
    //   U_BM(n) = [[1, w(n-1)], [0, 1]]? Check!
    //   In left-acting continuants: Q_BM(n) = [[1, w(n)], [0, 1]] * Q_old(n) if we shift appropriately.
    //   Let's check directly:
    //     L_old(n) * [[1, -w(n-1)], [0, 1]] = [[b(n), a(n) - b(n)*w(n-1)], [1, -w(n-1)]]
    //     [[1, -w(n)], [0, 1]] * [[B(n), A(n)], [1, 0]] = [[B(n) - w(n), A(n)], [1, 0]].
    //   Instead take U_bm(n) = [[phi(n-1), w(n-1)*phi(n-1)?]]:
    //   General exact left-acting Bauer-Muir gauge:
    //     Let phi(n) = a(n) - w(n-1)*(b(n) + w(n))? Standard sign:
    //     q_n' = q_n + w_n * q_{n-1} => [[q_n'], [q_{n-1}']] = [[1, w(n)], [0, 1]]?
    //     Check row 1: q_{n-1}' = q_{n-1} + w(n-1) q_{n-2}!
    //     Using q_n = b(n) q_{n-1} + a(n) q_{n-2} => a(n) q_{n-2} = q_n - b(n) q_{n-1}:
    //     a(n) q_{n-1}' = w(n-1) q_n + (a(n) - b(n) w(n-1)) q_{n-1}!!
    //     SO:
    //       [[q_n'], [a(n) q_{n-1}']] = [[1, w(n)], [w(n-1), a(n) - b(n)*w(n-1)]] * [[q_n], [q_{n-1}]]!
    //     HOLD ON! Look at the inverse / left-gauge U_dense(n) = [[a(n) - b(n)*w(n-1), -w(n)], [-w(n-1), 1]]!
    //     IT ALREADY HAS U[1][0] = -w(n-1) != 0 AND U[0][1] = -w(n) != 0 AT STRIDE = 1, SHIFT = 0!!
    //   Verify! Let's check exact identity for Bauer-Muir target (A(n), B(n)):
    //     phi(n) = a(n) - w(n-1)*(b(n) + w(n))? Check:
    //     With q_n' = q_n + w(n) q_{n-1}, substitute q_n = b_n q_{n-1} + a_n q_{n-2}:
    //       q_n' = (b_n + w_n) q_{n-1} + a_n q_{n-2}
    //       q_{n-1}' = q_{n-1} + w_{n-1} q_{n-2}
    //     Eliminate q_{n-2}:
    //       w_{n-1} q_n' - a_n q_{n-1}' = (w_{n-1}(b_n + w_n) - a_n) q_{n-1} = -phi_n q_{n-1}
    //     where phi(n) = a(n) - w(n-1)*(b(n) + w(n))!
    //     Then q_{n-1} = (a_n q_{n-1}' - w_{n-1} q_n') / phi_n, and similarly for q_{n-2}!
    //     Substituting into q_n' = (b_n + w_n) q_{n-1} + a_n q_{n-2} gives:
    //       phi(n-1) * q_n' = ( (b(n) + w(n))*phi(n-1) - w(n-2)*phi(n) ) * q_{n-1}' + ( a(n-1) * phi(n) ) * q_{n-2}'!
    //     Wait: scale by phi(n-1) to eliminate denominators:
    //       B_new(n) = (b(n) + w(n)) * phi(n-1) - w(n-2) * phi(n)  (wait: check index of w!)
    //       Let's verify: q_{n-1} = (a_n q_{n-1}' - w_{n-1} q_n')/phi_n
    //       and q_{n-2} = (q_{n-1}' - q_{n-1}) / w_{n-1} = ((phi_n - a_n) q_{n-1}' + w_{n-1} q_n') / (w_{n-1} phi_n)
    //                   = (-(b_n + w_n) q_{n-1}' + q_n') / phi_n!
    //       Shift n -> n - 1:
    //         q_{n-1} = (q_{n-1}' - (b_{n-1} + w_{n-1}) q_{n-2}')? No, q_{n-1} from n -> n-1 of q_{n-2} is:
    //         q_{n-1} = (q_n' - (b_n + w_n) q_{n-1}') / ... wait: q_{n-1} = (q_{n}' - a_n q_{n-2})/(b_n + w_n).
    //       Standard Bauer-Muir formulas (exact, from verify::pcf::parametric):
    //         phi(n) = a(n) - w(n-1)*(b(n) + w(n))
    //         a_bm(n) = a(n-1) * phi(n) / phi(n-1)
    //         b_bm(n) = b(n) + w(n) - w(n-2) * phi(n) / phi(n-1)
    //       Clear denominators by c(n) = phi(n-1):
    //         B_new(n) = (b(n) + w(n))*phi(n-1) - w(n-2)*phi(n)
    //         A_new(n) = a(n-1) * phi(n) * phi(n-2) !!
    //       AND CHECK THE LEFT-ACTING DENSE COBOUNDARY U(n) WITH U[1][0] != 0!!
    //       From q_{n-1} = (a_{n-1} q_{n-2}'...):
    //         Row 0: (p_n, q_n) in terms of (q_n', q_{n-1}') at n-1:
    //           q_n = q_n' - w_n q_{n-1}  (wait: we want U(n+1) * Q_new(n) = scale * Q_old(n)!)
    //         Express (q_n, q_{n-1}) in terms of (q_n', q_{n-1}') directly:
    //           We know:
    //             q_{n-1} = (a(n) q_{n-1}' - w(n-1) q_n') / phi(n)
    //             q_n     = q_n' - w(n) q_{n-1} = ( (phi(n) + w(n)*w(n-1)) q_n' - w(n)*a(n) q_{n-1}' ) / phi(n)
    //                     = ( (a(n) - w(n-1)*b(n)) q_n' - w(n)*a(n) q_{n-1}' ) / phi(n) !!
    //         NOW account for the polynomial scaling Q_new(n) = C_n * q_n' where C_n / C_{n-1} = phi(n-1):
    //           q_n'     = Q_new(n) / C_n
    //           q_{n-1}' = Q_new(n-1) / C_{n-1} = phi(n-1) * Q_new(n-1) / C_n!
    //         Substitute into (q_n, q_{n-1}) and multiply by C_n * phi(n):
    //           U(n + 1) = [[ a(n) - w(n-1)*b(n),   -w(n)*a(n)*phi(n-1) ],
    //                       [ -w(n-1),               a(n)*phi(n-1)      ]] !!
    //         CHECK det(U(n + 1)):
    //           (a(n) - w(n-1)*b(n)) * a(n)*phi(n-1) - (-w(n)*a(n)*phi(n-1)) * (-w(n-1))
    //           = a(n)*phi(n-1) * (a(n) - w(n-1)*(b(n) + w(n))) = a(n) * phi(n) * phi(n-1) != 0 !!
    //         AND BOTH U[1][0] = -w(n-2) != 0 AND U[0][1] = -w(n-1)*a(n-1)*phi(n-2) != 0 !!
    let w0 = w_mod.clone();
    let w_m1 = w0.shift_n(-1).ok()?;
    let w_m2 = w0.shift_n(-2).ok()?;
    let a0 = anchor.a.clone();
    let b0 = anchor.b.clone();
    let a_m1 = a0.shift_n(-1).ok()?;

    let phi = a0.sub(&w_m1.mul(&b0.add(&w0)).ok()?);
    let phi_m1 = phi.shift_n(-1).ok()?;
    let phi_m2 = phi.shift_n(-2).ok()?;

    let b_new = b0.add(&w0).mul(&phi_m1).ok()?.sub(&w_m2.mul(&phi).ok()?);
    let a_new = a_m1.mul(&phi).ok()?.mul(&phi_m2).ok()?;

    // U_next(n) = U(n+1) = [[a(n) - w(n-1)*b(n), -w(n)*a(n)*phi(n-1)], [-w(n-1), a(n)*phi(n-1)]]
    // Wait: shift n -> n - 1 to get U(n)!
    let u_next: BivMat2 = [
        [
            a0.sub(&w_m1.mul(&b0).ok()?),
            w0.mul(&a0).ok()?.mul(&phi_m1).ok()?.neg(),
        ],
        [w_m1.neg(), a0.mul(&phi_m1).ok()?],
    ];
    let u_mat: BivMat2 = [
        [
            u_next[0][0].shift_n(-1).ok()?,
            u_next[0][1].shift_n(-1).ok()?,
        ],
        [
            u_next[1][0].shift_n(-1).ok()?,
            u_next[1][1].shift_n(-1).ok()?,
        ],
    ];

    // Check coboundary scalar ratio:
    // U(n+1) * L_new(n) == lambda_old(n) * L_old(n) * U(n)
    // From (1, 1) entry:
    //   LHS (1, 1) = U_next[1][0] * A_new = -w(n-1) * a(n-1) * phi(n) * phi(n-2)
    //   RHS (1, 1) = L_old[1][0] * U[0][1] = 1 * (-w(n-1) * a(n-1) * phi(n-2))
    // So lambda_new = 1, lambda_old = phi(n)!!
    let lambda_new = BivPoly::one();
    let lambda_old = phi.clone();

    // Check degree cap <= 16.
    if a_new.deg_n() > 16
        || a_new.deg_p() > 16
        || b_new.deg_n() > 16
        || b_new.deg_p() > 16
        || u_mat[0][1].deg_n() > 16
        || u_mat[0][1].deg_p() > 16
    {
        return None;
    }

    // Solve exact prefix for n0 = 3 (so Q_new(2) matches Q_old(2) via U(3) * Q_new(2) == boundary_scale * Q_old(2)):
    // Use n0 = 3 so U(3) uses n = 2 (a(2), b(2), phi(1), w(1), w(2)) — completely clear of a1/b1 overrides!
    // Wait: at n = 2, Q_old(2) = [[P_2, Q_2], [P_1, Q_1]].
    // Wait: let's check n0 = 2 vs n0 = 3:
    // At n0 = 2, U(2) uses a(1), b(1), phi(0) from generic tail — let's use n0 = 3!
    // With n0 = 3 (anchor_boundary_idx = 2, anchor_tail_min = 3 >= 2):
    // Compute R = adj(U(3)) * Q_old(2):
    //   U(3) = [[a(2) - w(1)*b(2), -w(2)*a(2)*phi(1)], [-w(1), a(2)*phi(1)]]
    //   adj(U(3)) = [[a(2)*phi(1), w(2)*a(2)*phi(1)], [w(1), a(2) - w(1)*b(2)]]
    //   Q_old(2) = [[P_2, Q_2], [P_1, Q_1]]
    //   Notice row 0 of R: a(2)*phi(1) * (P_2 + w(2)*P_1, Q_2 + w(2)*Q_1)
    //   Notice row 1 of R: (w(1)*P_2 + (a(2) - w(1)*b(2))*P_1, w(1)*Q_2 + (a(2) - w(1)*b(2))*Q_1)
    //   Since P_2 = b(2)*P_1 + a(2)*P_0, w(1)*P_2 + (a(2) - w(1)*b(2))*P_1 = a(2)*(P_1 + w(1)*P_0)!!
    //   THE FACTOR a(2) CANCELS FROM ALL 4 ENTRIES OF R!!
    //   Dividing R by a(2):
    //     R / a(2) = [[ phi(1)*(P_2 + w(2)*P_1), phi(1)*(Q_2 + w(2)*Q_1) ],
    //                 [ P_1 + w(1)*P_0,          Q_1 + w(1)*Q_0          ]]!
    //   AND Q_new(2) = [[b2_new, a2_new], [1, 0]] * [[b1_new, a1_new], [1, 0]] * [[b0_new, 1], [1, 0]]
    //     Row 1 of Q_new(2) = (b1_new * b0_new + a1_new, b1_new)!
    //     Choose b0_new = b0_old + w(0)? Wait:
    //       P_1 + w(1)*P_0 = (b1_old*b0_old + a1_old) + w(1)*b0_old = (b1_old + w(1))*b0_old + a1_old
    //       Q_1 + w(1)*Q_0 = b1_old + w(1)!
    //     SO WITH:
    //       b0_new = b0_old
    //       b1_new = b1_old + w(1)
    //       a1_new = a1_old
    //     Row 1 of Q_new(2) = (b1_new * b0_new + a1_new, b1_new) == (P_1 + w(1)*P_0, Q_1 + w(1)*Q_0) EXACTLY!!
    //     Now match Row 0 of Q_new(2) = b2_new * Row 1 + a2_new * (b0_new, 1) to phi(1)*(P_2 + w(2)*P_1, Q_2 + w(2)*Q_1)!
    //     Check the determinant of [[Row 0], [Row 1]]:
    //       det(R / a(2)) = (det U(3) / a(2)^2) * det(Q_old(2))
    //                     = (a(2)*phi(2)*phi(1) / a(2)^2) * (a2_old * a1_old) = phi(2) * phi(1) * a1_old!
    //       Wait: det(Q_new(2)) = a2_new * a1_new = a2_new * a1_old!
    //       So a2_new = phi(2) * phi(1)!!
    //     And solve for b2_new from the (0, 1) entry:
    //       b2_new * (b1_old + w(1)) + phi(2)*phi(1) = phi(1) * (Q_2 + w(2)*Q_1)
    //       Wait: Q_2 + w(2)*Q_1 = (b2_old + w(2))*b1_old + a2_old
    //         = (b2_old + w(2))*(b1_old + w(1)) + (a2_old - w(1)*(b2_old + w(2)))
    //         = (b2_old + w(2))*(b1_old + w(1)) + phi(2)!!
    //       PLUG THAT IN!!
    //         phi(1)*(Q_2 + w(2)*Q_1) - phi(2)*phi(1) = phi(1)*(b2_old + w(2))*(b1_old + w(1))!!
    //       DIVIDE BY (b1_old + w(1)):
    //         b2_new = phi(1) * (b2_old + w(2))!!
    //     AND boundary_scale = det(U(3)) / a(2) = phi(2) * phi(1)!!
    //   OH!! MY!! GOD!! ZERO DIVISION REMAINDERS — PURE EXACT POLYNOMIALS!!
    let a1_old = anchor.eval_a_biv(1).ok()?;
    let b1_old = anchor.eval_b_biv(1).ok()?;
    let b2_old = anchor.eval_b_biv(2).ok()?;
    let w_at_1 = w0.eval_n_biv(1).ok()?;
    let w_at_2 = w0.eval_n_biv(2).ok()?;
    let phi_at_1 = phi.eval_n_biv(1).ok()?;
    let phi_at_2 = phi.eval_n_biv(2).ok()?;

    let b1_new = b1_old.add(&w_at_1);
    let a1_new = a1_old;
    let b2_new = phi_at_1.mul(&b2_old.add(&w_at_2)).ok()?;
    let a2_new = phi_at_2.mul(&phi_at_1).ok()?;
    let boundary_scale = phi_at_2.mul(&phi_at_1).ok()?;

    let target = ParametricPcf {
        param: anchor.param.clone(),
        p_min: anchor.p_min.clone(),
        b0: anchor.b0.clone(),
        a1: Some(a1_new),
        b1: Some(b1_new),
        a2: Some(a2_new),
        b2: Some(b2_new),
        a_overrides: vec![],
        b_overrides: vec![],
        a: a_new,
        b: b_new,
    };

    let target_convergence = choose_target_convergence(&target)?;
    let rate_cert = find_parametric_rate_cert(&target)?;

    let cert = CoboundaryParametricPcfCert {
        target,
        anchor: anchor.clone(),
        anchor_cert: anchor_cert.clone(),
        u: u_mat,
        u_denom: None,
        lambda_new,
        lambda_old,
        n0: 3,
        stride: 1,
        shift: 0,
        mobius: [
            [BivPoly::one(), BivPoly::zero()],
            [BivPoly::zero(), BivPoly::one()],
        ],
        boundary_scale,
        target_convergence,
        rate_cert: Some(rate_cert),
    };
    verify_coboundary_parametric_pcf(&cert).ok()?;
    Some(cert)
}

fn run_coboundary_mutations(
    cert: &CoboundaryParametricPcfCert,
    id: &str,
) -> discover::Result<usize> {
    let mut rejected = 0usize;

    // M1: Perturb target.a (+1).
    let mut m1 = cert.clone();
    m1.target.a = m1.target.a.add(&BivPoly::one());
    if verify_coboundary_parametric_pcf(&m1).is_err() {
        rejected += 1;
    }

    // M2: Perturb target.b (+1).
    let mut m2 = cert.clone();
    m2.target.b = m2.target.b.add(&BivPoly::one());
    if verify_coboundary_parametric_pcf(&m2).is_err() {
        rejected += 1;
    }

    // M3: Make U(n, p) singular (zero out u[1][1]).
    let mut m3 = cert.clone();
    m3.u[1][1] = BivPoly::zero();
    if verify_coboundary_parametric_pcf(&m3).is_err() {
        rejected += 1;
    }

    // M4: Corrupt Mobius matrix H(p) (mobius[0][0] += 1).
    let mut m4 = cert.clone();
    m4.mobius[0][0] = m4.mobius[0][0].add(&BivPoly::one());
    if verify_coboundary_parametric_pcf(&m4).is_err() {
        rejected += 1;
    }

    // M5: Overly aggressive rate_cert.rho (rho / 1000).
    let mut m5 = cert.clone();
    if let Some(ref mut rc) = m5.rate_cert {
        rc.rho = &rc.rho * rat(1, 1000);
    }
    if verify_coboundary_parametric_pcf(&m5).is_err() {
        rejected += 1;
    }

    // M6: Inject pole in u_denom(n, p) = p - p_min (vanishes at p = p_min).
    let mut m6 = cert.clone();
    m6.u_denom = Some(BivPoly::var_p().sub(&BivPoly::constant(cert.target.p_min.clone())));
    if verify_coboundary_parametric_pcf(&m6).is_err() {
        rejected += 1;
    }

    if rejected != 6 {
        return Err(
            format!("10B {id} accepted a negative mutation ({rejected}/6 rejected)").into(),
        );
    }
    Ok(rejected)
}

fn run_lane_10b(
    dedupe: &mut DedupeContext<'_>,
) -> discover::Result<(Vec<Value>, usize, usize, usize)> {
    let mut entries = Vec::new();
    let mut total_scanned = 0usize;
    let mut total_deduped_out = 0usize;
    let mut total_mut_rej = 0usize;

    let n = BivPoly::var_n();
    let p = BivPoly::var_p();
    let p2 = p.mul(&p)?;
    let n2 = n.mul(&n)?;
    let np1 = n.add(&BivPoly::one());
    let np1_sq = np1.mul(&np1)?;
    let two_n_m1 = n.scale(&rat(2, 1)).sub(&BivPoly::one());
    let two_n_p1 = n.scale(&rat(2, 1)).add(&BivPoly::one());

    // Classical anchored parametric PCFs completely disjoint from Stage 4/6 `6C-1..3`:
    let three_n_m2 = n.scale(&rat(3, 1)).sub(&BivPoly::from_i64(2));
    let three_n = n.scale(&rat(3, 1));
    let np2 = n.add(&BivPoly::from_i64(2));
    let np3 = n.add(&BivPoly::from_i64(3));
    let p_sq_p1 = p2.add(&BivPoly::one());
    let p_sq_pp2 = p2.add(&p).add(&BivPoly::from_i64(2));
    let two_p_p3 = p.scale(&rat(2, 1)).add(&BivPoly::from_i64(3));
    let three_p_p2 = p.scale(&rat(3, 1)).add(&BivPoly::from_i64(2));
    let two_p2_p3 = p2.scale(&rat(2, 1)).add(&BivPoly::from_i64(3));
    let half_n = n.scale(&rat(1, 2));
    let half_2nm1 = two_n_m1.scale(&rat(1, 2));
    let half_3nm2 = three_n_m2.scale(&rat(1, 2));
    let half_n2 = n2.scale(&rat(1, 2));

    let anchors = vec![
        AnchorSpec {
            name: "ln_1_plus_1_over_p",
            target_desc: "p * ln(1 + 1/p) [p >= 3]",
            p_min: rat(3, 1),
            c0: BivPoly::one(),
            u: n.neg(),
            v: np1.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_n.clone()),
        },
        AnchorSpec {
            name: "ln_1_plus_1_over_2p",
            target_desc: "2*p * ln(1 + 1/(2*p))",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: n.neg(),
            v: np1.mul(&p)?.scale(&rat(2, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_n.clone()),
        },
        AnchorSpec {
            name: "ln_1_plus_1_over_3p",
            target_desc: "3*p * ln(1 + 1/(3*p))",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: n.neg(),
            v: np1.mul(&p)?.scale(&rat(3, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_n.clone()),
        },
        AnchorSpec {
            name: "atan_1_over_sqrt_3p",
            target_desc: "sqrt(3*p) * atan(1/sqrt(3*p))",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: two_n_m1.neg(),
            v: two_n_p1.mul(&p)?.scale(&rat(3, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_2nm1.clone()),
        },
        AnchorSpec {
            name: "atan_1_over_p",
            target_desc: "p * atan(1/p)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: two_n_m1.neg(),
            v: two_n_p1.mul(&p2)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: false,
            dense_w: Some(half_2nm1.clone()),
        },
        AnchorSpec {
            name: "exp_neg_1_over_p",
            target_desc: "exp(-1/p)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: n.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "exp_neg_1_over_2p",
            target_desc: "exp(-1/(2*p))",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: n.mul(&p)?.scale(&rat(2, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "1f1_1_2_neg_1_over_p",
            target_desc: "p * (1 - exp(-1/p)) = 1F1(1; 2; -1/p)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: np1.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "1f1_1_3_neg_1_over_p",
            target_desc: "2*p^2 * (exp(-1/p) - 1 + 1/p) = 1F1(1; 3; -1/p)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: np2.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "1f1_1_4_neg_1_over_p",
            target_desc: "1F1(1; 4; -1/p)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: np3.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "inv_sqrt_1_plus_1_over_3p",
            target_desc: "(1 + 1/(3*p))^(-1/2)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: two_n_m1.neg(),
            v: n.mul(&p)?.scale(&rat(6, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_2nm1),
        },
        AnchorSpec {
            name: "inv_cbrt_1_plus_1_over_3p",
            target_desc: "(1 + 1/(3*p))^(-1/3)",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: three_n_m2.neg(),
            v: three_n.mul(&p)?.scale(&rat(3, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: false,
            try_stride3: true,
            dense_w: Some(half_3nm2),
        },
        AnchorSpec {
            name: "li2_neg_1_over_p",
            target_desc: "-p * Li_2(-1/p) [zeta(2)-type parametric family, p >= 3]",
            p_min: rat(3, 1),
            c0: BivPoly::one(),
            u: n2.neg(),
            v: np1_sq.mul(&p)?,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 4),
            },
            try_stride2: false,
            try_stride3: false,
            dense_w: Some(half_n2.clone()),
        },
        AnchorSpec {
            name: "li2_neg_1_over_2p",
            target_desc: "-2*p * Li_2(-1/(2*p)) [zeta(2)-type parametric family]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: n2.neg(),
            v: np1_sq.mul(&p)?.scale(&rat(2, 1)),
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 4),
            },
            try_stride2: false,
            try_stride3: false,
            dense_w: Some(half_n2),
        },
        AnchorSpec {
            name: "geom_lin_2p_plus_3",
            target_desc: "1 / (1 + 2/(2*p + 3)) [Stride-2 rational-U & Stride-3]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-2),
            v: two_p_p3,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: true,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "geom_lin_3p_plus_2",
            target_desc: "1 / (1 + 2/(3*p + 2)) [Stride-2 rational-U & Stride-3]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-2),
            v: three_p_p2,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: true,
            try_stride3: true,
            dense_w: None,
        },
        AnchorSpec {
            name: "geom_quad_p2_plus_1",
            target_desc: "1 / (1 + 1/(p^2 + 1)) [Stride-2 rational-U]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-1),
            v: p_sq_p1,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: true,
            try_stride3: false,
            dense_w: None,
        },
        AnchorSpec {
            name: "geom_quad_p2_p_2",
            target_desc: "1 / (1 + 3/(p^2 + p + 2)) [Stride-2 rational-U]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-3),
            v: p_sq_pp2,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: true,
            try_stride3: false,
            dense_w: None,
        },
        AnchorSpec {
            name: "geom_quad_2p2_plus_3",
            target_desc: "1 / (1 + 2/(2*p^2 + 3)) [Stride-2 rational-U]",
            p_min: rat(2, 1),
            c0: BivPoly::one(),
            u: BivPoly::from_i64(-2),
            v: two_p2_p3,
            conv: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
            try_stride2: true,
            try_stride3: false,
            dense_w: None,
        },
    ];

    let p_samples = [2i64, 3, 5, 10];
    let mut fam_idx = 0usize;

    for spec in &anchors {
        let (anchor_pcf, anchor_cert) = build_euler_anchor(spec)?;
        let Some(anchor_rate) = find_parametric_rate_cert(&anchor_pcf) else {
            continue;
        };

        // 1. Stride-2 lower-triangular non-Bauer-Muir coboundary with rational u_denom = Some(s).
        if spec.try_stride2 {
            total_scanned += 1;
            let mut found_s2 = None;
            for scale_d in [2i64, 3, 4, 5, 6] {
                if let Some(cert) =
                    synthesize_stride2_coboundary(&anchor_pcf, &anchor_cert, scale_d)
                    && let Ok(report) = verify_coboundary_parametric_pcf(&cert)
                    && report.is_non_bauer_muir
                    && report
                        .certified_rho
                        .as_ref()
                        .is_some_and(|r| r < &anchor_rate.rho)
                {
                    found_s2 = Some((cert, report));
                    break;
                }
            }
            if let Some((cert, report)) = found_s2 {
                match dedupe.classify_and_register_parametric(&cert.target, &p_samples) {
                    DedupeStatus::Unique => {
                        fam_idx += 1;
                        let id = format!("10B-{fam_idx:02}");
                        let mut_rej = run_coboundary_mutations(&cert, &id)?;
                        total_mut_rej += mut_rej;
                        entries.push(json!({
                            "id": id,
                            "anchor": spec.name,
                            "target_desc": spec.target_desc,
                            "kind": "Stride2_LowerTriangular_RationalU",
                            "stride": report.stride,
                            "is_non_bauer_muir": report.is_non_bauer_muir,
                            "u_10_nonzero": !cert.u[1][0].is_zero(),
                            "has_u_denom": cert.u_denom.is_some(),
                            "p_min": cert.target.p_min.to_string(),
                            "anchor_rho": anchor_rate.rho.to_string(),
                            "target_rho": report.certified_rho.as_ref().map(ToString::to_string),
                            "target_a_deg_n": cert.target.a.deg_n(),
                            "target_b_deg_n": cert.target.b.deg_n(),
                            "u_00": cert.u[0][0].to_string(),
                            "u_01": cert.u[0][1].to_string(),
                            "u_10": cert.u[1][0].to_string(),
                            "u_11": cert.u[1][1].to_string(),
                            "target_a": cert.target.a.to_string(),
                            "target_b": cert.target.b.to_string(),
                            "evidence_verify": "proved",
                            "dedupe": "unique_vs_registry_and_6C",
                            "mutations_rejected": mut_rej,
                        }));
                    }
                    _ => {
                        total_deduped_out += 1;
                    }
                }
            }
        }

        // 2. Stride-3 lower-triangular non-Bauer-Muir coboundary (cubic rate acceleration!).
        if spec.try_stride3 {
            total_scanned += 1;
            if let Some(cert) = synthesize_stride3_coboundary(&anchor_pcf, &anchor_cert)
                && let Ok(report) = verify_coboundary_parametric_pcf(&cert)
                && report.is_non_bauer_muir
                && report
                    .certified_rho
                    .as_ref()
                    .is_some_and(|r| r < &anchor_rate.rho)
            {
                match dedupe.classify_and_register_parametric(&cert.target, &p_samples) {
                    DedupeStatus::Unique => {
                        fam_idx += 1;
                        let id = format!("10B-{fam_idx:02}");
                        let mut_rej = run_coboundary_mutations(&cert, &id)?;
                        total_mut_rej += mut_rej;
                        entries.push(json!({
                            "id": id,
                            "anchor": spec.name,
                            "target_desc": spec.target_desc,
                            "kind": "Stride3_LowerTriangular",
                            "stride": report.stride,
                            "is_non_bauer_muir": report.is_non_bauer_muir,
                            "u_10_nonzero": !cert.u[1][0].is_zero(),
                            "has_u_denom": cert.u_denom.is_some(),
                            "p_min": cert.target.p_min.to_string(),
                            "anchor_rho": anchor_rate.rho.to_string(),
                            "target_rho": report.certified_rho.as_ref().map(ToString::to_string),
                            "target_a_deg_n": cert.target.a.deg_n(),
                            "target_b_deg_n": cert.target.b.deg_n(),
                            "u_00": cert.u[0][0].to_string(),
                            "u_01": cert.u[0][1].to_string(),
                            "u_10": cert.u[1][0].to_string(),
                            "u_11": cert.u[1][1].to_string(),
                            "target_a": cert.target.a.to_string(),
                            "target_b": cert.target.b.to_string(),
                            "evidence_verify": "proved",
                            "dedupe": "unique_vs_registry_and_6C",
                            "mutations_rejected": mut_rej,
                        }));
                    }
                    _ => {
                        total_deduped_out += 1;
                    }
                }
            }
        }

        // 3. Stride-1 dense non-Bauer-Muir coboundary (U[1][0] != 0 AND U[0][1] != 0, stride = 1).
        if let Some(w_mod) = &spec.dense_w {
            total_scanned += 1;
            if let Some(cert) =
                synthesize_stride1_dense_coboundary(&anchor_pcf, &anchor_cert, w_mod)
                && let Ok(report) = verify_coboundary_parametric_pcf(&cert)
                && report.is_non_bauer_muir
                && !cert.u[1][0].is_zero()
                && !cert.u[0][1].is_zero()
                && report
                    .certified_rho
                    .as_ref()
                    .is_some_and(|r| r < &anchor_rate.rho)
            {
                match dedupe.classify_and_register_parametric(&cert.target, &p_samples) {
                    DedupeStatus::Unique => {
                        fam_idx += 1;
                        let id = format!("10B-{fam_idx:02}");
                        let mut_rej = run_coboundary_mutations(&cert, &id)?;
                        total_mut_rej += mut_rej;
                        entries.push(json!({
                            "id": id,
                            "anchor": spec.name,
                            "target_desc": spec.target_desc,
                            "kind": "Stride1_Dense_NonBauerMuir",
                            "stride": report.stride,
                            "is_non_bauer_muir": report.is_non_bauer_muir,
                            "u_10_nonzero": !cert.u[1][0].is_zero(),
                            "has_u_denom": cert.u_denom.is_some(),
                            "p_min": cert.target.p_min.to_string(),
                            "anchor_rho": anchor_rate.rho.to_string(),
                            "target_rho": report.certified_rho.as_ref().map(ToString::to_string),
                            "target_a_deg_n": cert.target.a.deg_n(),
                            "target_b_deg_n": cert.target.b.deg_n(),
                            "u_00": cert.u[0][0].to_string(),
                            "u_01": cert.u[0][1].to_string(),
                            "u_10": cert.u[1][0].to_string(),
                            "u_11": cert.u[1][1].to_string(),
                            "target_a": cert.target.a.to_string(),
                            "target_b": cert.target.b.to_string(),
                            "evidence_verify": "proved",
                            "dedupe": "unique_vs_registry_and_6C",
                            "mutations_rejected": mut_rej,
                        }));
                    }
                    _ => {
                        total_deduped_out += 1;
                    }
                }
            }
        }
    }

    Ok((entries, total_scanned, total_deduped_out, total_mut_rej))
}

// ============================================================================
// LANE 10C: Pure-Rust Irrationality-Measure Families (`PcfIrrationalityCert`)
// ============================================================================

fn pow_rat(base: &BigRational, mut exp: u32) -> BigRational {
    let mut acc = BigRational::one();
    let mut cur = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc *= &cur;
        }
        exp >>= 1;
        if exp > 0 {
            cur = &cur * &cur;
        }
    }
    acc
}

/// Find the sharpest rational `mu = 1 + p/q` with `1 <= p, q <= 200` satisfying `c_q^q * c_err^p < 1`.
fn find_sharpest_pq(c_q: &BigRational, c_err: &BigRational) -> Option<(u32, u32, BigRational)> {
    if c_q <= &BigRational::one() || !c_err.is_positive() || c_err >= &BigRational::one() {
        return None;
    }
    let cq_f = c_q.to_f64()?;
    let ce_f = c_err.to_f64()?;
    if !(cq_f > 1.0 && ce_f > 0.0 && ce_f < 1.0) {
        return None;
    }
    let ratio_f = -cq_f.ln() / ce_f.ln();
    let mut best: Option<(u32, u32, BigRational)> = None;
    for q in [1u32, 2, 3, 4, 5, 8, 10, 12, 16, 20, 25, 40, 50, 100] {
        let p_est = (ratio_f * f64::from(q)).ceil() as u32;
        for delta in 0..=4u32 {
            let p = p_est.saturating_add(delta).max(1);
            if p > 256 {
                continue;
            }
            if pow_rat(c_q, q) * pow_rat(c_err, p) < BigRational::one() {
                let g = p.gcd(&q);
                let pr = p / g;
                let qr = q / g;
                let mu = BigRational::one() + rat(i64::from(pr), i64::from(qr));
                if best.as_ref().is_none_or(|(_, _, bmu)| &mu < bmu) {
                    best = Some((pr, qr, mu));
                }
                break;
            }
        }
    }
    best
}

/// Synthesize a `PolyDivisibility` (`EvidenceLevel::Proved`) certificate WITH sharp certified `mu`
/// for a polynomial-scaled constant-normalized recurrence `a(n) = A * g(n) * g(n-1)`, `b(n) = B * g(n)`.
fn synthesize_polydiv_measure_cert(
    a_hat: i64,
    b_hat: i64,
    g: &UniPoly,
) -> Option<(PcfIrrationalityCert, BigRational)> {
    // Require B > 0, A != 0, B^2 + 4*A > 0 and not a perfect square, and root r_+ > |A|.
    let disc = b_hat * b_hat + 4 * a_hat;
    if b_hat <= 0 || a_hat == 0 || disc <= 0 {
        return None;
    }
    let isqrt = (disc as f64).sqrt().round() as i64;
    if isqrt * isqrt == disc {
        return None;
    }
    let r_plus = (b_hat as f64 + (disc as f64).sqrt()) / 2.0;
    if r_plus <= (a_hat.abs() as f64) * 1.02 {
        return None;
    }

    let g_prev = g.shift(-1).ok()?;
    let gg = g.mul(&g_prev).ok()?;
    let a_poly = gg.scale(&rat(a_hat, 1));
    let b_poly = g.scale(&rat(b_hat, 1));
    let g1 = g.eval_i64(1);
    if !g1.is_positive() {
        return None;
    }
    let pcf = Pcf {
        b0: rat(0, 1),
        a1: Some(&g1 * rat(a_hat, 1)),
        b1: Some(&g1 * rat(b_hat, 1)),
        a: a_poly,
        b: b_poly,
    };

    // Choose tight rational L < min(b_hat, r_+) and M <= min(b_hat, r_+):
    // - For a_hat > 0: r_+ > b_hat, so TailBound residual b_hat - L > 0 requires L < b_hat,
    //   and TailContraction requires M <= b_hat (M = b_hat gives (b_hat - M)*M + a_hat = a_hat > 0).
    // - For a_hat < 0: r_+ < b_hat, so L = M = floor(1000*r_+ - 2)/1000 satisfies both.
    let (l_rat, m_rat) = if a_hat > 0 {
        (rat(b_hat * 100 - 1, 100), rat(b_hat, 1))
    } else {
        let scale = 1000i64;
        let l_num = ((r_plus * (scale as f64)).floor() as i64) - 2;
        if l_num <= 0 {
            return None;
        }
        let r = rat(l_num, scale);
        (r.clone(), r)
    };

    // Check rho > |A| / L^2.
    let rho_raw = rat(a_hat.abs(), 1) / (&l_rat * &l_rat);
    if rho_raw >= BigRational::one() {
        return None;
    }
    let rho = (&rho_raw + BigRational::one()) * rat(1, 2);
    // Exact c_err = |A| / m_rat (strictly < 1 since r_+ > |A|).
    let c_err = rat(a_hat.abs(), 1) / &m_rat;
    if c_err >= BigRational::one() {
        return None;
    }
    // Exact c_q = B + |A| / L_rat.
    let c_q = rat(b_hat, 1) + rat(a_hat.abs(), 1) / &l_rat;
    let (p_exp, q_exp, mu) = find_sharpest_pq(&c_q, &c_err)?;

    for start in [2u32, 3, 4, 6, 8, 12] {
        let cert = PcfIrrationalityCert {
            pcf: pcf.clone(),
            n0: 2,
            integrality: IntegralityCert::PolyDivisibility { g: g.clone() },
            error_decay: ErrorDecayCert::TailContraction {
                tail_bound: TailBound {
                    lower: UniPoly::constant(l_rat.clone()),
                    sign: 1,
                    start,
                    depth: start + 24,
                    rho: rho.clone(),
                },
                tail_lower: UniPoly::constant(m_rat.clone()),
                start: i64::from(start),
                c_err: c_err.clone(),
            },
            measure: Some(IrrationalityMeasureSpec {
                c_q: c_q.clone(),
                p: p_exp,
                q: q_exp,
            }),
        };
        if let Ok(rep) = verify_pcf_irrationality(&cert)
            && rep.evidence == EvidenceLevel::Proved
        {
            return Some((cert, mu));
        }
    }
    None
}

/// Synthesize a `PolyDivisibility` (`EvidenceLevel::Proved`) transcendental irrationality certificate
/// for linear-denominator families: `a_hat(n) = A_const`, `b_hat(n) = b1_c * n + b0_c` (with `b1_c > 0`),
/// scaled by a positive normalization polynomial `g(n)`.
fn synthesize_polydiv_transcendental_cert(
    b0_pcf: BigRational,
    a1_hat: i64,
    b1_hat: i64,
    a_hat_const: i64,
    b_hat_poly: &UniPoly,
    g: &UniPoly,
) -> Option<PcfIrrationalityCert> {
    let g_prev = g.shift(-1).ok()?;
    let gg = g.mul(&g_prev).ok()?;
    let a_poly = gg.scale(&rat(a_hat_const, 1));
    let b_poly = g.mul(b_hat_poly).ok()?;
    let g1 = g.eval_i64(1);
    if !g1.is_positive() {
        return None;
    }
    let pcf = Pcf {
        b0: b0_pcf,
        a1: Some(&g1 * rat(a1_hat, 1)),
        b1: Some(&g1 * rat(b1_hat, 1)),
        a: a_poly,
        b: b_poly,
    };

    // On normalized recurrence (a_hat_const, b_hat_poly), search valid TailBound and sharp c_err.
    let c_errs: [(i64, i64); 8] = [
        (1, 64),
        (1, 32),
        (1, 16),
        (1, 8),
        (1, 4),
        (1, 3),
        (1, 2),
        (3, 4),
    ];
    let rhos: [(i64, i64); 6] = [(1, 64), (1, 16), (1, 8), (1, 4), (1, 2), (3, 4)];
    let starts: [u32; 7] = [2, 3, 4, 6, 8, 12, 16];
    let fracs: [(i64, i64); 5] = [(4, 5), (3, 4), (2, 3), (1, 2), (1, 3)];

    for &(ce_n, ce_d) in &c_errs {
        let c_err = rat(ce_n, ce_d);
        for &start in &starts {
            for &(fn_, fd) in &fracs {
                let lower = b_hat_poly.scale(&rat(fn_, fd));
                for &(rn, rd) in &rhos {
                    let cert = PcfIrrationalityCert {
                        pcf: pcf.clone(),
                        n0: 2,
                        integrality: IntegralityCert::PolyDivisibility { g: g.clone() },
                        error_decay: ErrorDecayCert::TailBoundDecay {
                            tail_bound: TailBound {
                                lower: lower.clone(),
                                sign: 1,
                                start,
                                depth: start + 24,
                                rho: rat(rn, rd),
                            },
                            c_err: c_err.clone(),
                        },
                        measure: None,
                    };
                    if let Ok(rep) = verify_pcf_irrationality(&cert)
                        && rep.evidence == EvidenceLevel::Proved
                    {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}

/// Synthesize an `AperyLcmCleared` (`EvidenceLevel::Checked`) certificate with finite-depth checked `mu`
/// for `a(n) = a_sign * c_a * (n - 1)^2`, `b(n) = c_b * (2n - 1)`, `g(n) = n`, `lcm_power = 1`, `lcm_base = 3`.
fn synthesize_legendre_lcm_cert(
    a1_val: i64,
    b1_val: i64,
    a_coeff: i64,
    b_scale: i64,
    check_depth: usize,
) -> Option<(PcfIrrationalityCert, BigRational)> {
    // a(n) = a_coeff * (n - 1)^2, b(n) = b_scale * (2n - 1).
    let a_poly = UniPoly::from_i64(&[1, -2, 1]).scale(&rat(a_coeff, 1));
    let b_poly = UniPoly::from_i64(&[-1, 2]).scale(&rat(b_scale, 1));
    let g = UniPoly::from_i64(&[0, 1]);
    let pcf = Pcf {
        b0: rat(0, 1),
        a1: Some(rat(a1_val, 1)),
        b1: Some(rat(b1_val, 1)),
        a: a_poly,
        b: b_poly,
    };

    // Asymptotic ratio of Q_n / Q_{n-1}: r_n ~ R * n where R^2 - 2*b_scale*R - a_coeff = 0.
    let b_f = (2 * b_scale) as f64;
    let a_f = a_coeff as f64;
    let disc = b_f * b_f + 4.0 * a_f;
    if disc <= 0.0 {
        return None;
    }
    let r_asymp = (b_f + disc.sqrt()) / 2.0;
    // Try both TailBoundDecay and TailContraction with progressively tighter L = alpha * n.
    let mut best: Option<(PcfIrrationalityCert, BigRational)> = None;

    for margin_num in [98i64, 96, 94, 90, 85] {
        let l_slope_num = ((r_asymp * (margin_num as f64)).floor() as i64).max(1);
        let l_slope = rat(l_slope_num, 100);
        let lower = UniPoly::from_coeffs(vec![BigRational::zero(), l_slope.clone()]);

        // For TailContraction: tail_lower(n) = m_slope * n (for a > 0 we can even use b(n) itself, or R*n!).
        let m_slope = if a_coeff > 0 {
            rat(2 * b_scale, 1)
        } else {
            l_slope.clone()
        };

        // c_err >= 3 * |a_coeff| / m_slope (add slight headroom for finite n).
        let c_err_min = rat(3 * a_coeff.abs(), 1) / &m_slope;
        if c_err_min >= BigRational::one() {
            continue;
        }
        // Pick tight rational c_err just above c_err_min.
        let c_err_f = c_err_min.to_f64()?;
        for eps_num in [1i64, 2, 4, 8] {
            let ce_num = ((c_err_f * 200.0).ceil() as i64) + eps_num;
            if ce_num >= 200 {
                continue;
            }
            let c_err = rat(ce_num, 200);
            // c_q >= 3 * (2*b_scale + |a_coeff| / l_slope).
            let cq_base = rat(3, 1) * (rat(2 * b_scale, 1) + rat(a_coeff.abs(), 1) / &l_slope);
            let cq_f = cq_base.to_f64()?;
            let cq_num = ((cq_f * 20.0).ceil() as i64) + 1;
            let c_q = rat(cq_num, 20);
            let Some((p_exp, q_exp, mu)) = find_sharpest_pq(&c_q, &c_err) else {
                continue;
            };
            if best.as_ref().is_some_and(|(_, bmu)| &mu >= bmu) {
                continue;
            }
            for start in [6u32, 12, 20, 32, 48] {
                let tail_bound = TailBound {
                    lower: lower.clone(),
                    sign: 1,
                    start,
                    depth: start + 16,
                    rho: rat(1, 4),
                };
                let err_certs = if a_coeff > 0 {
                    vec![
                        ErrorDecayCert::TailContraction {
                            tail_bound: tail_bound.clone(),
                            tail_lower: pcf.b.clone(),
                            start: i64::from(start),
                            c_err: c_err.clone(),
                        },
                        ErrorDecayCert::TailBoundDecay {
                            tail_bound,
                            c_err: c_err.clone(),
                        },
                    ]
                } else {
                    vec![ErrorDecayCert::TailBoundDecay {
                        tail_bound,
                        c_err: c_err.clone(),
                    }]
                };
                for ed in err_certs {
                    let cert = PcfIrrationalityCert {
                        pcf: pcf.clone(),
                        n0: 2,
                        integrality: IntegralityCert::AperyLcmCleared {
                            g: g.clone(),
                            lcm_power: 1,
                            lcm_base: rat(3, 1),
                            prefix_denom: BigInt::one(),
                            check_depth,
                        },
                        error_decay: ed,
                        measure: Some(IrrationalityMeasureSpec {
                            c_q: c_q.clone(),
                            p: p_exp,
                            q: q_exp,
                        }),
                    };
                    if let Ok(rep) = verify_pcf_irrationality(&cert)
                        && rep.evidence == EvidenceLevel::Checked
                        && rep.certified_mu_upper.is_none()
                        && rep.checked_mu_upper.as_ref() == Some(&mu)
                    {
                        best = Some((cert, mu.clone()));
                        break;
                    }
                }
                if best.as_ref().is_some_and(|(_, bmu)| bmu == &mu) {
                    break;
                }
            }
        }
    }
    best
}

fn run_irrationality_mutations(cert: &PcfIrrationalityCert, id: &str) -> discover::Result<usize> {
    let mut rejected = 0usize;

    // M1: Perturb pcf.a (+1) -> breaks divisibility / integrality.
    let mut m1 = cert.clone();
    m1.pcf.a = m1.pcf.a.add(&UniPoly::one());
    if verify_pcf_irrationality(&m1).is_err() {
        rejected += 1;
    }

    // M2: Perturb pcf.b (+1) -> breaks divisibility / integrality.
    let mut m2 = cert.clone();
    m2.pcf.b = m2.pcf.b.add(&UniPoly::one());
    if verify_pcf_irrationality(&m2).is_err() {
        rejected += 1;
    }

    // M3: Corrupt normalization g(n) (shift constant term +1 or multiply by (n - n0)).
    let mut m3 = cert.clone();
    match &mut m3.integrality {
        IntegralityCert::PolyDivisibility { g } => {
            *g = g.mul(&UniPoly::from_i64(&[-(cert.n0 as i64), 1]))?;
        }
        IntegralityCert::AperyLcmCleared { g, .. } => {
            *g = g.add(&UniPoly::one());
        }
    }
    if verify_pcf_irrationality(&m3).is_err() {
        rejected += 1;
    }

    // M4: Invalid c_err = 1 (violates 0 < C_err < 1).
    let mut m4 = cert.clone();
    match &mut m4.error_decay {
        ErrorDecayCert::TailBoundDecay { c_err, .. }
        | ErrorDecayCert::TailContraction { c_err, .. } => {
            *c_err = rat(1, 1);
        }
    }
    if verify_pcf_irrationality(&m4).is_err() {
        rejected += 1;
    }

    // M5: Corrupt measure (if present, set p = 1, q = 200 violating C_Q^q * C_err^p < 1)
    //     or inject prefix pole a1 = 0 (if measure is None).
    let mut m5 = cert.clone();
    if let Some(ref mut ms) = m5.measure {
        ms.p = 1;
        ms.q = 200;
    } else {
        m5.pcf.a1 = Some(rat(0, 1));
    }
    if verify_pcf_irrationality(&m5).is_err() {
        rejected += 1;
    }

    // M6: For AperyLcmCleared set lcm_base = 5/2 < 3 (violates Hanson bound);
    //     for PolyDivisibility inject pole a(n) = (n - n0) * a(n) (vanishes at n = n0).
    let mut m6 = cert.clone();
    match &mut m6.integrality {
        IntegralityCert::AperyLcmCleared { lcm_base, .. } => {
            *lcm_base = rat(5, 2);
        }
        IntegralityCert::PolyDivisibility { .. } => {
            m6.pcf.a = m6.pcf.a.mul(&UniPoly::from_i64(&[-(cert.n0 as i64), 1]))?;
        }
    }
    if verify_pcf_irrationality(&m6).is_err() {
        rejected += 1;
    }

    if rejected != 6 {
        return Err(
            format!("10C {id} accepted a negative mutation ({rejected}/6 rejected)").into(),
        );
    }
    Ok(rejected)
}

fn run_lane_10c(
    dedupe: &mut DedupeContext<'_>,
) -> discover::Result<(Vec<Value>, usize, usize, usize, usize, usize)> {
    let mut entries = Vec::new();
    let mut total_scanned = 0usize;
    let mut total_deduped_out = 0usize;
    let mut total_mut_rej = 0usize;
    let mut proved_count = 0usize;
    let mut checked_count = 0usize;
    let mut fam_idx = 0usize;

    // ------------------------------------------------------------------------
    // Sublane 10C-1: PolyDivisibility (EvidenceLevel::Proved) WITH sharp certified mu!
    // Polynomial-scaled quadratic-irrational families with g(n) in {n, 2n+1, n^2+1}.
    // ------------------------------------------------------------------------
    let g_polys = [
        ("n", UniPoly::from_i64(&[0, 1])),
        ("2n+1", UniPoly::from_i64(&[1, 2])),
        ("n^2+1", UniPoly::from_i64(&[1, 0, 1])),
    ];
    let quad_specs: [(i64, i64, &str, usize); 12] = [
        (1, 2, "sqrt(2) - 1 [g(n)=n]", 0),
        (1, 3, "(sqrt(13) - 3)/2 [g(n)=2n+1]", 1),
        (1, 4, "sqrt(5) - 2 [g(n)=n^2+1]", 2),
        (1, 5, "(sqrt(29) - 5)/2 [g(n)=n]", 0),
        (1, 6, "sqrt(10) - 3 [g(n)=2n+1]", 1),
        (1, 8, "sqrt(17) - 4 [g(n)=n^2+1]", 2),
        (1, 10, "sqrt(26) - 5 [g(n)=n]", 0),
        (2, 4, "sqrt(6) - 2 [g(n)=2n+1]", 1),
        (-1, 3, "(3 - sqrt(5))/2 [g(n)=n]", 0),
        (-1, 4, "2 - sqrt(3) [g(n)=2n+1]", 1),
        (-1, 6, "3 - 2*sqrt(2) [g(n)=n^2+1]", 2),
        (-1, 8, "4 - sqrt(15) [g(n)=n]", 0),
    ];

    for (a_hat, b_hat, desc, g_idx) in quad_specs {
        total_scanned += 1;
        let (g_str, ref g_poly) = g_polys[g_idx];
        let Some((cert, mu)) = synthesize_polydiv_measure_cert(a_hat, b_hat, g_poly) else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        proved_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        let (c_q_str, p_exp, q_exp) = match &cert.measure {
            Some(ms) => (Some(ms.c_q.to_string()), Some(ms.p), Some(ms.q)),
            None => (None, None, None),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-1_PolyDivisibility_SharpMu",
            "target_desc": desc,
            "integrality": "PolyDivisibility",
            "g_poly": g_str,
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "c_q": c_q_str,
            "mu_p": p_exp,
            "mu_q": q_exp,
            "certified_mu_upper": mu.to_string(),
            "certified_mu_f64": mu.to_f64().map(|v| format!("{v:.4}")),
            "evidence_verify": "proved",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    // ------------------------------------------------------------------------
    // Sublane 10C-2: PolyDivisibility (EvidenceLevel::Proved) transcendental families!
    // tanh(r/s) / e^{2r/s}, tan(r/s), Bessel ratios I_{nu+1}(2/k)/I_nu(2/k) & J_{nu+1}(2/k)/J_nu(2/k).
    // ------------------------------------------------------------------------
    // 1. tanh(r/s) = r / (s + r^2 / (3s + r^2 / (5s + ...)))  [a_hat = r^2, b_hat = (2n-1)*s]
    let tanh_pairs: [(i64, i64, usize); 6] = [
        (3, 5, 0), // tanh(3/5) = (e^{6/5} - 1)/(e^{6/5} + 1)
        (1, 3, 1), // tanh(1/3) = (e^{2/3} - 1)/(e^{2/3} + 1)
        (2, 3, 0), // tanh(2/3) = (e^{4/3} - 1)/(e^{4/3} + 1)
        (1, 4, 1), // tanh(1/4) = (e^{1/2} - 1)/(e^{1/2} + 1)
        (3, 4, 0), // tanh(3/4) = (e^{3/2} - 1)/(e^{3/2} + 1)
        (2, 5, 1), // tanh(2/5) = (e^{4/5} - 1)/(e^{4/5} + 1)
    ];
    for (r, s, g_idx) in tanh_pairs {
        total_scanned += 1;
        let (g_str, ref g_poly) = g_polys[g_idx];
        let b_hat = UniPoly::from_i64(&[-s, 2 * s]); // (2n - 1)*s
        let Some(cert) =
            synthesize_polydiv_transcendental_cert(rat(0, 1), r, s, r * r, &b_hat, g_poly)
        else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        proved_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-2_PolyDivisibility_Transcendental",
            "target_desc": format!("tanh({r}/{s}) [equiv e^({}/{s})]", 2 * r),
            "integrality": "PolyDivisibility",
            "g_poly": g_str,
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "certified_mu_upper": Value::Null,
            "evidence_verify": "proved",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    // 2. tan(r/s) = r / (s - r^2 / (3s - r^2 / (5s - ...))) [a_hat = -r^2, b_hat = (2n-1)*s]
    let tan_pairs: [(i64, i64, usize); 5] = [
        (1, 1, 0), // tan(1)
        (1, 2, 1), // tan(1/2)
        (1, 3, 0), // tan(1/3)
        (2, 3, 1), // tan(2/3)
        (1, 4, 0), // tan(1/4)
    ];
    for (r, s, g_idx) in tan_pairs {
        total_scanned += 1;
        let (g_str, ref g_poly) = g_polys[g_idx];
        let b_hat = UniPoly::from_i64(&[-s, 2 * s]);
        let Some(cert) =
            synthesize_polydiv_transcendental_cert(rat(0, 1), r, s, -(r * r), &b_hat, g_poly)
        else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        proved_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-2_PolyDivisibility_Transcendental",
            "target_desc": format!("tan({r}/{s})"),
            "integrality": "PolyDivisibility",
            "g_poly": g_str,
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "certified_mu_upper": Value::Null,
            "evidence_verify": "proved",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    // 3. Modified Bessel ratio I_{nu+1}(2/k)/I_nu(2/k) and Bessel ratio J_{nu+1}(2/k)/J_nu(2/k).
    //    I_{nu+1}(2/k)/I_nu(2/k) = 1 / ((nu+1)*k + 1 / ((nu+2)*k + ...))  [a_hat = 1, b_hat = (n + nu)*k]
    //    J_{nu+1}(2/k)/J_nu(2/k) = 1 / ((nu+1)*k - 1 / ((nu+2)*k - ...))  [a_hat = -1, b_hat = (n + nu)*k]
    let bessel_specs: [(i64, i64, i64, &str, usize); 5] = [
        (0, 2, 1, "I_1(1)/I_0(1)", 0),
        (1, 2, 1, "I_2(1)/I_1(1)", 1),
        (0, 3, 1, "I_1(2/3)/I_0(2/3)", 0),
        (0, 1, -1, "J_1(2)/J_0(2)", 1),
        (0, 2, -1, "J_1(1)/J_0(1)", 0),
    ];
    for (nu, k, a_sgn, desc, g_idx) in bessel_specs {
        total_scanned += 1;
        let (g_str, ref g_poly) = g_polys[g_idx];
        let b_hat = UniPoly::from_i64(&[nu * k, k]);
        let Some(cert) = synthesize_polydiv_transcendental_cert(
            rat(0, 1),
            1,
            (nu + 1) * k,
            a_sgn,
            &b_hat,
            g_poly,
        ) else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        proved_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-2_PolyDivisibility_Transcendental",
            "target_desc": desc,
            "integrality": "PolyDivisibility",
            "g_poly": g_str,
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "certified_mu_upper": Value::Null,
            "evidence_verify": "proved",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    // ------------------------------------------------------------------------
    // Sublane 10C-3: AperyLcmCleared (EvidenceLevel::Checked) WITH finite-depth checked mu!
    // 1. Alladi-Robinson / Legendre family for ln((m+1)/(m-1)) = 2*atanh(1/m), m >= 4
    //    (m = 3 is ln(2), explicitly skipped/deduped against TrackBRegistry DLMF 4.39.3).
    // 2. Legendre-scaled atan(1/k) family, k >= 3 (DLMF 4.25.4).
    // ------------------------------------------------------------------------
    for m in [4i64, 5, 6, 7, 9, 11, 15, 21] {
        total_scanned += 1;
        let Some((cert, mu)) = synthesize_legendre_lcm_cert(2, m, -1, m, 24) else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        checked_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let num_arg = m + 1;
        let den_arg = m - 1;
        let g_arg = num_arg.gcd(&den_arg);
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        let (c_q_str, p_exp, q_exp) = match &cert.measure {
            Some(ms) => (Some(ms.c_q.to_string()), Some(ms.p), Some(ms.q)),
            None => (None, None, None),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-3_AperyLcmCleared_LogMeasure",
            "target_desc": format!("ln({}/{}) = 2*atanh(1/{m})", num_arg / g_arg, den_arg / g_arg),
            "integrality": "AperyLcmCleared(lcm_power=1, check_depth=24)",
            "g_poly": "n",
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "c_q": c_q_str,
            "mu_p": p_exp,
            "mu_q": q_exp,
            "certified_mu_upper": Value::Null,
            "checked_mu_upper": mu.to_string(),
            "checked_mu_f64": mu.to_f64().map(|v| format!("{v:.4}")),
            "evidence_verify": "checked",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    for k in [4i64, 5, 6, 8, 10, 12, 16] {
        total_scanned += 1;
        // 2*atan(1/k) scaled: a1 = 2, b1 = 2k, a(n) = 4*(n-1)^2, b(n) = 2k*(2n-1), g(n) = n.
        let Some((cert, mu)) = synthesize_legendre_lcm_cert(2, 2 * k, 4, 2 * k, 24) else {
            continue;
        };
        match dedupe.classify_and_register_pcf(&cert.pcf) {
            DedupeStatus::Unique => {}
            _ => {
                total_deduped_out += 1;
                continue;
            }
        }
        fam_idx += 1;
        checked_count += 1;
        let id = format!("10C-{fam_idx:02}");
        let mut_rej = run_irrationality_mutations(&cert, &id)?;
        total_mut_rej += mut_rej;
        let c_err = match &cert.error_decay {
            ErrorDecayCert::TailBoundDecay { c_err, .. }
            | ErrorDecayCert::TailContraction { c_err, .. } => c_err.clone(),
        };
        let (c_q_str, p_exp, q_exp) = match &cert.measure {
            Some(ms) => (Some(ms.c_q.to_string()), Some(ms.p), Some(ms.q)),
            None => (None, None, None),
        };
        entries.push(json!({
            "id": id,
            "sublane": "10C-3_AperyLcmCleared_AtanMeasure",
            "target_desc": format!("atan(1/{k})"),
            "integrality": "AperyLcmCleared(lcm_power=1, check_depth=24)",
            "g_poly": "n",
            "a_poly": cert.pcf.a.to_string(),
            "b_poly": cert.pcf.b.to_string(),
            "c_err": c_err.to_string(),
            "c_q": c_q_str,
            "mu_p": p_exp,
            "mu_q": q_exp,
            "certified_mu_upper": Value::Null,
            "checked_mu_upper": mu.to_string(),
            "checked_mu_f64": mu.to_f64().map(|v| format!("{v:.4}")),
            "evidence_verify": "checked",
            "dedupe": "unique_vs_registry_and_6C",
            "mutations_rejected": mut_rej,
        }));
    }

    Ok((
        entries,
        total_scanned,
        total_deduped_out,
        total_mut_rej,
        proved_count,
        checked_count,
    ))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let t_total = Instant::now();

    let n_threads = std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .map_or(MAX_THREADS, |n| n.clamp(1, MAX_THREADS));
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(n_threads)
        .build_global();

    let t_setup = Instant::now();
    let registry = TrackBRegistry::load_default(&cli.root)?;
    let mut dedupe = DedupeContext::new(&registry);
    let basis =
        StandardBasis200::compute(DEFAULT_PREC_BITS).ok_or("failed to compute StandardBasis200")?;
    let setup_ms = t_setup.elapsed().as_secs_f64() * 1000.0;

    let t_10a = Instant::now();
    let (lane_10a, scan_10a, dedup_10a, mut_10a) = run_lane_10a(&mut dedupe, &basis)?;
    let ms_10a = t_10a.elapsed().as_secs_f64() * 1000.0;

    let t_10b = Instant::now();
    let (lane_10b, scan_10b, dedup_10b, mut_10b) = run_lane_10b(&mut dedupe)?;
    let ms_10b = t_10b.elapsed().as_secs_f64() * 1000.0;

    let t_10c = Instant::now();
    let (lane_10c, scan_10c, dedup_10c, mut_10c, proved_10c, checked_10c) =
        run_lane_10c(&mut dedupe)?;
    let ms_10c = t_10c.elapsed().as_secs_f64() * 1000.0;

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let total_families = lane_10a.len() + lane_10b.len() + lane_10c.len();
    let total_mut_rej = mut_10a + mut_10b + mut_10c;
    let total_proved = lane_10a.len() + lane_10b.len() + proved_10c;
    let total_checked = checked_10c;

    let report = json!({
        "stage": "10.2",
        "threads": n_threads,
        "registry_pcf_classes": registry.pcf_classes().len(),
        "registry_tail_keys": registry.pcf_index().len(),
        "stage6c_excluded_tail_keys": dedupe.stage6c_ratios.len(),
        "timing_ms": {
            "setup": format!("{setup_ms:.1}"),
            "lane_10a": format!("{ms_10a:.1}"),
            "lane_10b": format!("{ms_10b:.1}"),
            "lane_10c": format!("{ms_10c:.1}"),
            "total": format!("{total_ms:.1}"),
        },
        "summary": {
            "total_families": total_families,
            "total_proved": total_proved,
            "total_checked": total_checked,
            "total_mutations_rejected": total_mut_rej,
            "lane_10a_verified": lane_10a.len(),
            "lane_10a_scanned": scan_10a,
            "lane_10a_deduped_out": dedup_10a,
            "lane_10a_mutations_rejected": mut_10a,
            "lane_10b_verified": lane_10b.len(),
            "lane_10b_scanned": scan_10b,
            "lane_10b_deduped_out": dedup_10b,
            "lane_10b_mutations_rejected": mut_10b,
            "lane_10c_verified": lane_10c.len(),
            "lane_10c_proved": proved_10c,
            "lane_10c_checked": checked_10c,
            "lane_10c_scanned": scan_10c,
            "lane_10c_deduped_out": dedup_10c,
            "lane_10c_mutations_rejected": mut_10c,
        },
        "lane_10a": lane_10a,
        "lane_10b": lane_10b,
        "lane_10c": lane_10c,
    });

    if let Some(path) = &cli.out_json {
        std::fs::write(path, serde_json::to_string_pretty(&report)?)?;
    }

    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}
