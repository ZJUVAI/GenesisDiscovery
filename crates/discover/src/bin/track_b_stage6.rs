//! Stage 6.2 — Track B Discovery & Unconditional Pure-Rust Verification.
//!
//! Leak-free discovery and verification across three Track B families (zero benchmark-suite
//! references, zero `.unwrap()`/`.expect()`, `<= 32` worker threads):
//!
//! 1. Family 6A — Unconditional 2D Deformed WZ Infinite-Sum Equalities
//!    (`verify::deform_series::verify_two_index_deformed_sum`, `EvidenceLevel::Proved`):
//!    - Upgrades all 9 Stage 4 genuine 2D deformed WZ pairs (`rho_n in {1/4, 4/27, 1/16}`)
//!      to full `TwoIndexDeformedSumCert` certificates closing both vertical
//!      (`sum_k |F(N, k)| -> 0`) and horizontal (`sum_n |G(n, K)| -> 0`) boundaries.
//!    - Adds 16 additional shift/parameter variations (`a_0 in {1/3, 2/3, 3/2, 2, 1/2}`)
//!      verified over the higher-order ring `Q[s, t] / (s^5, t^4)`.
//!    - Explicitly notes the quartic regrouping `F_4(n, k) = F_1(2n, k)` and separates
//!      limiting ratios (`1/4, 4/27, 1/16`) from certified geometric bounds (`1/2, 1/3, 1/8`).
//!    - Rejects 5 targeted negative mutations per certificate plus 2 boundary-decay traps.
//!
//! 2. Family 6B — Exact `Proved` Higher-Power Fuss-Catalan Hypergeometric Series Evaluations
//!    (`verify::fuss_catalan::verify_exact_binomial_series_lift`, `EvidenceLevel::Proved`):
//!    - Verifies a catalog across `p in {3, 4, 5, 6}` at rational branch points
//!      `u_0 in Q cap (0, 1/p)` with `z_0 = u_0 * (1 - u_0)^(p - 1)`.
//!    - Proves both pure-rational multi-shift evaluations (`c_log = 0`) and single-logarithm
//!      evaluations (`c_log != 0`), each with an independent `10^-20` exact `BigRational`
//!      interval check (`interval_check_log10_tol: Some(20)`).
//!    - Rejects 5 targeted negative mutations per certificate (0 accepted).
//!
//! 3. Family 6C — Depth-3 & Depth-4 Iterated Parametric Bauer-Muir PCFs
//!    (`verify::pcf::parametric::verify_parametric_pcf`, `EvidenceLevel::Proved`):
//!    - Verifies the full Depth-0 through Depth-4 hierarchy (`w_3 = n^2 - 4n`, `w_4 = n^2 - 6n`)
//!      for `2F1(1, 1; r + 1/2; -1/(4p))` across `r in {1, 2, 3, 4}` for all real `p >= 2`,
//!      computing exact `prefix_scales` and arbitrary `a_overrides`/`b_overrides` via exact
//!      `Q[p]` GCD/LCM and `Q[n, p]` division.
//!    - Tests Depth-2 and Depth-3 continuations on Lerch-arctan (`q in {2, 3, 4}` plus cubic
//!      companion) and algebraic-root (`(1 + 1/p)^(-1/2)`, `(1 + 1/p)^(-1/3)`) families,
//!      reporting both verified extensions and exact `p_min = 2` prefix-positivity obstructions.
//!    - Reports heuristic (`numeric`) `N = 20` decimal digits vs 81-summand exact Euler partial
//!      sums at `p in {2, 3, 5, 10}`, strictly separated from `proved` algebraic equivalence.
//!    - Runs both `TrackBRegistry::classify_pcf` exact-key lookup and a label-agnostic
//!      structural tail ratio scan across all 32 reference PCF classes (800 indexed tail keys).
//!    - Rejects 5 targeted negative mutations per verified accelerated survivor (0 accepted).

use clap::Parser;
use discover::registry::{
    PCF_QUERY_OFFSET, PCF_SHIFT_WINDOW, PcfCandidate, PcfDedupeVerdict, TrackBRegistry,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Instant;
use verify::EvidenceLevel;
use verify::deform_series::{
    BivSeries, BoundaryBinding, DeformedHarmonicGoal, DeformedWzCert, NkBivPoly, NkTerm,
    RisingFactorSpec, TailAxis, TailMajorant, TwoIndexDeformedSumCert, TwoIndexWzBoundaryCert,
    VerifiedKDecay, extract_harmonic_poly, verify_deformed_harmonic_goal,
    verify_two_index_deformed_sum,
};
use verify::fuss_catalan::{
    BinomialPowerTerm, ExactBinomialSeriesLiftCert, verify_exact_binomial_series_lift,
};
use verify::pcf::UniPoly;
use verify::pcf::parametric::{
    BivPoly, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert, verify_parametric_pcf,
};

const MAX_THREADS: usize = 32;

#[derive(Parser)]
#[command(about = "Stage 6.2 Track B Discovery & Unconditional Pure-Rust Verification")]
struct Cli {
    /// Repository root containing tools/v7 and tools/v9 archives for TrackBRegistry.
    #[arg(long, default_value = ".")]
    root: PathBuf,

    /// Emit full JSON report to stdout.
    #[arg(long)]
    json: bool,

    /// Worker thread cap (clamped to 1..=32).
    #[arg(long, default_value_t = MAX_THREADS)]
    threads: usize,
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn rat_usize(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn binomial_bigint(n: usize, k: usize) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut res = BigInt::one();
    for i in 1..=k {
        res *= BigInt::from(n - k + i);
        res /= BigInt::from(i);
    }
    res
}

/// Heuristic base-10 logarithm of `|q|` for numeric display only (never used for proofs).
fn approx_log10_abs(q: &BigRational) -> Option<f64> {
    if q.is_zero() {
        return None;
    }
    let a = q.abs();
    let shift_n = (a.numer().bits().saturating_sub(52)) as usize;
    let shift_d = (a.denom().bits().saturating_sub(52)) as usize;
    let n_top = (a.numer() >> shift_n).to_f64()?;
    let d_top = (a.denom() >> shift_d).to_f64()?;
    if n_top <= 0.0 || d_top <= 0.0 {
        return None;
    }
    let log2_val = (n_top / d_top).log2() + (shift_n as f64) - (shift_d as f64);
    Some(log2_val * std::f64::consts::LOG10_2)
}

/// Heuristic `f64` conversion for numeric cross-check display only (never used for proofs).
fn approx_f64(q: &BigRational) -> Option<f64> {
    if q.is_zero() {
        return Some(0.0);
    }
    let sign = if q.is_negative() { -1.0 } else { 1.0 };
    let a = q.abs();
    let shift_n = (a.numer().bits().saturating_sub(52)) as usize;
    let shift_d = (a.denom().bits().saturating_sub(52)) as usize;
    let n_top = (a.numer() >> shift_n).to_f64()?;
    let d_top = (a.denom() >> shift_d).to_f64()?;
    if d_top == 0.0 {
        return None;
    }
    let exp_diff = (shift_n as i32) - (shift_d as i32);
    Some(sign * (n_top / d_top) * 2.0_f64.powi(exp_diff))
}

fn format_unipoly_var(poly: &UniPoly, var: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (deg, c) in poly.coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let sign = if c.is_negative() { "-" } else { "+" };
        let abs_c = c.abs();
        let term = if deg == 0 {
            abs_c.to_string()
        } else if deg == 1 {
            if abs_c.is_one() {
                var.to_string()
            } else {
                format!("{abs_c}*{var}")
            }
        } else if abs_c.is_one() {
            format!("{var}^{deg}")
        } else {
            format!("{abs_c}*{var}^{deg}")
        };
        if parts.is_empty() {
            if c.is_negative() {
                parts.push(format!("-{term}"));
            } else {
                parts.push(term);
            }
        } else {
            parts.push(format!(" {sign} {term}"));
        }
    }
    if parts.is_empty() {
        "0".to_string()
    } else {
        parts.concat()
    }
}

// ============================================================================
// FAMILY 6A: Unconditional 2D Deformed WZ Infinite-Sum Equalities
// ============================================================================

fn nk_zero(ms: usize, mt: usize) -> NkBivPoly {
    NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms: Vec::new(),
    }
}

fn nk_const(ms: usize, mt: usize, c: BigRational) -> discover::Result<NkBivPoly> {
    if c.is_zero() {
        return Ok(nk_zero(ms, mt));
    }
    let s = BivSeries::constant(ms, mt, c).map_err(|e| format!("nk_const: {e}"))?;
    NkBivPoly::from_series(s).map_err(|e| format!("nk_const: {e}").into())
}

fn nk_linear(
    ms: usize,
    mt: usize,
    cn: BigRational,
    ck: BigRational,
    base: BigRational,
    cs: BigRational,
    ct: BigRational,
) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::new();
    if !cn.is_zero() {
        terms.push(NkTerm {
            deg_n: 1,
            deg_k: 0,
            coeff: BivSeries::constant(ms, mt, cn).map_err(|e| format!("{e}"))?,
        });
    }
    if !ck.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 1,
            coeff: BivSeries::constant(ms, mt, ck).map_err(|e| format!("{e}"))?,
        });
    }
    let c_s = BivSeries::shift_factor(ms, mt, base, cs, ct).map_err(|e| format!("{e}"))?;
    if !c_s.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 0,
            coeff: c_s,
        });
    }
    Ok(NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms,
    })
}

fn nk_add(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for t in a.terms.iter().chain(b.terms.iter()) {
        let key = (t.deg_n, t.deg_k);
        match map.get_mut(&key) {
            Some(cur) => *cur = cur.add(&t.coeff).map_err(|e| format!("{e}"))?,
            None => {
                map.insert(key, t.coeff.clone());
            }
        }
    }
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_neg(a: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::with_capacity(a.terms.len());
    for t in &a.terms {
        terms.push(NkTerm {
            deg_n: t.deg_n,
            deg_k: t.deg_k,
            coeff: t.coeff.neg().map_err(|e| format!("{e}"))?,
        });
    }
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_mul(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for ta in &a.terms {
        for tb in &b.terms {
            let key = (ta.deg_n + tb.deg_n, ta.deg_k + tb.deg_k);
            let prod = ta.coeff.mul(&tb.coeff).map_err(|e| format!("{e}"))?;
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&prod).map_err(|e| format!("{e}"))?,
                None => {
                    map.insert(key, prod);
                }
            }
        }
    }
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_scale(a: &NkBivPoly, factor: &BigRational) -> discover::Result<NkBivPoly> {
    if factor.is_zero() {
        return Ok(nk_zero(a.max_s, a.max_t));
    }
    let mut terms = Vec::with_capacity(a.terms.len());
    for t in &a.terms {
        let sc = t.coeff.scale(factor).map_err(|e| format!("{e}"))?;
        if !sc.is_zero() {
            terms.push(NkTerm {
                deg_n: t.deg_n,
                deg_k: t.deg_k,
                coeff: sc,
            });
        }
    }
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

/// Evaluate a polynomial in `(n, u, s)` where `u = k + a0 + t` into an `NkBivPoly`.
fn build_poly_from_nus(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    terms_nus: &[(u32, u32, u32, i64, i64)],
) -> discover::Result<NkBivPoly> {
    let n_poly = nk_linear(
        ms,
        mt,
        rat(1, 1),
        rat(0, 1),
        rat(0, 1),
        rat(0, 1),
        rat(0, 1),
    )?;
    let u_poly = nk_linear(
        ms,
        mt,
        rat(0, 1),
        rat(1, 1),
        a0.clone(),
        rat(0, 1),
        rat(1, 1),
    )?;
    let s_poly = nk_linear(
        ms,
        mt,
        rat(0, 1),
        rat(0, 1),
        rat(0, 1),
        rat(1, 1),
        rat(0, 1),
    )?;

    let mut n_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let mut u_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let mut s_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let max_dn = terms_nus.iter().map(|t| t.0).max().unwrap_or(0) as usize;
    let max_du = terms_nus.iter().map(|t| t.1).max().unwrap_or(0) as usize;
    let max_ds = terms_nus.iter().map(|t| t.2).max().unwrap_or(0) as usize;
    for _ in 0..max_dn {
        let next = nk_mul(n_pows.last().ok_or("empty n_pows")?, &n_poly)?;
        n_pows.push(next);
    }
    for _ in 0..max_du {
        let next = nk_mul(u_pows.last().ok_or("empty u_pows")?, &u_poly)?;
        u_pows.push(next);
    }
    for _ in 0..max_ds {
        let next = nk_mul(s_pows.last().ok_or("empty s_pows")?, &s_poly)?;
        s_pows.push(next);
    }

    let mut acc = nk_zero(ms, mt);
    for &(dn, du, ds, num, den) in terms_nus {
        if num == 0 {
            continue;
        }
        let mut prod = nk_mul(&n_pows[dn as usize], &u_pows[du as usize])?;
        if ds > 0 {
            prod = nk_mul(&prod, &s_pows[ds as usize])?;
        }
        let scaled = nk_scale(&prod, &rat(num, den))?;
        acc = nk_add(&acc, &scaled)?;
    }
    Ok(acc)
}

#[derive(Clone, Copy, Debug)]
enum Wz2DKernelKind {
    KoecherAperyAlt,
    AsymCubicAlt,
    AsymCubicPos,
    QuarticKoecherPos,
}

impl Wz2DKernelKind {
    fn code(self) -> &'static str {
        match self {
            Self::KoecherAperyAlt => "6A-1_koecher_apery_alt",
            Self::AsymCubicAlt => "6A-2_asym_cubic_alt",
            Self::AsymCubicPos => "6A-3_asym_cubic_pos",
            Self::QuarticKoecherPos => "6A-4_quartic_koecher_pos",
        }
    }

    fn limiting_rho_n(self) -> BigRational {
        match self {
            Self::KoecherAperyAlt => rat(1, 4),
            Self::AsymCubicAlt | Self::AsymCubicPos => rat(4, 27),
            Self::QuarticKoecherPos => rat(1, 16),
        }
    }

    fn certified_r_n(self) -> BigRational {
        match self {
            Self::KoecherAperyAlt => rat(1, 2),
            Self::AsymCubicAlt | Self::AsymCubicPos => rat(1, 3),
            Self::QuarticKoecherPos => rat(1, 8),
        }
    }

    fn tight_bad_r_n(self) -> BigRational {
        match self {
            Self::KoecherAperyAlt => rat(1, 8),
            Self::AsymCubicAlt | Self::AsymCubicPos => rat(1, 10),
            Self::QuarticKoecherPos => rat(1, 32),
        }
    }

    fn fake_large_alpha(self) -> BigRational {
        match self {
            Self::KoecherAperyAlt | Self::QuarticKoecherPos => rat(7, 2),
            Self::AsymCubicAlt | Self::AsymCubicPos => rat(5, 2),
        }
    }
}

struct Built2DPair {
    wz_cert: DeformedWzCert,
    factors_n: Vec<RisingFactorSpec>,
    extra_num_n: NkBivPoly,
    extra_den_n: NkBivPoly,
    factors_k: Vec<RisingFactorSpec>,
    extra_num_k: NkBivPoly,
    extra_den_k: NkBivPoly,
    is_positive_n: bool,
}

fn build_2d_pair(
    kind: Wz2DKernelKind,
    ms: usize,
    mt: usize,
    a0: &BigRational,
    majorant: TailMajorant,
) -> discover::Result<Built2DPair> {
    match kind {
        Wz2DKernelKind::KoecherAperyAlt => {
            let p_n = nk_neg(&nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(-1, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(1, 1),
                        rat(0, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?)?;
            let q_n = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let p_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let q_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let a_terms: &[(u32, u32, u32, i64, i64)] = &[
                (0, 2, 0, 1, 1),
                (1, 1, 0, 4, 1),
                (0, 1, 0, 2, 1),
                (2, 0, 0, 5, 1),
                (1, 0, 0, 6, 1),
                (0, 0, 2, -1, 1),
                (0, 0, 0, 2, 1),
            ];
            let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
            let cert_den = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    rat(2, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
            )?;
            let wz_cert = DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n,
                q_n,
                p_k,
                q_k,
                cert_num,
                cert_den,
                tail_majorant: Some(majorant),
            };
            let factors_n = vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(-1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 2,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_n = nk_const(ms, mt, BigRational::one())?;
            let extra_den_n = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(1, 1),
                    rat(0, 1),
                    a0.clone(),
                    rat(-1, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(1, 1),
                    rat(0, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let factors_k = vec![
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_k = nk_const(ms, mt, BigRational::one())?;
            let extra_den_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(-1, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            Ok(Built2DPair {
                wz_cert,
                factors_n,
                extra_num_n,
                extra_den_n,
                factors_k,
                extra_num_k,
                extra_den_k,
                is_positive_n: false,
            })
        }
        Wz2DKernelKind::AsymCubicAlt => {
            let p_n = nk_neg(&nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(-1, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(0, 1),
                        rat(2, 1),
                        rat(-1, 1),
                        rat(0, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(1, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?)?;
            let q_n = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(3, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let p_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(1, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let q_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(1, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let a_terms: &[(u32, u32, u32, i64, i64)] = &[
                (5, 0, 0, 279, 1),
                (4, 1, 0, 243, 1),
                (4, 0, 0, 819, 1),
                (3, 0, 2, -27, 1),
                (3, 0, 1, 27, 1),
                (3, 2, 0, 81, 1),
                (3, 1, 0, 591, 1),
                (3, 0, 0, 917, 1),
                (2, 0, 3, 9, 1),
                (2, 0, 2, -54, 1),
                (2, 1, 1, 21, 1),
                (2, 0, 1, 45, 1),
                (2, 3, 0, 9, 1),
                (2, 2, 0, 165, 1),
                (2, 1, 0, 506, 1),
                (2, 0, 0, 489, 1),
                (1, 0, 3, 9, 1),
                (1, 1, 2, -3, 1),
                (1, 0, 2, -33, 1),
                (1, 2, 1, 3, 1),
                (1, 1, 1, 28, 1),
                (1, 0, 1, 24, 1),
                (1, 3, 0, 15, 1),
                (1, 2, 0, 105, 1),
                (1, 1, 0, 180, 1),
                (1, 0, 0, 124, 1),
                (0, 0, 3, 2, 1),
                (0, 1, 2, -1, 1),
                (0, 0, 2, -6, 1),
                (0, 2, 1, 3, 1),
                (0, 1, 1, 9, 1),
                (0, 0, 1, 4, 1),
                (0, 3, 0, 6, 1),
                (0, 2, 0, 21, 1),
                (0, 1, 0, 22, 1),
                (0, 0, 0, 12, 1),
            ];
            let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
            let cert_den = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(0, 1),
                        rat(3, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(0, 1),
                            rat(1, 1),
                            rat(0, 1),
                            rat(0, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(0, 1),
                            rat(2, 1),
                            rat(0, 1),
                            rat(0, 1),
                        )?,
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let wz_cert = DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n,
                q_n,
                p_k,
                q_k,
                cert_num,
                cert_den,
                tail_majorant: Some(majorant),
            };
            let factors_n = vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(-1, 1),
                    coeff_t: rat(0, 1),
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 3,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_n = nk_const(ms, mt, BigRational::one())?;
            let extra_den_n = nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?;
            let factors_k = vec![
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_k = nk_const(ms, mt, BigRational::one())?;
            let extra_den_k = nk_linear(
                ms,
                mt,
                rat(0, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?;
            Ok(Built2DPair {
                wz_cert,
                factors_n,
                extra_num_n,
                extra_den_n,
                factors_k,
                extra_num_k,
                extra_den_k,
                is_positive_n: false,
            })
        }
        Wz2DKernelKind::AsymCubicPos => {
            let p_n = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(1, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(0, 1),
                        rat(2, 1),
                        rat(1, 1),
                        rat(0, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(-1, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let q_n = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(1, 1),
                        a0 + rat(3, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let p_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let q_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let a_terms: &[(u32, u32, u32, i64, i64)] = &[
                (6, 0, 0, 414, 1),
                (5, 0, 1, 207, 1),
                (5, 1, 0, 693, 1),
                (5, 0, 0, 1485, 1),
                (4, 0, 2, 54, 1),
                (4, 1, 1, 243, 1),
                (4, 0, 1, 585, 1),
                (4, 2, 0, 405, 1),
                (4, 1, 0, 2073, 1),
                (4, 0, 0, 2153, 1),
                (3, 0, 3, 45, 1),
                (3, 1, 2, 27, 1),
                (3, 0, 2, 54, 1),
                (3, 2, 1, 81, 1),
                (3, 1, 1, 639, 1),
                (3, 0, 1, 658, 1),
                (3, 3, 0, 99, 1),
                (3, 2, 0, 1026, 1),
                (3, 1, 0, 2351, 1),
                (3, 0, 0, 1615, 1),
                (2, 0, 4, 9, 1),
                (2, 1, 3, 9, 1),
                (2, 0, 3, 54, 1),
                (2, 1, 2, 36, 1),
                (2, 0, 2, 3, 1),
                (2, 3, 1, 9, 1),
                (2, 2, 1, 189, 1),
                (2, 1, 1, 618, 1),
                (2, 0, 1, 363, 1),
                (2, 4, 0, 9, 1),
                (2, 3, 0, 207, 1),
                (2, 2, 0, 917, 1),
                (2, 1, 0, 1253, 1),
                (2, 0, 0, 661, 1),
                (1, 0, 4, 9, 1),
                (1, 1, 3, 6, 1),
                (1, 0, 3, 19, 1),
                (1, 1, 2, 27, 1),
                (1, 0, 2, -9, 1),
                (1, 3, 1, 18, 1),
                (1, 2, 1, 143, 1),
                (1, 1, 1, 251, 1),
                (1, 0, 1, 97, 1),
                (1, 4, 0, 15, 1),
                (1, 3, 0, 135, 1),
                (1, 2, 0, 339, 1),
                (1, 1, 0, 310, 1),
                (1, 0, 0, 140, 1),
                (0, 0, 4, 2, 1),
                (0, 1, 3, 1, 1),
                (0, 0, 3, 2, 1),
                (0, 2, 2, 2, 1),
                (0, 1, 2, 8, 1),
                (0, 0, 2, -2, 1),
                (0, 3, 1, 9, 1),
                (0, 2, 1, 33, 1),
                (0, 1, 1, 35, 1),
                (0, 0, 1, 10, 1),
                (0, 4, 0, 6, 1),
                (0, 3, 0, 27, 1),
                (0, 2, 0, 43, 1),
                (0, 1, 0, 28, 1),
                (0, 0, 0, 12, 1),
            ];
            let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
            let cert_den = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(3, 1),
                        rat(0, 1),
                        rat(3, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(0, 1),
                            rat(1, 1),
                            rat(0, 1),
                            rat(0, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(0, 1),
                            rat(2, 1),
                            rat(0, 1),
                            rat(0, 1),
                        )?,
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(1, 1),
                            a0 + rat(1, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(3, 1),
                            rat(1, 1),
                            a0 + rat(2, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                    )?,
                )?,
            )?;
            let wz_cert = DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n,
                q_n,
                p_k,
                q_k,
                cert_num,
                cert_den,
                tail_majorant: Some(majorant),
            };
            let factors_n = vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(-1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 3,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_n = nk_const(ms, mt, BigRational::one())?;
            let extra_den_n = nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?;
            let factors_k = vec![
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_k = nk_const(ms, mt, BigRational::one())?;
            let extra_den_k = nk_linear(
                ms,
                mt,
                rat(0, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?;
            Ok(Built2DPair {
                wz_cert,
                factors_n,
                extra_num_n,
                extra_den_n,
                factors_k,
                extra_num_k,
                extra_den_k,
                is_positive_n: true,
            })
        }
        Wz2DKernelKind::QuarticKoecherPos => {
            let p_n = nk_mul(
                &nk_mul(
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(0, 1),
                            rat(1, 1),
                            rat(-1, 1),
                            rat(0, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(0, 1),
                            rat(2, 1),
                            rat(-1, 1),
                            rat(0, 1),
                        )?,
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(0, 1),
                            rat(1, 1),
                            rat(1, 1),
                            rat(0, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(0, 1),
                            rat(2, 1),
                            rat(1, 1),
                            rat(0, 1),
                        )?,
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let q_n = nk_mul(
                &nk_mul(
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(4, 1),
                            rat(1, 1),
                            a0 + rat(1, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(4, 1),
                            rat(1, 1),
                            a0 + rat(2, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(4, 1),
                            rat(1, 1),
                            a0 + rat(3, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(4, 1),
                            rat(1, 1),
                            a0 + rat(4, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                    )?,
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let p_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0.clone(),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let q_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(-1, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(1, 1),
                        a0 + rat(1, 1),
                        rat(1, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?;
            let a_terms: &[(u32, u32, u32, i64, i64)] = &[
                (7, 0, 0, 1920, 1),
                (6, 1, 0, 3968, 1),
                (6, 0, 0, 7872, 1),
                (5, 2, 0, 3296, 1),
                (5, 1, 0, 13728, 1),
                (5, 0, 2, -416, 1),
                (5, 0, 0, 13376, 1),
                (4, 3, 0, 1408, 1),
                (4, 2, 0, 9568, 1),
                (4, 1, 2, -448, 1),
                (4, 1, 0, 19008, 1),
                (4, 0, 2, -1360, 1),
                (4, 0, 0, 12256, 1),
                (3, 4, 0, 328, 1),
                (3, 3, 0, 3376, 1),
                (3, 2, 2, -176, 1),
                (3, 2, 0, 10528, 1),
                (3, 1, 2, -1264, 1),
                (3, 1, 0, 13576, 1),
                (3, 0, 4, -24, 1),
                (3, 0, 2, -1632, 1),
                (3, 0, 0, 6552, 1),
                (2, 5, 0, 40, 1),
                (2, 4, 0, 628, 1),
                (2, 3, 2, -32, 1),
                (2, 3, 0, 2832, 1),
                (2, 2, 2, -408, 1),
                (2, 2, 0, 5524, 1),
                (2, 1, 4, -8, 1),
                (2, 1, 2, -1216, 1),
                (2, 1, 0, 5312, 1),
                (2, 0, 4, -28, 1),
                (2, 0, 2, -912, 1),
                (2, 0, 0, 2044, 1),
                (1, 6, 0, 2, 1),
                (1, 5, 0, 58, 1),
                (1, 4, 2, -2, 1),
                (1, 4, 0, 364, 1),
                (1, 3, 2, -60, 1),
                (1, 3, 0, 994, 1),
                (1, 2, 4, -2, 1),
                (1, 2, 2, -272, 1),
                (1, 2, 0, 1390, 1),
                (1, 1, 4, 2, 1),
                (1, 1, 2, -490, 1),
                (1, 1, 0, 1088, 1),
                (1, 0, 6, 2, 1),
                (1, 0, 4, -12, 1),
                (1, 0, 2, -238, 1),
                (1, 0, 0, 344, 1),
                (0, 6, 0, 2, 1),
                (0, 5, 0, 18, 1),
                (0, 4, 2, -3, 1),
                (0, 4, 0, 65, 1),
                (0, 3, 2, -22, 1),
                (0, 3, 0, 124, 1),
                (0, 2, 2, -55, 1),
                (0, 2, 0, 135, 1),
                (0, 1, 4, 4, 1),
                (0, 1, 2, -72, 1),
                (0, 1, 0, 92, 1),
                (0, 0, 6, 1, 1),
                (0, 0, 4, -2, 1),
                (0, 0, 2, -23, 1),
                (0, 0, 0, 24, 1),
            ];
            let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
            let cert_den = nk_mul(
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(4, 1),
                        rat(0, 1),
                        rat(4, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                )?,
                &nk_mul(
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(1, 1),
                            a0 + rat(1, 1),
                            rat(-1, 1),
                            rat(1, 1),
                        )?,
                        &nk_linear(
                            ms,
                            mt,
                            rat(2, 1),
                            rat(1, 1),
                            a0 + rat(1, 1),
                            rat(1, 1),
                            rat(1, 1),
                        )?,
                    )?,
                    &nk_mul(
                        &nk_linear(
                            ms,
                            mt,
                            rat(4, 1),
                            rat(1, 1),
                            a0 + rat(1, 1),
                            rat(0, 1),
                            rat(1, 1),
                        )?,
                        &nk_mul(
                            &nk_linear(
                                ms,
                                mt,
                                rat(4, 1),
                                rat(1, 1),
                                a0 + rat(2, 1),
                                rat(0, 1),
                                rat(1, 1),
                            )?,
                            &nk_linear(
                                ms,
                                mt,
                                rat(4, 1),
                                rat(1, 1),
                                a0 + rat(3, 1),
                                rat(0, 1),
                                rat(1, 1),
                            )?,
                        )?,
                    )?,
                )?,
            )?;
            let wz_cert = DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n,
                q_n,
                p_k,
                q_k,
                cert_num,
                cert_den,
                tail_majorant: Some(majorant),
            };
            let factors_n = vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(-1, 1),
                    coeff_t: rat(0, 1),
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 4,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_n = nk_const(ms, mt, BigRational::one())?;
            let extra_den_n = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    a0.clone(),
                    rat(-1, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            let factors_k = vec![
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: a0.clone(),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ];
            let extra_num_k = nk_const(ms, mt, BigRational::one())?;
            let extra_den_k = nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(-1, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    a0.clone(),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?;
            Ok(Built2DPair {
                wz_cert,
                factors_n,
                extra_num_n,
                extra_den_n,
                factors_k,
                extra_num_k,
                extra_den_k,
                is_positive_n: true,
            })
        }
    }
}

/// Heuristic `f64` sum `sum_{n=0}^{n_terms-1} G(n, 0; s, t)` for numeric cross-checks only.
fn eval_2d_wz_rhs_sum_f64(
    cert: &DeformedWzCert,
    f_00: &BivSeries,
    n_terms: usize,
) -> discover::Result<Vec<Vec<f64>>> {
    let ms = cert.max_s;
    let mt = cert.max_t;
    let to_f64_grid = |s: &BivSeries| -> Vec<Vec<f64>> {
        s.coeffs
            .iter()
            .map(|row| row.iter().map(|q| approx_f64(q).unwrap_or(0.0)).collect())
            .collect()
    };
    let mul_f64 = |a: &[Vec<f64>], b: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        for i in 0..=ms {
            for j in 0..=mt {
                let mut acc = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        acc += a[ii][jj] * b[i - ii][j - jj];
                    }
                }
                out[i][j] = acc;
            }
        }
        out
    };
    let inv_f64 = |a: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        let inv0 = 1.0 / a[0][0];
        out[0][0] = inv0;
        for i in 0..=ms {
            for j in 0..=mt {
                if i == 0 && j == 0 {
                    continue;
                }
                let mut s = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        if ii == 0 && jj == 0 {
                            continue;
                        }
                        s += a[ii][jj] * out[i - ii][j - jj];
                    }
                }
                out[i][j] = -inv0 * s;
            }
        }
        out
    };

    let mut sum = vec![vec![0.0; mt + 1]; ms + 1];
    let mut f_cur = to_f64_grid(f_00);
    let k0 = cert.k_start as i64;
    for step in 0..n_terms {
        let n = (cert.n_start + step) as i64;
        let a_val = to_f64_grid(&cert.cert_num.eval(n, k0).map_err(|e| format!("{e}"))?);
        let b_val = to_f64_grid(&cert.cert_den.eval(n, k0).map_err(|e| format!("{e}"))?);
        let g_val = mul_f64(&mul_f64(&f_cur, &a_val), &inv_f64(&b_val));
        for i in 0..=ms {
            for j in 0..=mt {
                sum[i][j] += g_val[i][j];
            }
        }
        if step + 1 < n_terms {
            let pn_v = to_f64_grid(&cert.p_n.eval(n, k0).map_err(|e| format!("{e}"))?);
            let qn_v = to_f64_grid(&cert.q_n.eval(n, k0).map_err(|e| format!("{e}"))?);
            f_cur = mul_f64(&mul_f64(&f_cur, &pn_v), &inv_f64(&qn_v));
        }
    }
    Ok(sum)
}

fn ref_zeta_f64(m: usize) -> f64 {
    match m {
        2 => std::f64::consts::PI.powi(2) / 6.0,
        3 => 1.202_056_903_159_594_2,
        4 => std::f64::consts::PI.powi(4) / 90.0,
        5 => 1.036_927_755_143_37,
        6 => std::f64::consts::PI.powi(6) / 945.0,
        7 => 1.008_349_277_381_922_8,
        8 => std::f64::consts::PI.powi(8) / 9450.0,
        9 => 1.002_008_392_826_082_2,
        10 => std::f64::consts::PI.powi(10) / 93_555.0,
        _ => 1.0,
    }
}

fn ref_l_chi3_f64(m: usize) -> f64 {
    // L(m, chi_{-3}) = sum_{k>=0} (1/(3k+1)^m - 1/(3k+2)^m)
    let mut s = 0.0;
    for k in 0..200_000usize {
        let a = (3 * k + 1) as f64;
        let b = (3 * k + 2) as f64;
        s += a.powi(-(m as i32)) - b.powi(-(m as i32));
    }
    s
}

struct Instance6ASpec {
    id: &'static str,
    kind: Wz2DKernelKind,
    a0: BigRational,
    ms: usize,
    mt: usize,
    r_s: BigRational,
    r_t: BigRational,
    n_start_idx: usize,
    k_alpha: BigRational,
    k_shift: usize,
    k_start_idx: usize,
    stage4_upgrade: bool,
}

fn run_family_6a_two_index_deformed_wz() -> discover::Result<Value> {
    let t0 = Instant::now();

    let specs = vec![
        // --- 6A-1: Koecher-Apery (rho_n = 1/4, certified r_N = 1/2), Q[s, t]/(s^5, t^4) ---
        Instance6ASpec {
            id: "6A1_koecher_a1",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(1, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 10),
            r_t: rat(1, 10),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A1_koecher_a1_2",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(1, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A1_koecher_a1_4",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(1, 4),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A1_koecher_a3_4",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(3, 4),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        // Additional shift variations for 6A-1 beyond Stage 4:
        Instance6ASpec {
            id: "6A1_koecher_a1_3",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(1, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A1_koecher_a2_3",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(2, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A1_koecher_a3_2",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(3, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 10),
            r_t: rat(1, 10),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A1_koecher_a2",
            kind: Wz2DKernelKind::KoecherAperyAlt,
            a0: rat(2, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 10),
            r_t: rat(1, 10),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 5,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        // --- 6A-2: Asymmetric Alternating Cubic (rho_n = 4/27, certified r_N = 1/3), Q[s, t]/(s^5, t^4) ---
        Instance6ASpec {
            id: "6A2_cubic_alt_a1",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(1, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A2_cubic_alt_a1_4",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(1, 4),
            ms: 4,
            mt: 3,
            r_s: rat(1, 30),
            r_t: rat(1, 30),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A2_cubic_alt_a3_4",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(3, 4),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        // Additional shift variations for 6A-2 beyond Stage 4:
        Instance6ASpec {
            id: "6A2_cubic_alt_a1_2",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(1, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A2_cubic_alt_a1_3",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(1, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 30),
            r_t: rat(1, 30),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A2_cubic_alt_a2_3",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(2, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A2_cubic_alt_a2",
            kind: Wz2DKernelKind::AsymCubicAlt,
            a0: rat(2, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 6,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        // --- 6A-3: Positive Asymmetric Cubic (rho_n = 4/27, certified r_N = 1/3), Q[s, t]/(s^5, t^4) ---
        Instance6ASpec {
            id: "6A3_cubic_pos_a1",
            kind: Wz2DKernelKind::AsymCubicPos,
            a0: rat(1, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A3_cubic_pos_a1_2",
            kind: Wz2DKernelKind::AsymCubicPos,
            a0: rat(1, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A3_cubic_pos_a1_3",
            kind: Wz2DKernelKind::AsymCubicPos,
            a0: rat(1, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 30),
            r_t: rat(1, 30),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A3_cubic_pos_a2_3",
            kind: Wz2DKernelKind::AsymCubicPos,
            a0: rat(2, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A3_cubic_pos_a3_2",
            kind: Wz2DKernelKind::AsymCubicPos,
            a0: rat(3, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(3, 2),
            k_shift: 5,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        // --- 6A-4: Positive Quartic-Symmetric Koecher-Apery (rho_n = 1/16, certified r_N = 1/8;
        //     exact 2-step regrouping F_4(n, k) = F_1(2n, k)), Q[s, t]/(s^5, t^4) ---
        Instance6ASpec {
            id: "6A4_quartic_pos_a1",
            kind: Wz2DKernelKind::QuarticKoecherPos,
            a0: rat(1, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: true,
        },
        Instance6ASpec {
            id: "6A4_quartic_pos_a1_2",
            kind: Wz2DKernelKind::QuarticKoecherPos,
            a0: rat(1, 2),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A4_quartic_pos_a1_3",
            kind: Wz2DKernelKind::QuarticKoecherPos,
            a0: rat(1, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 30),
            r_t: rat(1, 30),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A4_quartic_pos_a2_3",
            kind: Wz2DKernelKind::QuarticKoecherPos,
            a0: rat(2, 3),
            ms: 4,
            mt: 3,
            r_s: rat(1, 25),
            r_t: rat(1, 25),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 4,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
        Instance6ASpec {
            id: "6A4_quartic_pos_a2",
            kind: Wz2DKernelKind::QuarticKoecherPos,
            a0: rat(2, 1),
            ms: 4,
            mt: 3,
            r_s: rat(1, 20),
            r_t: rat(1, 20),
            n_start_idx: 2,
            k_alpha: rat(2, 1),
            k_shift: 6,
            k_start_idx: 0,
            stage4_upgrade: false,
        },
    ];

    type Row6AOut = (Value, usize, usize, Option<(String, Vec<Vec<f64>>)>);
    let results: Vec<Result<Row6AOut, String>> = specs
        .par_iter()
        .map(|spec| -> Result<_, String> {
            let n_majorant = TailMajorant::Geometric {
                axis: TailAxis::N,
                s0: spec.r_s.clone(),
                t0: spec.r_t.clone(),
                ratio: spec.kind.certified_r_n(),
                start_index: spec.n_start_idx,
            };
            let k_majorant = TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: spec.r_s.clone(),
                t0: spec.r_t.clone(),
                alpha: spec.k_alpha.clone(),
                shift: spec.k_shift,
                start_index: spec.k_start_idx,
            };
            let built = build_2d_pair(spec.kind, spec.ms, spec.mt, &spec.a0, n_majorant.clone())
                .map_err(|e| format!("{e}"))?;
            let sum_cert = TwoIndexDeformedSumCert {
                wz_cert: built.wz_cert.clone(),
                boundary: TwoIndexWzBoundaryCert {
                    r_s: spec.r_s.clone(),
                    r_t: spec.r_t.clone(),
                    n_majorant: n_majorant.clone(),
                    k_majorant: k_majorant.clone(),
                },
            };

            let verdict = verify_two_index_deformed_sum(&sum_cert)
                .map_err(|e| format!("6A {} failed verify_two_index_deformed_sum: {e}", spec.id))?;

            let (alpha_str, margin_str) = match &verdict.k_decay {
                VerifiedKDecay::Raabe {
                    alpha,
                    horizontal_decay_margin,
                    ..
                } => (
                    alpha.to_string(),
                    horizontal_decay_margin
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_else(|| "none".to_string()),
                ),
                VerifiedKDecay::Geometric { ratio, .. } => {
                    (format!("geom({ratio})"), "inf".to_string())
                }
            };

            // Verify high-order harmonic goals at order t^3 (e.g. [s^2 t^3], [s^4 t^3])
            // on `a0 = 1` instances to confirm exact symbolic extraction at (max_s=4, max_t=3).
            let mut goals_verified = 0usize;
            if spec.a0 == rat(1, 1) {
                let mut wz_k = built.wz_cert.clone();
                wz_k.tail_majorant = Some(k_majorant.clone());
                let u0_k = built
                    .extra_num_k
                    .eval(0, 0)
                    .map_err(|e| format!("{e}"))?
                    .div(&built.extra_den_k.eval(0, 0).map_err(|e| format!("{e}"))?)
                    .map_err(|e| format!("{e}"))?;
                let mut rf0_k = BivSeries::one(spec.ms, spec.mt).map_err(|e| format!("{e}"))?;
                for f in &built.factors_k {
                    rf0_k = rf0_k
                        .mul(
                            &f.eval_raw(spec.ms, spec.mt, 0)
                                .map_err(|e| format!("{e}"))?,
                        )
                        .map_err(|e| format!("{e}"))?;
                }
                let b_k = u0_k.mul(&rf0_k).map_err(|e| format!("{e}"))?;

                for &(es, et) in &[(0usize, 3usize), (2, 3), (4, 3)] {
                    let hp = extract_harmonic_poly(spec.ms, spec.mt, &built.factors_k, es, et)
                        .map_err(|e| format!("{e}"))?;
                    let exp_c = b_k.coeff(es, et).cloned().ok_or("missing boundary coeff")?;
                    let goal = DeformedHarmonicGoal {
                        extract_s: es,
                        extract_t: et,
                        axis: TailAxis::K,
                        rising_factors: built.factors_k.clone(),
                        extra_num: built.extra_num_k.clone(),
                        extra_den: built.extra_den_k.clone(),
                        expected_harmonic_poly: hp,
                        boundary_binding: BoundaryBinding::InitialSummandF,
                        boundary_series: b_k.clone(),
                        expected_boundary_coeff: exp_c,
                    };
                    verify_deformed_harmonic_goal(&wz_k, &goal)
                        .map_err(|e| format!("6A {} K-goal ({es},{et}) failed: {e}", spec.id))?;
                    goals_verified += 1;
                }

                if built.is_positive_n {
                    let u0_n = built
                        .extra_num_n
                        .eval(0, 0)
                        .map_err(|e| format!("{e}"))?
                        .div(&built.extra_den_n.eval(0, 0).map_err(|e| format!("{e}"))?)
                        .map_err(|e| format!("{e}"))?;
                    let mut rf0_n = BivSeries::one(spec.ms, spec.mt).map_err(|e| format!("{e}"))?;
                    for f in &built.factors_n {
                        rf0_n = rf0_n
                            .mul(
                                &f.eval_raw(spec.ms, spec.mt, 0)
                                    .map_err(|e| format!("{e}"))?,
                            )
                            .map_err(|e| format!("{e}"))?;
                    }
                    let f00 = u0_n.mul(&rf0_n).map_err(|e| format!("{e}"))?;
                    let r00 = built
                        .wz_cert
                        .cert_num
                        .eval(0, 0)
                        .map_err(|e| format!("{e}"))?
                        .div(
                            &built
                                .wz_cert
                                .cert_den
                                .eval(0, 0)
                                .map_err(|e| format!("{e}"))?,
                        )
                        .map_err(|e| format!("{e}"))?;
                    let g00 = r00.mul(&f00).map_err(|e| format!("{e}"))?;

                    for &(es, et) in &[(0usize, 3usize), (2, 3), (4, 3)] {
                        let hp = extract_harmonic_poly(spec.ms, spec.mt, &built.factors_n, es, et)
                            .map_err(|e| format!("{e}"))?;
                        let exp_c = g00.coeff(es, et).cloned().ok_or("missing boundary coeff")?;
                        let goal = DeformedHarmonicGoal {
                            extract_s: es,
                            extract_t: et,
                            axis: TailAxis::N,
                            rising_factors: built.factors_n.clone(),
                            extra_num: built.extra_num_n.clone(),
                            extra_den: built.extra_den_n.clone(),
                            expected_harmonic_poly: hp,
                            boundary_binding: BoundaryBinding::InitialCertG,
                            boundary_series: g00.clone(),
                            expected_boundary_coeff: exp_c,
                        };
                        verify_deformed_harmonic_goal(&built.wz_cert, &goal).map_err(|e| {
                            format!("6A {} N-goal ({es},{et}) failed: {e}", spec.id)
                        })?;
                        goals_verified += 1;
                    }
                }
            }

            // 5 negative mutations per verified TwoIndexDeformedSumCert (must reject all 5).
            let mut mut_rej = 0usize;

            // M1: r_N too tight (below true limiting ratio rho_n).
            let mut m1 = sum_cert.clone();
            m1.boundary.n_majorant = TailMajorant::Geometric {
                axis: TailAxis::N,
                s0: spec.r_s.clone(),
                t0: spec.r_t.clone(),
                ratio: spec.kind.tight_bad_r_n(),
                start_index: spec.n_start_idx,
            };
            if verify_two_index_deformed_sum(&m1).is_err() {
                mut_rej += 1;
            }

            // M2: Fake larger Raabe alpha above true asymptotic decay exponent.
            let mut m2 = sum_cert.clone();
            m2.boundary.k_majorant = TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: spec.r_s.clone(),
                t0: spec.r_t.clone(),
                alpha: spec.kind.fake_large_alpha(),
                shift: spec.k_shift,
                start_index: spec.k_start_idx,
            };
            if verify_two_index_deformed_sum(&m2).is_err() {
                mut_rej += 1;
            }

            // M3: Corrupted [s^1 t^1] coefficient in p_n.
            let mut m3 = sum_cert.clone();
            if let Some(first_term) = m3.wz_cert.p_n.terms.first_mut() {
                first_term.coeff.coeffs[1][1] += rat(1, 1);
            }
            if verify_two_index_deformed_sum(&m3).is_err() {
                mut_rej += 1;
            }

            // M4: Swapped axis on n_majorant (TailAxis::K instead of TailAxis::N).
            let mut m4 = sum_cert.clone();
            m4.boundary.n_majorant = TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: spec.r_s.clone(),
                t0: spec.r_t.clone(),
                ratio: spec.kind.certified_r_n(),
                start_index: spec.n_start_idx,
            };
            if verify_two_index_deformed_sum(&m4).is_err() {
                mut_rej += 1;
            }

            // M5: Polydisc coverage violation (n_majorant.s0 < boundary.r_s).
            let mut m5 = sum_cert.clone();
            m5.boundary.n_majorant = TailMajorant::Geometric {
                axis: TailAxis::N,
                s0: &spec.r_s / rat(2, 1),
                t0: spec.r_t.clone(),
                ratio: spec.kind.certified_r_n(),
                start_index: spec.n_start_idx,
            };
            if verify_two_index_deformed_sum(&m5).is_err() {
                mut_rej += 1;
            }

            if mut_rej != 5 {
                return Err(format!(
                    "6A {} accepted a negative mutation ({mut_rej}/5 rejected)",
                    spec.id
                ));
            }

            // Compute heuristic f64 partial sum for selected numeric cross-checks only.
            let numeric_grid = if matches!(
                spec.id,
                "6A1_koecher_a1"
                    | "6A1_koecher_a1_3"
                    | "6A1_koecher_a2_3"
                    | "6A2_cubic_alt_a1_3"
                    | "6A2_cubic_alt_a2_3"
                    | "6A3_cubic_pos_a1"
                    | "6A4_quartic_pos_a1"
            ) {
                let u0 = built
                    .extra_num_k
                    .eval(0, 0)
                    .map_err(|e| format!("{e}"))?
                    .div(&built.extra_den_k.eval(0, 0).map_err(|e| format!("{e}"))?)
                    .map_err(|e| format!("{e}"))?;
                let mut rf0 = BivSeries::one(spec.ms, spec.mt).map_err(|e| format!("{e}"))?;
                for f in &built.factors_k {
                    rf0 = rf0
                        .mul(
                            &f.eval_raw(spec.ms, spec.mt, 0)
                                .map_err(|e| format!("{e}"))?,
                        )
                        .map_err(|e| format!("{e}"))?;
                }
                let f00 = u0.mul(&rf0).map_err(|e| format!("{e}"))?;
                let n_terms = match spec.kind {
                    Wz2DKernelKind::QuarticKoecherPos => 14,
                    Wz2DKernelKind::AsymCubicAlt | Wz2DKernelKind::AsymCubicPos => 20,
                    Wz2DKernelKind::KoecherAperyAlt => 24,
                };
                let grid = eval_2d_wz_rhs_sum_f64(&built.wz_cert, &f00, n_terms)
                    .map_err(|e| format!("{e}"))?;
                Some((spec.id.to_string(), grid))
            } else {
                None
            };

            let row = json!({
                "id": spec.id,
                "family": spec.kind.code(),
                "stage4_upgrade": spec.stage4_upgrade,
                "a0": spec.a0.to_string(),
                "ring": format!("Q[s, t]/(s^{}, t^{})", spec.ms + 1, spec.mt + 1),
                "polydisc": format!("|s| <= {}, |t| <= {}", spec.r_s, spec.r_t),
                "limiting_rho_n": spec.kind.limiting_rho_n().to_string(),
                "certified_r_N": verdict.n_ratio.to_string(),
                "n_contraction_start": verdict.n_contraction_start,
                "k_raabe_alpha": alpha_str,
                "k_raabe_shift": spec.k_shift,
                "cert_k_growth_dG": verdict.cert_k_growth,
                "cert_den_k_deg_d0": verdict.cert_den_k_deg_at_n_start,
                "cert_den_k_deg_d_all": verdict.cert_den_k_deg_all,
                "alpha_minus_dG_margin": margin_str,
                "high_order_t3_goals_verified": goals_verified,
                "mutations_rejected": mut_rej,
                "evidence": "proved",
            });

            Ok((row, goals_verified, mut_rej, numeric_grid))
        })
        .collect();

    let mut verified_rows = Vec::new();
    let mut total_goals = 0usize;
    let mut total_mut_rej = 0usize;
    let mut numeric_grids: BTreeMap<String, Vec<Vec<f64>>> = BTreeMap::new();

    for item in results {
        let (row, g_cnt, m_cnt, num_grid) = item?;
        verified_rows.push(row);
        total_goals += g_cnt;
        total_mut_rej += m_cnt;
        if let Some((k, v)) = num_grid {
            numeric_grids.insert(k, v);
        }
    }

    // 2 global boundary soundness traps: non-vanishing horizontal boundary (d_G == alpha)
    // and non-vanishing vertical boundary (sum_k F(N, k) = (N+2)/(N+1) -> 1) must both be rejected.
    let mut global_traps_rejected = 0usize;
    {
        let (ms, mt) = (2usize, 2usize);
        // Trap 1: F(n, k) = 2^(-n) / ((k+1)(k+2)), G_bad(n, k) = 2^(-n-1)*(k+2)/(k+1) (d_G = 2 == alpha).
        let k2 = nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            rat(2, 1),
            rat(0, 1),
            rat(0, 1),
        )?;
        let sharp_num = nk_mul(&k2, &k2)?;
        let k_maj = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(2, 1),
            shift: 3,
            start_index: 0,
        };
        let n_maj = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(1, 2),
            start_index: 0,
        };
        let trap1 = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n: nk_const(ms, mt, rat(1, 1))?,
                q_n: nk_const(ms, mt, rat(2, 1))?,
                p_k: nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    rat(1, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                q_k: nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    rat(3, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                cert_num: sharp_num,
                cert_den: nk_const(ms, mt, rat(2, 1))?,
                tail_majorant: Some(k_maj.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant: n_maj,
                k_majorant: k_maj,
            },
        };
        if verify_two_index_deformed_sum(&trap1).is_err() {
            global_traps_rejected += 1;
        }

        // Trap 2: Non-vanishing vertical boundary F(n,k) = ((n+2)/(n+1))/((k+1)(k+2)).
        let n2 = nk_linear(
            ms,
            mt,
            rat(1, 1),
            rat(0, 1),
            rat(2, 1),
            rat(0, 1),
            rat(0, 1),
        )?;
        let q_n2 = nk_mul(&n2, &n2)?;
        let k_maj2 = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };
        let trap2 = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n: nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(3, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(1, 1),
                        rat(0, 1),
                        rat(1, 1),
                        rat(0, 1),
                        rat(0, 1),
                    )?,
                )?,
                q_n: q_n2.clone(),
                p_k: nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    rat(1, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                q_k: nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    rat(3, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                cert_num: nk_linear(
                    ms,
                    mt,
                    rat(0, 1),
                    rat(1, 1),
                    rat(2, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                cert_den: q_n2,
                tail_majorant: Some(k_maj2.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant: TailMajorant::Geometric {
                    axis: TailAxis::N,
                    s0: rat(1, 5),
                    t0: rat(1, 5),
                    ratio: rat(9, 10),
                    start_index: 0,
                },
                k_majorant: k_maj2,
            },
        };
        if verify_two_index_deformed_sum(&trap2).is_err() {
            global_traps_rejected += 1;
        }
    }
    if global_traps_rejected != 2 {
        return Err("6A global boundary soundness trap accepted".into());
    }
    total_mut_rej += global_traps_rejected;

    // Heuristic `numeric` cross-checks for higher-order t^3 evaluations and Dirichlet L(m, chi_{-3}).
    let mut numeric_crosschecks = Vec::new();
    let digit_acc = |approx: f64, exact: f64| -> String {
        let rel = ((approx - exact) / exact.abs().max(1e-30)).abs();
        let d = if rel == 0.0 {
            16.0
        } else {
            (-rel.log10()).min(16.0)
        };
        format!("{d:.2}")
    };

    if let Some(g) = numeric_grids.get("6A1_koecher_a1") {
        // F(0, k; s, t) = 1/((k+1+t)((k+1+t)^2 - s^2))
        // [s^(2p) t^q] = (-1)^q * C(2p + q + 2, q) * zeta(2p + q + 3)
        for &(p_half, q, label) in &[
            (0usize, 3usize, "-10*zeta(6)"),
            (1, 3, "-35*zeta(8)"),
            (2, 3, "-84*zeta(10)"),
        ] {
            let s_ord = 2 * p_half;
            let sign = if q % 2 == 0 { 1.0 } else { -1.0 };
            let binom = binomial_bigint(s_ord + q + 2, q).to_f64().unwrap_or(1.0);
            let target = sign * binom * ref_zeta_f64(s_ord + q + 3);
            let val = g[s_ord][q];
            numeric_crosschecks.push(json!({
                "source": "6A1_koecher_a1 (N=24)",
                "order": format!("[s^{s_ord} t^{q}]"),
                "analytic_target": label,
                "numeric_value": format!("{val:.12}"),
                "digits": digit_acc(val, target),
                "evidence": "numeric",
            }));
        }
    }
    if let Some(g) = numeric_grids.get("6A4_quartic_pos_a1") {
        for &(p_half, q, label) in &[
            (0usize, 3usize, "-10*zeta(6)"),
            (1, 3, "-35*zeta(8)"),
            (2, 3, "-84*zeta(10)"),
        ] {
            let s_ord = 2 * p_half;
            let sign = if q % 2 == 0 { 1.0 } else { -1.0 };
            let binom = binomial_bigint(s_ord + q + 2, q).to_f64().unwrap_or(1.0);
            let target = sign * binom * ref_zeta_f64(s_ord + q + 3);
            let val = g[s_ord][q];
            numeric_crosschecks.push(json!({
                "source": "6A4_quartic_pos_a1 (N=14)",
                "order": format!("[s^{s_ord} t^{q}]"),
                "analytic_target": label,
                "numeric_value": format!("{val:.12}"),
                "digits": digit_acc(val, target),
                "evidence": "numeric",
            }));
        }
    }
    if let (Some(g1), Some(g2)) = (
        numeric_grids.get("6A1_koecher_a1_3"),
        numeric_grids.get("6A1_koecher_a2_3"),
    ) {
        // Difference a0=1/3 minus a0=2/3 gives 3^(2p+q+3) * (-1)^q * C(2p+q+2, q) * L(2p+q+3, chi_{-3})
        for &(s_ord, q, m, mult, label) in &[
            (0usize, 0usize, 3usize, 27.0_f64, "27*L(3, chi_{-3})"),
            (0, 1, 4, -243.0, "-243*L(4, chi_{-3})"),
            (2, 0, 5, 243.0, "243*L(5, chi_{-3})"),
        ] {
            let val = g1[s_ord][q] - g2[s_ord][q];
            let target = mult * ref_l_chi3_f64(m);
            numeric_crosschecks.push(json!({
                "source": "6A1_koecher(a0=1/3 - a0=2/3, N=24)",
                "order": format!("[s^{s_ord} t^{q}]"),
                "analytic_target": label,
                "numeric_value": format!("{val:.12}"),
                "digits": digit_acc(val, target),
                "evidence": "numeric",
            }));
        }
    }
    if let (Some(g1), Some(g2)) = (
        numeric_grids.get("6A2_cubic_alt_a1_3"),
        numeric_grids.get("6A2_cubic_alt_a2_3"),
    ) {
        // Difference a0=1/3 minus a0=2/3 at [s^0 t^0] gives 9 * L(2, chi_{-3}) at rho = 4/27!
        let val = g1[0][0] - g2[0][0];
        let target = 9.0 * ref_l_chi3_f64(2);
        numeric_crosschecks.push(json!({
            "source": "6A2_cubic_alt(a0=1/3 - a0=2/3, N=20)",
            "order": "[s^0 t^0]",
            "analytic_target": "9*L(2, chi_{-3})",
            "numeric_value": format!("{val:.12}"),
            "digits": digit_acc(val, target),
            "evidence": "numeric",
        }));
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    Ok(json!({
        "family": "Family 6A — Unconditional 2D Deformed WZ Infinite-Sum Equalities",
        "verifier": "verify::deform_series::verify_two_index_deformed_sum",
        "evidence_level": "proved",
        "certs_verified": verified_rows.len(),
        "stage4_upgrades": verified_rows.iter().filter(|r| r["stage4_upgrade"] == json!(true)).count(),
        "additional_variations": verified_rows.iter().filter(|r| r["stage4_upgrade"] == json!(false)).count(),
        "high_order_t3_harmonic_goals_verified": total_goals,
        "mutations_rejected": total_mut_rej,
        "mutations_accepted": 0,
        "elapsed_ms": format!("{elapsed_ms:.1}"),
        "quartic_regrouping_note": "Family 6A-4 satisfies F_4(n, k) = F_1(2n, k) and G_4(n, k) = G_1(2n, k) + G_1(2n + 1, k); limiting ratios are 1/4, 4/27, 1/16 while certified uniform geometric upper bounds r_N are 1/2, 1/3, 1/8.",
        "certificates": verified_rows,
        "numeric_crosschecks": numeric_crosschecks,
    }))
}

// ============================================================================
// FAMILY 6B: Exact `Proved` Higher-Power Fuss-Catalan Series Evaluations
// ============================================================================

fn build_exact_binomial_cert(
    p: usize,
    u0: BigRational,
    terms: Vec<BinomialPowerTerm>,
    interval_tol: Option<u32>,
) -> discover::Result<ExactBinomialSeriesLiftCert> {
    let one_minus_u0 = BigRational::one() - &u0;
    let z0 = &u0 * one_minus_u0.pow((p - 1) as i32);
    let max_j = terms.iter().map(|t| t.j).max().ok_or("empty terms")?;

    // Exact closed-form partial fraction coefficients in s = 1 - u:
    //   c_log = -p * sum_r w_r
    //   a_k   = (sum_{r: j_r > k} w_r - (p - 1) * sum_{r: j_r == k} w_r) / k
    let mut sum_w = BigRational::zero();
    for t in &terms {
        sum_w += &t.weight;
    }
    let log_coeff = -rat_usize(p) * sum_w;

    let mut pole_coeffs = vec![BigRational::zero(); max_j];
    let pm1 = rat_usize(p - 1);
    for t in &terms {
        for (idx, slot) in pole_coeffs.iter_mut().enumerate().take(t.j - 1) {
            let k = idx + 1;
            *slot += &t.weight / rat_usize(k);
        }
        pole_coeffs[t.j - 1] -= &pm1 * &t.weight / rat_usize(t.j);
    }

    let inv_s0 = one_minus_u0.recip();
    let mut inv_pow = inv_s0.clone();
    let mut q_u0 = BigRational::zero();
    let mut q_0 = BigRational::zero();
    for a_k in &pole_coeffs {
        q_0 += a_k;
        q_u0 += a_k * &inv_pow;
        inv_pow *= &inv_s0;
    }
    let claimed_rational = q_u0 - q_0;

    Ok(ExactBinomialSeriesLiftCert {
        p,
        u0,
        z0,
        terms,
        pole_coeffs,
        log_coeff: log_coeff.clone(),
        claimed_rational,
        claimed_log_coeff: log_coeff,
        interval_check_log10_tol: interval_tol,
    })
}

fn run_family_6b_exact_fuss_catalan() -> discover::Result<Value> {
    let t0 = Instant::now();

    // Rich catalog across p in {3, 4, 5, 6} at exact rational u0 in (0, 1/p):
    let points_by_p: Vec<(usize, Vec<BigRational>)> = vec![
        (3, vec![rat(1, 4), rat(1, 5), rat(1, 6)]),
        (4, vec![rat(1, 5), rat(1, 6), rat(1, 8)]),
        (5, vec![rat(1, 6), rat(1, 8), rat(1, 10)]),
        (6, vec![rat(1, 7), rat(1, 8), rat(1, 10)]),
    ];

    struct Task6B {
        p: usize,
        u0: BigRational,
        kind_label: String,
        terms: Vec<BinomialPowerTerm>,
    }

    let mut tasks: Vec<Task6B> = Vec::new();
    for (p, u_list) in &points_by_p {
        let p = *p;
        for u0 in u_list {
            // Pure-rational multi-shift combinations (sum w_r = 0 => c_log = 0):
            let pure_combos: Vec<(String, Vec<(usize, i64)>)> = vec![
                ("pure_rat_j2_m_j1".to_string(), vec![(2, 1), (1, -1)]),
                ("pure_rat_j3_m_j1".to_string(), vec![(3, 1), (1, -1)]),
                (
                    format!("pure_rat_j{}_m_j1", p + 1),
                    vec![(p + 1, 1), (1, -1)],
                ),
                (
                    "pure_rat_3term_diff2_j3_j2_j1".to_string(),
                    vec![(3, 1), (2, -2), (1, 1)],
                ),
            ];
            for (label, raw) in pure_combos {
                let terms = raw
                    .into_iter()
                    .map(|(j, w)| BinomialPowerTerm {
                        j,
                        weight: rat(w, 1),
                    })
                    .collect();
                tasks.push(Task6B {
                    p,
                    u0: u0.clone(),
                    kind_label: label,
                    terms,
                });
            }

            // Single-logarithm evaluations (c_log != 0): j in {1, 2, 3, 4} + multi-shift (2*j2 - j1).
            for j in 1..=4usize {
                tasks.push(Task6B {
                    p,
                    u0: u0.clone(),
                    kind_label: format!("single_log_j{j}"),
                    terms: vec![BinomialPowerTerm {
                        j,
                        weight: rat(1, 1),
                    }],
                });
            }
            tasks.push(Task6B {
                p,
                u0: u0.clone(),
                kind_label: "single_log_multishift_2j2_m_j1".to_string(),
                terms: vec![
                    BinomialPowerTerm {
                        j: 2,
                        weight: rat(2, 1),
                    },
                    BinomialPowerTerm {
                        j: 1,
                        weight: rat(-1, 1),
                    },
                ],
            });
        }
    }

    let results: Vec<Result<(Value, bool, usize), String>> = tasks
        .par_iter()
        .map(|task| -> Result<_, String> {
            let cert =
                build_exact_binomial_cert(task.p, task.u0.clone(), task.terms.clone(), Some(20))
                    .map_err(|e| format!("{e}"))?;
            let res = verify_exact_binomial_series_lift(&cert).map_err(|e| {
                format!(
                    "6B p={} u0={} {} failed: {e}",
                    task.p, task.u0, task.kind_label
                )
            })?;
            if res.evidence != EvidenceLevel::Proved || !res.interval_checked {
                return Err(format!(
                    "6B p={} u0={} {} unexpected verdict",
                    task.p, task.u0, task.kind_label
                ));
            }

            // 5 negative mutations per verified cert (0 accepted).
            let mut base_no_int = cert.clone();
            base_no_int.interval_check_log10_tol = None;
            let mut mut_rej = 0usize;

            // M1: wrong claimed_rational
            let mut m1 = base_no_int.clone();
            m1.claimed_rational += rat(1, 100);
            if verify_exact_binomial_series_lift(&m1).is_err() {
                mut_rej += 1;
            }

            // M2: wrong claimed_log_coeff
            let mut m2 = base_no_int.clone();
            m2.claimed_log_coeff += rat(1, 1);
            if verify_exact_binomial_series_lift(&m2).is_err() {
                mut_rej += 1;
            }

            // M3: wrong z0
            let mut m3 = base_no_int.clone();
            m3.z0 += rat(1, 1000);
            if verify_exact_binomial_series_lift(&m3).is_err() {
                mut_rej += 1;
            }

            // M4: u0 >= 1/p (on branch boundary u0 = 1/p)
            let mut m4 = base_no_int.clone();
            let u_bad = rat(1, task.p as i64);
            let s_bad = BigRational::one() - &u_bad;
            m4.u0 = u_bad.clone();
            m4.z0 = u_bad * s_bad.pow((task.p - 1) as i32);
            if verify_exact_binomial_series_lift(&m4).is_err() {
                mut_rej += 1;
            }

            // M5: mutated pole_coeffs[0]
            let mut m5 = base_no_int;
            if let Some(first) = m5.pole_coeffs.first_mut() {
                *first += rat(1, 1);
            }
            if verify_exact_binomial_series_lift(&m5).is_err() {
                mut_rej += 1;
            }

            if mut_rej != 5 {
                return Err(format!(
                    "6B p={} u0={} {} accepted a mutation ({mut_rej}/5)",
                    task.p, task.u0, task.kind_label
                ));
            }

            let terms_str: Vec<String> = task
                .terms
                .iter()
                .map(|t| format!("(j={}, w={})", t.j, t.weight))
                .collect();
            let poles_str: Vec<String> = cert.pole_coeffs.iter().map(ToString::to_string).collect();

            let row = json!({
                "p": res.p,
                "u0": res.u0.to_string(),
                "z0": res.z0.to_string(),
                "contraction_ratio_rho": res.contraction_ratio.to_string(),
                "kind": task.kind_label,
                "terms": terms_str,
                "pole_coeffs": poles_str,
                "rational_part": res.rational_part.to_string(),
                "log_coeff": res.log_coeff.to_string(),
                "is_pure_rational": res.is_pure_rational,
                "max_power_K": res.max_power,
                "interval_checked_1e20": res.interval_checked,
                "mutations_rejected": mut_rej,
                "evidence": "proved",
            });

            Ok((row, res.is_pure_rational, mut_rej))
        })
        .collect();

    let mut rows = Vec::with_capacity(results.len());
    let mut pure_rat_count = 0usize;
    let mut single_log_count = 0usize;
    let mut total_mut_rej = 0usize;
    for item in results {
        let (row, is_pure, m_rej) = item?;
        if is_pure {
            pure_rat_count += 1;
        } else {
            single_log_count += 1;
        }
        total_mut_rej += m_rej;
        rows.push(row);
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    Ok(json!({
        "family": "Family 6B — Exact Proved Higher-Power Fuss-Catalan Hypergeometric Series Evaluations",
        "verifier": "verify::fuss_catalan::verify_exact_binomial_series_lift",
        "evidence_level": "proved",
        "certs_verified": rows.len(),
        "pure_rational_certs": pure_rat_count,
        "single_log_certs": single_log_count,
        "interval_checks_1e20_passed": rows.len(),
        "mutations_rejected": total_mut_rej,
        "mutations_accepted": 0,
        "elapsed_ms": format!("{elapsed_ms:.1}"),
        "evaluations": rows,
    }))
}

// ============================================================================
// FAMILY 6C: Depth-3 & Depth-4 Iterated Parametric Bauer-Muir PCFs
// ============================================================================

fn biv(rows: &[&[i64]]) -> discover::Result<BivPoly> {
    BivPoly::from_i64_grid(rows).map_err(|e| format!("biv: {e}").into())
}

fn uni_trim(mut p: Vec<BigRational>) -> Vec<BigRational> {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

fn uni_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigRational::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] += ca * cb;
            }
        }
    }
    uni_trim(out)
}

fn uni_sub(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let len = a.len().max(b.len());
    let mut out = vec![BigRational::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] -= c;
    }
    uni_trim(out)
}

fn uni_div_rem(
    num: &[BigRational],
    den: &[BigRational],
) -> Option<(Vec<BigRational>, Vec<BigRational>)> {
    let mut rem = uni_trim(num.to_vec());
    let d = uni_trim(den.to_vec());
    if d.is_empty() {
        return None;
    }
    if rem.len() < d.len() {
        return Some((Vec::new(), rem));
    }
    let d_deg = d.len() - 1;
    let d_lc = d[d_deg].clone();
    let mut q = vec![BigRational::zero(); rem.len() - d_deg];
    while rem.len() >= d.len() {
        let r_deg = rem.len() - 1;
        let shift = r_deg - d_deg;
        let factor = &rem[r_deg] / &d_lc;
        q[shift] = factor.clone();
        for (i, dc) in d.iter().enumerate() {
            rem[shift + i] -= &factor * dc;
        }
        rem = uni_trim(rem);
    }
    Some((uni_trim(q), rem))
}

fn uni_div_exact(num: &[BigRational], den: &[BigRational]) -> Option<Vec<BigRational>> {
    let (q, r) = uni_div_rem(num, den)?;
    if r.is_empty() { Some(q) } else { None }
}

fn uni_monic(p: &[BigRational]) -> Vec<BigRational> {
    let t = uni_trim(p.to_vec());
    let Some(lc) = t.last() else {
        return Vec::new();
    };
    let inv = lc.recip();
    t.into_iter().map(|c| c * &inv).collect()
}

fn uni_gcd(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let mut x = uni_monic(a);
    let mut y = uni_monic(b);
    while !y.is_empty() {
        let Some((_, r)) = uni_div_rem(&x, &y) else {
            break;
        };
        x = y;
        y = uni_monic(&r);
    }
    uni_monic(&x)
}

fn uni_lcm(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let a = uni_trim(a.to_vec());
    let b = uni_trim(b.to_vec());
    if a.is_empty() {
        return b;
    }
    if b.is_empty() {
        return a;
    }
    let g = uni_gcd(&a, &b);
    let Some(a_div_g) = uni_div_exact(&a, &g) else {
        return uni_mul(&a, &b);
    };
    uni_mul(&a_div_g, &b)
}

/// Normalize a non-zero polynomial in `Q[p]` to a primitive integer polynomial with
/// positive leading coefficient.
fn uni_primitive_int(p: &[BigRational]) -> Vec<BigRational> {
    let t = uni_trim(p.to_vec());
    if t.is_empty() {
        return Vec::new();
    }
    let mut denom_lcm = BigInt::one();
    for c in &t {
        denom_lcm = denom_lcm.lcm(c.denom());
    }
    let mut ints: Vec<BigInt> = t
        .iter()
        .map(|c| c.numer() * (&denom_lcm / c.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return Vec::new();
    }
    let lead_neg = ints.last().is_some_and(Signed::is_negative);
    let div = if lead_neg { -g } else { g };
    for x in &mut ints {
        *x = &*x / &div;
    }
    ints.into_iter().map(BigRational::from_integer).collect()
}

fn biv_div_exact(dividend: &BivPoly, divisor: &BivPoly) -> Option<BivPoly> {
    if divisor.is_zero() {
        return None;
    }
    if dividend.is_zero() {
        return Some(BivPoly::zero());
    }
    let mut rem = dividend.coeffs.clone();
    while rem.last().is_some_and(Vec::is_empty) {
        rem.pop();
    }
    let mut d = divisor.coeffs.clone();
    while d.last().is_some_and(Vec::is_empty) {
        d.pop();
    }
    if rem.len() < d.len() {
        return None;
    }
    let d_deg = d.len() - 1;
    let d_lc = &d[d_deg];
    let mut q: Vec<Vec<BigRational>> = vec![Vec::new(); rem.len() - d_deg];
    while rem.len() >= d.len() {
        let r_deg = rem.len() - 1;
        let shift = r_deg - d_deg;
        let factor = uni_div_exact(&rem[r_deg], d_lc)?;
        q[shift] = factor.clone();
        for (i, d_row) in d.iter().enumerate() {
            let prod = uni_mul(&factor, d_row);
            rem[shift + i] = uni_sub(&rem[shift + i], &prod);
        }
        while rem.last().is_some_and(Vec::is_empty) {
            rem.pop();
        }
    }
    if rem.is_empty() {
        BivPoly::from_coeffs(q).ok()
    } else {
        None
    }
}

fn find_convergence_cert(pcf: &ParametricPcf, min_n0: i64) -> Option<ParametricConvergenceCert> {
    let pair_clear = (pcf.max_override_idx() + 2) as i64;
    let start_n0 = min_n0.max(2);
    let mut n0_candidates: Vec<i64> = (start_n0..=14).collect();
    if !n0_candidates.contains(&pair_clear) && pair_clear >= start_n0 {
        n0_candidates.push(pair_clear);
    }
    n0_candidates.sort_unstable();
    n0_candidates.dedup();

    for &n0 in &n0_candidates {
        for &(en, ed) in &[(1i64, 8i64), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::PositiveRatioBound {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    for &n0 in &n0_candidates {
        for &(en, ed) in &[(1i64, 1i64), (1, 2), (1, 4), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::BauerMuirContraction {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    for n0 in min_n0.max(1)..=12 {
        for &(dn, dd) in &[(1i64, 2i64), (1, 4), (1, 10)] {
            let c = ParametricConvergenceCert::WorpitzkyPringsheim {
                n0,
                delta: rat(dn, dd),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    None
}

fn with_updated_convergence(
    cert: &ParametricPcfCert,
    conv: ParametricConvergenceCert,
) -> ParametricPcfCert {
    match cert.clone() {
        ParametricPcfCert::EulerDirect { c0, u, v, .. } => ParametricPcfCert::EulerDirect {
            c0,
            u,
            v,
            convergence: conv,
        },
        ParametricPcfCert::BauerMuir {
            source,
            source_cert,
            w,
            prefix_scales,
            ..
        } => ParametricPcfCert::BauerMuir {
            source,
            source_cert,
            w,
            prefix_scales,
            convergence: conv,
        },
        ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale,
            ..
        } => ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale,
            convergence: conv,
        },
    }
}

/// Exact Bauer-Muir step solver with automatic `Q[p]` GCD/LCM `prefix_scales` and
/// arbitrary `a_overrides`/`b_overrides`. Independently verified by `verify_parametric_pcf`.
fn apply_bauer_muir_with_scales(
    source: &ParametricPcf,
    source_cert: &ParametricPcfCert,
    w: &BivPoly,
) -> Result<(ParametricPcf, ParametricPcfCert), String> {
    let w_prev = w.shift_n(-1).map_err(|e| format!("{e}"))?;
    let w_prev2 = w.shift_n(-2).map_err(|e| format!("{e}"))?;
    let b_plus_w = source.b.add(w);
    let phi = source
        .a
        .sub(&w_prev.mul(&b_plus_w).map_err(|e| format!("{e}"))?);
    if phi.is_zero() {
        return Err("phi(n, p) is identically zero".to_string());
    }
    let phi_prev = phi.shift_n(-1).map_err(|e| format!("{e}"))?;
    let src_a_prev = source.a.shift_n(-1).map_err(|e| format!("{e}"))?;

    let rhs_a = src_a_prev.mul(&phi).map_err(|e| format!("{e}"))?;
    let new_a = biv_div_exact(&rhs_a, &phi_prev)
        .ok_or_else(|| "phi(n-1, p) does not divide a(n-1, p)*phi(n, p)".to_string())?;
    let rhs_b = b_plus_w
        .mul(&phi_prev)
        .map_err(|e| format!("{e}"))?
        .sub(&w_prev2.mul(&phi).map_err(|e| format!("{e}"))?);
    let new_b = biv_div_exact(&rhs_b, &phi_prev)
        .ok_or_else(|| "phi(n-1, p) does not divide b_num(n, p)".to_string())?;

    let w0 = w.eval_n_biv(0).map_err(|e| format!("{e}"))?;
    let new_b0 = source.b0.add(&w0);

    let max_src_ov = source.max_override_idx();
    let explicit_end = max_src_ov + 2;

    // Exact phi_k(p) for k = 1..=explicit_end.
    let mut phi_p: Vec<Vec<BigRational>> = Vec::with_capacity(explicit_end + 1);
    phi_p.push(Vec::new()); // slot 0 unused
    for k in 1..=explicit_end {
        let pk = if k <= max_src_ov {
            let src_ak = source.eval_a_biv(k).map_err(|e| format!("{e}"))?;
            let src_bk = source.eval_b_biv(k).map_err(|e| format!("{e}"))?;
            let wk_prev = w.eval_n_biv(k as i64 - 1).map_err(|e| format!("{e}"))?;
            let wk = w.eval_n_biv(k as i64).map_err(|e| format!("{e}"))?;
            let val = src_ak.sub(&wk_prev.mul(&src_bk.add(&wk)).map_err(|e| format!("{e}"))?);
            if !val.is_nonzero_from(0, &source.p_min) {
                return Err(format!(
                    "phi_{k}(p) = {val} may vanish for p >= {}",
                    source.p_min
                ));
            }
            val.eval_n(0).coeffs
        } else {
            phi.eval_n(k as i64).coeffs
        };
        phi_p.push(uni_trim(pk));
    }

    // Solve minimal `prefix_scales` c_k(p) for k = 1..=explicit_end:
    // c_1 = 1; for k = 2..=max_src_ov + 1, choose c_k = lcm(denom_a_k, denom_b_k) in Q[p].
    let mut scales: Vec<Vec<BigRational>> = vec![vec![BigRational::one()]; explicit_end + 1];
    let mut a_ov: Vec<(usize, UniPoly)> = Vec::new();
    let mut b_ov: Vec<(usize, UniPoly)> = Vec::new();

    // n = 1
    let a1_p = phi_p[1].clone();
    let b1_p = uni_trim(
        source
            .eval_b_biv(1)
            .map_err(|e| format!("{e}"))?
            .add(&w.eval_n_biv(1).map_err(|e| format!("{e}"))?)
            .eval_n(0)
            .coeffs,
    );
    if UniPoly::from_coeffs(a1_p.clone()) != new_a.eval_n(1) {
        a_ov.push((1, UniPoly::from_coeffs(a1_p)));
    }
    if UniPoly::from_coeffs(b1_p.clone()) != new_b.eval_n(1) {
        b_ov.push((1, UniPoly::from_coeffs(b1_p)));
    }

    let mut prefix_scales: Vec<(usize, UniPoly)> = Vec::new();

    for k in 2..=explicit_end {
        let phi_prev_k = &phi_p[k - 1];
        let phi_k = &phi_p[k];
        let src_a_prev_k = uni_trim(source.a_at(k - 1).coeffs);
        let src_b_k = uni_trim(source.b_at(k).coeffs);
        let wk = uni_trim(w.eval_n(k as i64).coeffs);
        let wk_prev2 = uni_trim(w.eval_n(k as i64 - 2).coeffs);

        // Unscaled numerators divided by phi_{k-1}:
        //   num_a = c_{k-1} * a_{k-1} * phi_k
        //   num_b = (b_k + w(k)) * phi_{k-1} - w(k-2) * phi_k
        let num_a = uni_mul(&uni_mul(&scales[k - 1], &src_a_prev_k), phi_k);
        let bk_plus_wk = {
            let len = src_b_k.len().max(wk.len());
            let mut sum = vec![BigRational::zero(); len];
            for (i, c) in src_b_k.iter().enumerate() {
                sum[i] += c;
            }
            for (i, c) in wk.iter().enumerate() {
                sum[i] += c;
            }
            uni_trim(sum)
        };
        let num_b = uni_sub(
            &uni_mul(&bk_plus_wk, phi_prev_k),
            &uni_mul(&wk_prev2, phi_k),
        );

        let g_a = uni_gcd(&num_a, phi_prev_k);
        let den_a = uni_div_exact(phi_prev_k, &g_a).ok_or("den_a division failed")?;
        let g_b = uni_gcd(&num_b, phi_prev_k);
        let den_b = uni_div_exact(phi_prev_k, &g_b).ok_or("den_b division failed")?;

        let raw_c = uni_lcm(&den_a, &den_b);
        let c_k = if raw_c.len() <= 1 {
            vec![BigRational::one()]
        } else {
            let prim = uni_primitive_int(&raw_c);
            let prim_biv = BivPoly::from_p_poly(&UniPoly::from_coeffs(prim.clone()))
                .map_err(|e| format!("{e}"))?;
            if prim_biv.is_positive_from(0, &source.p_min) {
                prim
            } else if prim_biv.neg().is_positive_from(0, &source.p_min) {
                prim.into_iter().map(|c| -c).collect()
            } else {
                return Err(format!(
                    "prefix_scale c_{k}(p) = {prim_biv} may vanish on p >= {}",
                    source.p_min
                ));
            }
        };

        if c_k != vec![BigRational::one()] {
            prefix_scales.push((k, UniPoly::from_coeffs(c_k.clone())));
        }
        scales[k] = c_k.clone();

        let ak_p = uni_div_exact(&uni_mul(&c_k, &num_a), phi_prev_k)
            .ok_or_else(|| format!("exact a_{k}(p) division failed"))?;
        let bk_p = uni_div_exact(&uni_mul(&c_k, &num_b), phi_prev_k)
            .ok_or_else(|| format!("exact b_{k}(p) division failed"))?;

        let ak_uni = UniPoly::from_coeffs(ak_p);
        let bk_uni = UniPoly::from_coeffs(bk_p);
        if ak_uni != new_a.eval_n(k as i64) {
            a_ov.push((k, ak_uni));
        }
        if bk_uni != new_b.eval_n(k as i64) {
            b_ov.push((k, bk_uni));
        }
    }

    let target = ParametricPcf {
        param: source.param.clone(),
        p_min: source.p_min.clone(),
        b0: new_b0,
        a1: None,
        b1: None,
        a2: None,
        b2: None,
        a_overrides: a_ov,
        b_overrides: b_ov,
        a: new_a,
        b: new_b,
    };

    // Find a valid convergence certificate for target; also allow bumping `source_cert`'s `n0`
    // if needed for `verify_bauer_muir_limit_preserved` (e.g., w_3 = n^2 - 4n needs n0 >= 4,
    // w_4 = n^2 - 6n needs n0 >= 6).
    let target_conv = find_convergence_cert(&target, 2).ok_or_else(|| {
        format!(
            "target failed convergence certification on p >= {} (b_1 = {}, b_2 = {})",
            target.p_min,
            format_unipoly_var(&target.b_at(1), "p"),
            format_unipoly_var(&target.b_at(2), "p"),
        )
    })?;

    // Try with existing source_cert first; if limit preservation fails due to small n0, bump n0.
    let mut candidate_source_certs = vec![source_cert.clone()];
    for bump_n0 in [4i64, 6, 8, 10, 12] {
        if let Some(bumped_conv) = find_convergence_cert(source, bump_n0) {
            let bumped = with_updated_convergence(source_cert, bumped_conv);
            if verify_parametric_pcf(source, &bumped).is_ok() {
                candidate_source_certs.push(bumped);
            }
        }
    }

    let mut last_err = String::new();
    for sc in candidate_source_certs {
        let cert = ParametricPcfCert::BauerMuir {
            source: source.clone(),
            source_cert: Box::new(sc),
            w: w.clone(),
            prefix_scales: prefix_scales.clone(),
            convergence: target_conv.clone(),
        };
        match verify_parametric_pcf(&target, &cert) {
            Ok(()) => return Ok((target, cert)),
            Err(e) => last_err = e.to_string(),
        }
    }

    Err(format!("verify_parametric_pcf failed: {last_err}"))
}

fn build_euler_pcf(
    p_min: BigRational,
    c0: BivPoly,
    u: BivPoly,
    v: BivPoly,
) -> discover::Result<(ParametricPcf, ParametricPcfCert)> {
    let a1 = u.eval_n(1);
    let b1 = v.eval_n(1);
    let v_prev = v.shift_n(-1).map_err(|e| format!("{e}"))?;
    let a = u.mul(&v_prev).map_err(|e| format!("{e}"))?.neg();
    let b = u.add(&v);

    let mut a_overrides = Vec::new();
    let mut b_overrides = Vec::new();
    if a1 != a.eval_n(1) {
        a_overrides.push((1, a1));
    }
    if b1 != b.eval_n(1) {
        b_overrides.push((1, b1));
    }

    let pcf = ParametricPcf {
        param: "p".to_string(),
        p_min,
        b0: c0.clone(),
        a1: None,
        b1: None,
        a2: None,
        b2: None,
        a_overrides,
        b_overrides,
        a,
        b,
    };
    let conv = find_convergence_cert(&pcf, 2).ok_or("failed to certify Euler convergence")?;
    let cert = ParametricPcfCert::EulerDirect {
        c0,
        u,
        v,
        convergence: conv,
    };
    verify_parametric_pcf(&pcf, &cert).map_err(|e| format!("EulerDirect verify failed: {e}"))?;
    Ok((pcf, cert))
}

fn eval_euler_series(
    c0: &BivPoly,
    u: &BivPoly,
    v: &BivPoly,
    p_val: &BigRational,
    terms: usize,
) -> BigRational {
    let mut sum = c0.eval_np(0, p_val);
    let mut term = BigRational::one();
    for j in 1..=terms {
        let uj = u.eval_np(j as i64, p_val);
        let vj = v.eval_np(j as i64, p_val);
        term *= uj / vj;
        sum += &term;
    }
    sum
}

/// Specialize a `ParametricPcf` (with arbitrary finite-prefix overrides up to `override_end - 1`)
/// to a concrete `PcfCandidate` at integer `p_val` for `TrackBRegistry::classify_pcf`.
fn specialize_to_pcf_candidate(
    pcf: &ParametricPcf,
    p_val: i64,
    constant_label: &str,
) -> Option<PcfCandidate> {
    let p_rat = rat(p_val, 1);
    let shift = pcf.override_end().max(1) as usize;
    let a_shifted = pcf.a.shift_n(shift as i64).ok()?.eval_p(&p_rat);
    let b_shifted = pcf.b.shift_n(shift as i64).ok()?.eval_p(&p_rat);

    let mut scale = BigInt::one();
    for c in &b_shifted.coeffs {
        scale = scale.lcm(c.denom());
    }
    for c in &a_shifted.coeffs {
        let mut s = BigInt::one();
        while !(&s * &s % c.denom()).is_zero() {
            s += 1;
        }
        scale = scale.lcm(&s);
    }
    let s_rat = BigRational::from_integer(scale);
    let s2_rat = &s_rat * &s_rat;
    let b_desc: Option<Vec<i64>> = b_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();
    let a_desc: Option<Vec<i64>> = a_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s2_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();

    let mut p_prev = BigRational::one();
    let mut p_curr = pcf.eval_b0(&p_rat);
    let mut q_prev = BigRational::zero();
    let mut q_curr = BigRational::one();
    for n in 1..shift {
        let an = pcf.eval_a(n, &p_rat);
        let bn = pcf.eval_b(n, &p_rat);
        let p_next = &bn * &p_curr + &an * &p_prev;
        let q_next = &bn * &q_curr + &an * &q_prev;
        p_prev = p_curr;
        p_curr = p_next;
        q_prev = q_curr;
        q_curr = q_next;
    }
    let a_s = pcf.eval_a(shift, &p_rat);
    let m_rats = [
        &s_rat * &a_s * &q_prev,
        -&s_rat * &a_s * &p_prev,
        -q_curr,
        p_curr,
    ];
    let mut lcm_d = BigInt::one();
    for r in &m_rats {
        lcm_d = lcm_d.lcm(r.denom());
    }
    let mut m_ints: Vec<BigInt> = m_rats
        .iter()
        .map(|r| r.numer() * (&lcm_d / r.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &m_ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    for x in &mut m_ints {
        *x = &*x / &g;
    }
    let mobius = [
        m_ints[0].to_i64()?,
        m_ints[1].to_i64()?,
        m_ints[2].to_i64()?,
        m_ints[3].to_i64()?,
    ];

    Some(PcfCandidate {
        constant: constant_label.to_string(),
        b_desc: b_desc?,
        a_desc: a_desc?,
        mobius,
        b0_override: None,
    })
}

/// Compute exact scaling-invariant tail ratio vector
/// `[a_{offset + k}(p) / (b_{offset + k}(p) * b_{offset + k - 1}(p)) for k in 1..=13]`
/// directly in `BigRational` (no `i64` overflow, completely independent of constant label and Mobius matrix).
fn exact_tail_ratios(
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

/// Perform 5 targeted negative mutation checks on a verified `BauerMuir` parametric PCF.
fn run_pcf_mutations(
    pcf: &ParametricPcf,
    cert: &ParametricPcfCert,
    label: &str,
) -> discover::Result<usize> {
    let mut mut_rej = 0usize;

    // M1: Mutated finite-prefix override (perturb first a_override or b_override by +1).
    let mut m1 = pcf.clone();
    if let Some((_, poly)) = m1.a_overrides.first_mut() {
        let mut c = poly.coeffs.clone();
        if c.is_empty() {
            c.push(rat(1, 1));
        } else {
            c[0] += rat(1, 1);
        }
        *poly = UniPoly::from_coeffs(c);
    } else if let Some((_, poly)) = m1.b_overrides.first_mut() {
        let mut c = poly.coeffs.clone();
        if c.is_empty() {
            c.push(rat(1, 1));
        } else {
            c[0] += rat(1, 1);
        }
        *poly = UniPoly::from_coeffs(c);
    } else {
        m1.b0 = m1.b0.add(&BivPoly::one());
    }
    if verify_parametric_pcf(&m1, cert).is_err() {
        mut_rej += 1;
    }

    // M2: Mutated `prefix_scales` (perturb existing scale by +1, or inject vanishing scale `p - p_min`).
    let m2_cert = match cert.clone() {
        ParametricPcfCert::BauerMuir {
            source,
            source_cert,
            w,
            mut prefix_scales,
            convergence,
        } => {
            if let Some((_, poly)) = prefix_scales.first_mut() {
                let mut c = poly.coeffs.clone();
                if c.is_empty() {
                    c.push(rat(1, 1));
                } else {
                    c[0] += rat(1, 1);
                }
                *poly = UniPoly::from_coeffs(c);
            } else {
                prefix_scales.push((
                    2,
                    UniPoly::from_coeffs(vec![-pcf.p_min.clone(), BigRational::one()]),
                ));
            }
            ParametricPcfCert::BauerMuir {
                source,
                source_cert,
                w,
                prefix_scales,
                convergence,
            }
        }
        other => other,
    };
    if verify_parametric_pcf(pcf, &m2_cert).is_err() {
        mut_rej += 1;
    }

    // M3: Mutated tail numerator `a(n, p)` (+1).
    let mut m3 = pcf.clone();
    m3.a = m3.a.add(&BivPoly::one());
    if verify_parametric_pcf(&m3, cert).is_err() {
        mut_rej += 1;
    }

    // M4: Mutated tail denominator `b(n, p)` (+1).
    let mut m4 = pcf.clone();
    m4.b = m4.b.add(&BivPoly::one());
    if verify_parametric_pcf(&m4, cert).is_err() {
        mut_rej += 1;
    }

    // M5: Invalid convergence certificate (`BauerMuirContraction` with `eps = 0`).
    let m5_cert = with_updated_convergence(
        cert,
        ParametricConvergenceCert::BauerMuirContraction {
            n0: 2,
            eps: rat(0, 1),
        },
    );
    if verify_parametric_pcf(pcf, &m5_cert).is_err() {
        mut_rej += 1;
    }

    if mut_rej != 5 {
        return Err(
            format!("6C {label} accepted a negative mutation ({mut_rej}/5 rejected)").into(),
        );
    }
    Ok(mut_rej)
}

struct PcfSummaryCtx<'a> {
    euler_c0: &'a BivPoly,
    euler_u: &'a BivPoly,
    euler_v: &'a BivPoly,
    euler_pcf: &'a ParametricPcf,
    const_label: &'a str,
    p_points: &'a [i64],
    registry: &'a TrackBRegistry,
    ref_ratio_set: &'a BTreeSet<[BigRational; 13]>,
}

struct PcfSummaryStats {
    entry: Value,
    mutations_rejected: usize,
    exact_key_checked: usize,
    exact_key_no_match: usize,
    label_agnostic_checked: usize,
    label_agnostic_no_match: usize,
}

fn summarize_pcf_entry(
    label: &str,
    depth: usize,
    w_chain: &[BivPoly],
    pcf: &ParametricPcf,
    cert: &ParametricPcfCert,
    ctx: &PcfSummaryCtx<'_>,
) -> discover::Result<PcfSummaryStats> {
    let mut_rej = run_pcf_mutations(pcf, cert, label)?;

    // Collect complete initial coefficients b0, a_1..a_K, b_1..b_K and prefix_scales.
    let max_ov = pcf.max_override_idx();
    let mut init_a = Vec::new();
    let mut init_b = Vec::new();
    for k in 1..=max_ov {
        init_a.push(json!({
            "n": k,
            "poly": format_unipoly_var(&pcf.a_at(k), "p"),
            "is_override": pcf.a_override_at(k).is_some(),
        }));
        init_b.push(json!({
            "n": k,
            "poly": format_unipoly_var(&pcf.b_at(k), "p"),
            "is_override": pcf.b_override_at(k).is_some(),
        }));
    }
    let scales_json: Vec<Value> = match cert {
        ParametricPcfCert::BauerMuir { prefix_scales, .. } => prefix_scales
            .iter()
            .map(|(k, poly)| {
                json!({
                    "k": k,
                    "c_k": format_unipoly_var(poly, "p"),
                })
            })
            .collect(),
        _ => Vec::new(),
    };

    // Heuristic `numeric` N=20 decimal digits vs 81-summand (c0 + 80 terms) exact Euler partial sum.
    let mut speed_rows = Vec::new();
    let mut exact_key_checked = 0usize;
    let mut exact_key_no_match = 0usize;
    let mut label_agnostic_checked = 0usize;
    let mut label_agnostic_no_match = 0usize;
    let mut dedupe_rows = Vec::new();

    for &pv in ctx.p_points {
        let pr = rat(pv, 1);
        if pr < pcf.p_min {
            continue;
        }
        let ref_val = eval_euler_series(ctx.euler_c0, ctx.euler_u, ctx.euler_v, &pr, 80);
        let src_conv = ctx
            .euler_pcf
            .convergent_at(&pr, 20)
            .ok_or("source convergent vanished")?;
        let tgt_conv = pcf
            .convergent_at(&pr, 20)
            .ok_or("target convergent vanished")?;
        let src_digits = approx_log10_abs(&(src_conv - &ref_val))
            .map(|l| -l)
            .unwrap_or(999.0);
        let tgt_digits = approx_log10_abs(&(tgt_conv - &ref_val))
            .map(|l| -l)
            .unwrap_or(999.0);
        let gain = tgt_digits - src_digits;
        speed_rows.push(json!({
            "p": pv,
            "euler_digits_N20": format!("{src_digits:.2}"),
            "target_digits_N20": format!("{tgt_digits:.2}"),
            "gain_digits_N20": format!("{gain:+.2}"),
            "evidence": "numeric",
        }));

        // 1. TrackBRegistry exact-key lookup (label + Mobius + 13 ratios).
        exact_key_checked += 1;
        let exact_key_verdict =
            if let Some(cand) = specialize_to_pcf_candidate(pcf, pv, ctx.const_label) {
                match ctx.registry.classify_pcf(&cand) {
                    PcfDedupeVerdict::NoMatchWithinBounds { .. } => {
                        exact_key_no_match += 1;
                        "no_match_within_bounds".to_string()
                    }
                    PcfDedupeVerdict::KnownEquivalent {
                        class_id, source, ..
                    } => format!("known_equivalent(class={class_id}, source={source})"),
                    PcfDedupeVerdict::UncertifiedTail => "uncertified_tail".to_string(),
                }
            } else {
                "i64_mobius_overflow_fallback_to_label_agnostic".to_string()
            };

        // 2. Label-agnostic structural tail ratio scan across ALL 32 reference PCF classes
        //    (800 indexed `(class_id, shift_j)` keys in `PCF_SHIFT_WINDOW = 12..=36`,
        //    checking candidate offsets `24` and `12..=36` against reference ratio signatures).
        label_agnostic_checked += 1;
        let mut structural_hit: Option<usize> = None;
        for cand_off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
            if let Some(r_vec) = exact_tail_ratios(pcf, &pr, cand_off)
                && ctx.ref_ratio_set.contains(&r_vec)
            {
                structural_hit = Some(cand_off);
                break;
            }
        }
        let label_agnostic_verdict = match structural_hit {
            None => {
                label_agnostic_no_match += 1;
                format!(
                    "no_structural_ratio_match_across_32_classes_shifts_{}..={}",
                    PCF_SHIFT_WINDOW[0], PCF_SHIFT_WINDOW[1]
                )
            }
            Some(off) => format!("structural_ratio_match_at_offset_{off}"),
        };

        dedupe_rows.push(json!({
            "p": pv,
            "exact_key_lookup": exact_key_verdict,
            "label_agnostic_tail_scan": label_agnostic_verdict,
        }));
    }

    let entry = json!({
        "label": label,
        "depth": depth,
        "p_min": pcf.p_min.to_string(),
        "w_chain": w_chain.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "b0": pcf.b0.to_string(),
        "max_override_idx": max_ov,
        "initial_a": init_a,
        "initial_b": init_b,
        "a_tail": pcf.a.to_string(),
        "b_tail": pcf.b.to_string(),
        "prefix_scales": scales_json,
        "convergence_cert": format!("{:?}", cert.convergence()),
        "speedup_N20_numeric": speed_rows,
        "registry_dedupe": dedupe_rows,
        "mutations_rejected": mut_rej,
        "evidence_equivalence": "proved",
    });

    Ok(PcfSummaryStats {
        entry,
        mutations_rejected: mut_rej,
        exact_key_checked,
        exact_key_no_match,
        label_agnostic_checked,
        label_agnostic_no_match,
    })
}

fn run_family_6c_depth3_depth4_pcfs(registry: &TrackBRegistry) -> discover::Result<Value> {
    let t0 = Instant::now();
    let p_points = [2i64, 3, 5, 10];

    // Precompute the set of ALL 800 exact 13-ratio structural tail vectors across ALL 32
    // reference PCF classes in TrackBRegistry (completely ignoring `constant` and `matrix`).
    let ref_ratio_set: BTreeSet<[BigRational; 13]> = registry
        .pcf_index()
        .keys()
        .map(|k| k.ratios.clone())
        .collect();

    let mut total_verified = 0usize;
    let mut total_mut_rej = 0usize;
    let mut total_exact_key_checked = 0usize;
    let mut total_exact_key_no_match = 0usize;
    let mut total_label_agnostic_checked = 0usize;
    let mut total_label_agnostic_no_match = 0usize;

    // ------------------------------------------------------------------------
    // Part 6C-1: Full Depth-0 .. Depth-4 Iterated Quadratic Bauer-Muir Hierarchy
    // for 2F1(1, 1; r + 1/2; -1/(4p)), r in {1, 2, 3, 4}, ALL real p >= 2.
    // ------------------------------------------------------------------------
    let mut hyper_families = Vec::new();
    let w_hyper = [
        biv(&[&[], &[], &[1]])?,   // w_1 = n^2
        biv(&[&[], &[-2], &[1]])?, // w_2 = n^2 - 2n
        biv(&[&[], &[-4], &[1]])?, // w_3 = n^2 - 4n
        biv(&[&[], &[-6], &[1]])?, // w_4 = n^2 - 6n
    ];

    for r in 1..=4i64 {
        let c0 = biv(&[&[1]])?;
        let u = biv(&[&[], &[], &[-1]])?; // -n^2
        let v = biv(&[&[], &[0, 4 * r - 2], &[0, 4]])?; // 2*n*(2n + 2r - 1)*p
        let (d0_pcf, d0_cert) = build_euler_pcf(rat(2, 1), c0.clone(), u.clone(), v.clone())?;

        let mut cur_pcf = d0_pcf.clone();
        let mut cur_cert = d0_cert;
        let mut w_acc = Vec::new();
        let mut depth_entries = Vec::new();

        for (idx, w) in w_hyper.iter().enumerate() {
            let depth = idx + 1;
            let (next_pcf, next_cert) = apply_bauer_muir_with_scales(&cur_pcf, &cur_cert, w)
                .map_err(|e| format!("6C hyper r={r} depth={depth} failed: {e}"))?;
            w_acc.push(w.clone());

            let label = format!("6C1_2F1_r{r}_depth{depth}");
            let ctx = PcfSummaryCtx {
                euler_c0: &c0,
                euler_u: &u,
                euler_v: &v,
                euler_pcf: &d0_pcf,
                const_label: "ln2",
                p_points: &p_points,
                registry,
                ref_ratio_set: &ref_ratio_set,
            };
            let stats = summarize_pcf_entry(&label, depth, &w_acc, &next_pcf, &next_cert, &ctx)?;
            total_verified += 1;
            total_mut_rej += stats.mutations_rejected;
            total_exact_key_checked += stats.exact_key_checked;
            total_exact_key_no_match += stats.exact_key_no_match;
            total_label_agnostic_checked += stats.label_agnostic_checked;
            total_label_agnostic_no_match += stats.label_agnostic_no_match;
            depth_entries.push(stats.entry);

            cur_pcf = next_pcf;
            cur_cert = next_cert;
        }

        hyper_families.push(json!({
            "r": r,
            "function": format!("2F1(1, 1; {}/2; -1/(4p))", 2 * r + 1),
            "euler_u": u.to_string(),
            "euler_v": v.to_string(),
            "depths_verified": depth_entries,
        }));
    }

    // ------------------------------------------------------------------------
    // Part 6C-2: Depth-2 & Depth-3 Continuations on Lerch-arctan (q=2,3,4 + cubic companion)
    // and Algebraic Roots ((1+1/p)^(-1/2), (1+1/p)^(-1/3)) over p >= 2 (plus shifted p_min check).
    // ------------------------------------------------------------------------
    struct ContinuationSpec {
        label: &'static str,
        function: &'static str,
        const_label: &'static str,
        c0: BivPoly,
        u: BivPoly,
        v: BivPoly,
        w1: BivPoly,
        w2: BivPoly,
        w3: BivPoly,
        shifted_p_min_d3: i64,
    }

    let cont_specs = vec![
        ContinuationSpec {
            label: "6C2_lerch_q2_atan",
            function: "sqrt(p) * arctan(1/sqrt(p)) = sum (-1)^k / ((2k+1) p^k)",
            const_label: "pi",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-2]])?,      // -n*(2n - 1)
            v: biv(&[&[], &[0, 1], &[0, 2]])?, // n*(2n + 1)*p
            w1: biv(&[&[], &[-1], &[2]])?,     // 2n^2 - n
            w2: biv(&[&[], &[-5], &[2]])?,     // 2n^2 - 5n
            w3: biv(&[&[], &[-9], &[2]])?,     // 2n^2 - 9n
            shifted_p_min_d3: 5,
        },
        ContinuationSpec {
            label: "6C2_lerch_q3",
            function: "int_0^1 dx / (1 + x^3/p) = sum (-1)^k / ((3k+1) p^k)",
            const_label: "pi",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[2], &[-3]])?,      // -n*(3n - 2)
            v: biv(&[&[], &[0, 1], &[0, 3]])?, // n*(3n + 1)*p
            w1: biv(&[&[], &[-2], &[3]])?,     // 3n^2 - 2n
            w2: biv(&[&[], &[-8], &[3]])?,     // 3n^2 - 8n
            w3: biv(&[&[], &[-14], &[3]])?,    // 3n^2 - 14n
            shifted_p_min_d3: 6,
        },
        ContinuationSpec {
            label: "6C2_lerch_q4",
            function: "int_0^1 dx / (1 + x^4/p) = sum (-1)^k / ((4k+1) p^k)",
            const_label: "pi",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[3], &[-4]])?,      // -n*(4n - 3)
            v: biv(&[&[], &[0, 1], &[0, 4]])?, // n*(4n + 1)*p
            w1: biv(&[&[], &[-3], &[4]])?,     // 4n^2 - 3n
            w2: biv(&[&[], &[-11], &[4]])?,    // 4n^2 - 11n
            w3: biv(&[&[], &[-19], &[4]])?,    // 4n^2 - 19n
            shifted_p_min_d3: 7,
        },
        ContinuationSpec {
            label: "6C2_lerch_q3_companion_2x",
            function: "2 * int_0^1 x dx / (1 + x^3/p) = sum (-1)^k * 2 / ((3k+2) p^k)",
            const_label: "pi",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-3]])?,      // -n*(3n - 1)
            v: biv(&[&[], &[0, 2], &[0, 3]])?, // n*(3n + 2)*p
            w1: biv(&[&[], &[-1], &[3]])?,     // 3n^2 - n
            w2: biv(&[&[], &[-7], &[3]])?,     // 3n^2 - 7n
            w3: biv(&[&[], &[-13], &[3]])?,    // 3n^2 - 13n
            shifted_p_min_d3: 5,
        },
        ContinuationSpec {
            label: "6C3_inv_sqrt",
            function: "(1 + 1/p)^(-1/2) = sum (-1)^k C(2k,k) / (4^k p^k)",
            const_label: "sqrt2",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-2]])?,  // -n*(2n - 1)
            v: biv(&[&[], &[], &[0, 2]])?, // 2*n^2*p
            w1: biv(&[&[], &[-1], &[2]])?, // 2n^2 - n
            w2: biv(&[&[], &[-5], &[2]])?, // 2n^2 - 5n
            w3: biv(&[&[], &[-9], &[2]])?, // 2n^2 - 9n
            shifted_p_min_d3: 7,
        },
        ContinuationSpec {
            label: "6C3_inv_cbrt",
            function: "(1 + 1/p)^(-1/3) = sum (-1)^k (1/3)_k / (k! p^k)",
            const_label: "cbrt2",
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[2], &[-3]])?,   // -n*(3n - 2)
            v: biv(&[&[], &[], &[0, 3]])?,  // 3*n^2*p
            w1: biv(&[&[], &[-2], &[3]])?,  // 3n^2 - 2n
            w2: biv(&[&[], &[-8], &[3]])?,  // 3n^2 - 8n
            w3: biv(&[&[], &[-14], &[3]])?, // 3n^2 - 14n
            shifted_p_min_d3: 8,
        },
    ];

    let mut continuation_reports = Vec::new();
    let mut depth3_p2_obstructions = Vec::new();

    for spec in &cont_specs {
        let (d0_pcf, d0_cert) =
            build_euler_pcf(rat(2, 1), spec.c0.clone(), spec.u.clone(), spec.v.clone())?;
        let (d1_pcf, d1_cert) = apply_bauer_muir_with_scales(&d0_pcf, &d0_cert, &spec.w1)
            .map_err(|e| format!("{} depth1 failed: {e}", spec.label))?;

        let ctx_p2 = PcfSummaryCtx {
            euler_c0: &spec.c0,
            euler_u: &spec.u,
            euler_v: &spec.v,
            euler_pcf: &d0_pcf,
            const_label: spec.const_label,
            p_points: &p_points,
            registry,
            ref_ratio_set: &ref_ratio_set,
        };

        // Test Depth 2 on p >= 2.
        let d2_res = apply_bauer_muir_with_scales(&d1_pcf, &d1_cert, &spec.w2);
        let d2_json = match &d2_res {
            Ok((d2_pcf, d2_cert)) => {
                let stats = summarize_pcf_entry(
                    &format!("{}_depth2", spec.label),
                    2,
                    &[spec.w1.clone(), spec.w2.clone()],
                    d2_pcf,
                    d2_cert,
                    &ctx_p2,
                )?;
                total_verified += 1;
                total_mut_rej += stats.mutations_rejected;
                total_exact_key_checked += stats.exact_key_checked;
                total_exact_key_no_match += stats.exact_key_no_match;
                total_label_agnostic_checked += stats.label_agnostic_checked;
                total_label_agnostic_no_match += stats.label_agnostic_no_match;
                json!({
                    "status": "verified_on_p_ge_2",
                    "entry": stats.entry,
                })
            }
            Err(reason) => json!({
                "status": "obstruction_on_p_ge_2",
                "reason": reason,
            }),
        };

        // Test Depth 3 on p >= 2, and if obstructed at p_min = 2, test on shifted p >= shifted_p_min_d3!
        let d3_p2_json = match &d2_res {
            Ok((d2_pcf, d2_cert)) => {
                match apply_bauer_muir_with_scales(d2_pcf, d2_cert, &spec.w3) {
                    Ok((d3_pcf, d3_cert)) => {
                        let stats = summarize_pcf_entry(
                            &format!("{}_depth3_p2", spec.label),
                            3,
                            &[spec.w1.clone(), spec.w2.clone(), spec.w3.clone()],
                            &d3_pcf,
                            &d3_cert,
                            &ctx_p2,
                        )?;
                        total_verified += 1;
                        total_mut_rej += stats.mutations_rejected;
                        total_exact_key_checked += stats.exact_key_checked;
                        total_exact_key_no_match += stats.exact_key_no_match;
                        total_label_agnostic_checked += stats.label_agnostic_checked;
                        total_label_agnostic_no_match += stats.label_agnostic_no_match;
                        json!({
                            "status": "verified_on_p_ge_2",
                            "entry": stats.entry,
                        })
                    }
                    Err(reason) => {
                        depth3_p2_obstructions.push(json!({
                            "label": spec.label,
                            "w3": spec.w3.to_string(),
                            "p_min": 2,
                            "obstruction": reason,
                        }));

                        // Check whether Depth 3 succeeds on shifted half-line p >= shifted_p_min_d3.
                        let p_sh = rat(spec.shifted_p_min_d3, 1);
                        let shifted_outcome = (|| -> Result<Value, String> {
                            let (s0_pcf, s0_cert) = build_euler_pcf(
                                p_sh.clone(),
                                spec.c0.clone(),
                                spec.u.clone(),
                                spec.v.clone(),
                            )
                            .map_err(|e| format!("{e}"))?;
                            let (s1_pcf, s1_cert) =
                                apply_bauer_muir_with_scales(&s0_pcf, &s0_cert, &spec.w1)?;
                            let (s2_pcf, s2_cert) =
                                apply_bauer_muir_with_scales(&s1_pcf, &s1_cert, &spec.w2)?;
                            let (s3_pcf, s3_cert) =
                                apply_bauer_muir_with_scales(&s2_pcf, &s2_cert, &spec.w3)?;
                            let shifted_p_pts = [spec.shifted_p_min_d3, 10, 20];
                            let ctx_sh = PcfSummaryCtx {
                                euler_c0: &spec.c0,
                                euler_u: &spec.u,
                                euler_v: &spec.v,
                                euler_pcf: &s0_pcf,
                                const_label: spec.const_label,
                                p_points: &shifted_p_pts,
                                registry,
                                ref_ratio_set: &ref_ratio_set,
                            };
                            let stats = summarize_pcf_entry(
                                &format!("{}_depth3_p_ge_{}", spec.label, spec.shifted_p_min_d3),
                                3,
                                &[spec.w1.clone(), spec.w2.clone(), spec.w3.clone()],
                                &s3_pcf,
                                &s3_cert,
                                &ctx_sh,
                            )
                            .map_err(|e| format!("{e}"))?;
                            total_verified += 1;
                            total_mut_rej += stats.mutations_rejected;
                            total_exact_key_checked += stats.exact_key_checked;
                            total_exact_key_no_match += stats.exact_key_no_match;
                            total_label_agnostic_checked += stats.label_agnostic_checked;
                            total_label_agnostic_no_match += stats.label_agnostic_no_match;
                            Ok(stats.entry)
                        })();

                        json!({
                            "status": "obstructed_on_p_ge_2",
                            "p_ge_2_reason": reason,
                            "shifted_domain_p_min": spec.shifted_p_min_d3,
                            "shifted_domain_result": match shifted_outcome {
                                Ok(entry) => json!({ "status": "verified_on_shifted_domain", "entry": entry }),
                                Err(e) => {
                                    if e.contains("accepted a negative mutation") {
                                        return Err(e.into());
                                    }
                                    json!({ "status": "failed_on_shifted_domain", "reason": e })
                                }
                            },
                        })
                    }
                }
            }
            Err(_) => json!({ "status": "skipped_due_to_depth2_obstruction" }),
        };

        continuation_reports.push(json!({
            "label": spec.label,
            "function": spec.function,
            "w_sequence": [spec.w1.to_string(), spec.w2.to_string(), spec.w3.to_string()],
            "depth2": d2_json,
            "depth3": d3_p2_json,
        }));
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    Ok(json!({
        "family": "Family 6C — Depth-3 & Depth-4 Iterated Parametric Bauer-Muir PCFs",
        "verifier": "verify::pcf::parametric::verify_parametric_pcf",
        "evidence_level_equivalence": "proved (Euler-series equivalence over all real p >= p_min)",
        "evidence_level_digits": "numeric (N=20 exact convergents vs 81-summand Euler partial sums)",
        "total_accelerated_pcfs_verified": total_verified,
        "mutations_rejected": total_mut_rej,
        "mutations_accepted": 0,
        "registry_exact_key_checked": total_exact_key_checked,
        "registry_exact_key_no_match": total_exact_key_no_match,
        "label_agnostic_tail_scans_checked": total_label_agnostic_checked,
        "label_agnostic_tail_scans_no_match": total_label_agnostic_no_match,
        "registry_reference_classes": registry.pcf_classes().len(),
        "registry_indexed_tail_keys": registry.pcf_index().len(),
        "registry_unique_ratio_signatures": ref_ratio_set.len(),
        "registry_query_offset": PCF_QUERY_OFFSET,
        "registry_shift_window": PCF_SHIFT_WINDOW,
        "elapsed_ms": format!("{elapsed_ms:.1}"),
        "hypergeometric_2F1_r1_to_4_depth1_to_4": hyper_families,
        "lerch_and_algebraic_continuations": continuation_reports,
        "depth3_p_ge_2_obstructions": depth3_p2_obstructions,
    }))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let num_threads = cli.threads.clamp(1, MAX_THREADS);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(num_threads)
        .build_global();

    let t_total = Instant::now();
    let registry = TrackBRegistry::load_default(&cli.root)?;

    let fam_6a = run_family_6a_two_index_deformed_wz()?;
    if !cli.json {
        println!(
            "Family 6A (2D Deformed WZ):   certs={} (upgrades={}, additional={}), t^3_goals={}, mutations_rejected={} (0 accepted), time={} ms",
            fam_6a["certs_verified"],
            fam_6a["stage4_upgrades"],
            fam_6a["additional_variations"],
            fam_6a["high_order_t3_harmonic_goals_verified"],
            fam_6a["mutations_rejected"],
            fam_6a["elapsed_ms"],
        );
    }
    let fam_6b = run_family_6b_exact_fuss_catalan()?;
    if !cli.json {
        println!(
            "Family 6B (Fuss-Catalan):     certs={} (pure_rat={}, single_log={}), intervals_1e20={}, mutations_rejected={} (0 accepted), time={} ms",
            fam_6b["certs_verified"],
            fam_6b["pure_rational_certs"],
            fam_6b["single_log_certs"],
            fam_6b["interval_checks_1e20_passed"],
            fam_6b["mutations_rejected"],
            fam_6b["elapsed_ms"],
        );
    }
    let fam_6c = run_family_6c_depth3_depth4_pcfs(&registry)?;
    if !cli.json {
        println!(
            "Family 6C (Depth-3/4 PCFs):   verified={}, exact_key_no_match={}/{}, label_agnostic_no_match={}/{}, mutations_rejected={} (0 accepted), time={} ms",
            fam_6c["total_accelerated_pcfs_verified"],
            fam_6c["registry_exact_key_no_match"],
            fam_6c["registry_exact_key_checked"],
            fam_6c["label_agnostic_tail_scans_no_match"],
            fam_6c["label_agnostic_tail_scans_checked"],
            fam_6c["mutations_rejected"],
            fam_6c["elapsed_ms"],
        );
    }

    let total_elapsed_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let total_mut_rej = fam_6a["mutations_rejected"].as_u64().unwrap_or(0)
        + fam_6b["mutations_rejected"].as_u64().unwrap_or(0)
        + fam_6c["mutations_rejected"].as_u64().unwrap_or(0);

    let report = json!({
        "stage": "Stage 6.2 — Track B Discovery & Unconditional Pure-Rust Verification",
        "threads_cap": num_threads,
        "total_elapsed_ms": format!("{total_elapsed_ms:.1}"),
        "total_mutations_rejected": total_mut_rej,
        "total_mutations_accepted": 0,
        "registry_summary": {
            "series_records": registry.records().len(),
            "basis_pivots": registry.basis_rank(),
            "lift_laws": registry.lift_laws().len(),
            "pcf_classes": registry.pcf_classes().len(),
            "pcf_tail_keys": registry.pcf_index().len(),
        },
        "family_6a": fam_6a,
        "family_6b": fam_6b,
        "family_6c": fam_6c,
    });

    if cli.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| format!("{e}"))?
        );
    } else {
        println!(
            "TOTAL (threads <= {num_threads}): mutations_rejected={total_mut_rej} (0 accepted), total_time={total_elapsed_ms:.1} ms"
        );
        println!("\nRun with --json for full structured certificates and tables.");
    }

    Ok(())
}
