//! Stage 9.2 — Automated Zeilberger Creative-Telescoping Discovery + High-Precision PSLQ Scan.
//!
//! Pure-Rust, zero C dependencies in verification/PSLQ, zero `.unwrap()`/`.expect()`,
//! `<= 32` rayon worker threads, strict separation of evidence levels (`proved`, `checked`,
//! `numeric`):
//!
//! 1. **Automated Zeilberger Creative-Telescoping Solver (`synthesize_ct_cert`)**:
//!    - Sound `F_p` (`p = 1_000_000_007`) rank prefilter on sequence recurrences and
//!      cleared bivariate telescoping linear systems in `(n, k)`.
//!    - Exact `BigRational` Gaussian elimination over `c_j(n)` and `cert_num(n, k)` with
//!      non-vanishing affine denominator factors drawn from `summand.den_factors` and
//!      `U_ext(n)` / extra-factor shift denominators.
//!    - Every synthesized certificate is independently verified by
//!      `verify::creative_telescoping::verify_creative_telescoping`.
//!
//! 2. **Family 9A — Finite-Sum Creative-Telescoping Transformations (`HypergeomTransformCert`)**:
//!    - Scans terminating binomial and half-/third-integer Pochhammer sums (`order in 1..=3`),
//!      groups by canonical verified recurrence `c_polys`, filters out trivial term-identical
//!      and `k <-> U(n) - k` reversal pairs, and independently verifies non-trivial
//!      `Sum == Sum` and `Sum == ClosedTerm` `HypergeomTransformCert` certificates.
//!
//! 3. **Family 9B — Infinite-Series Transformations (`TransformedSeriesCert`) + PSLQ**:
//!    - Weights proved non-trivial `HypergeomTransformCert` pairs by convergent `w(n)` across
//!      geometric rates `1/2, 1/4, -1/4, 1/8, -1/8, 1/16, 4/27, -1/27` (plus rational and
//!      binomial denominators), verifies `TransformedSeriesCert` (`EvidenceLevel::Proved`),
//!      evaluates fixed-point partial sums (capped at `2,500` terms, targeting `640`/`768` bits),
//!      and runs `discover::pslq::StandardBasis200` to identify closed forms (`EvidenceLevel::Numeric`).
//!    - Independently verifies companion `ShiftDeformedTwoIndexSumCert` and `TwoIndexDeformedSumCert`
//!      certificates for `9B-001` and `9B-002`; because formal summand-binding composition is not yet
//!      verified end-to-end, those closed-form constant evaluations remain `EvidenceLevel::Numeric`.
//!
//! 4. **Family 9C — High-Precision PSLQ Scan on Hypergeometric Series**:
//!    - Screens multi-parameter hypergeometric series `P(n) / (Q(n) C(2n, n)^a C(3n, n)^b) * z^n`
//!      with degree `<= 3` numerators `P(n)` across net rates `1/4, -1/4, 1/8, -1/8, 4/27,
//!      -4/27, 1/16, -1/16, 2/27`.
//!    - Screens against all `1,359` series in `TrackBRegistry::load_default()` via a finite 8-term
//!      canonical sequence fingerprint filter (invariant under non-zero scalar multiples and small
//!      index shifts; internal deduplication uses a 10-term fingerprint).
//!    - Confirms top high-SNR PSLQ hits (`min_snr_bits >= 160`) at `prec_bits + 128` (`768` bits);
//!      WZ proof search is not attempted in Stage 9 (`EvidenceLevel::Numeric`).
//!
//! 5. **Negative Mutation Audits**:
//!    - Runs `>= 5` targeted negative mutation checks per proved family (`100%` rejected).

use clap::Parser;
use discover::pslq::{
    BasisRelation, CONFIRM_PREC_DELTA, DEFAULT_PREC_BITS, StandardBasis200, compute_snr_bits,
    eval_hypergeom_binary_split, eval_rational_series_fixed, fixed_to_decimal,
};
use discover::registry::TrackBRegistry;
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
use verify::creative_telescoping::{
    AffineNkFactor, BivPolyQ, BivTermQ, ClosedHypergeomTerm, ClosedPochhammer, ExtraBinomFactor,
    FiniteCreativeTelescopingCert, FiniteHypergeomSummand, HypergeomTransformCert,
    MAX_BIV_INPUT_DEG, MAX_BIV_INPUT_TERMS, MAX_DEN_FACTORS, TransformRhs, TransformedSeriesCert,
    UniPolyQ, UpperLowerN, verify_creative_telescoping, verify_hypergeom_transform,
    verify_transformed_series,
};
use verify::deform_series::{
    BivSeries, DeformedWzCert, NkBivPoly, NkTerm, NtScalarPoly, NtScalarTerm,
    ShiftDeformedTwoIndexSumCert, TScalarPoly, TailAxis, TailMajorant, TwoIndexDeformedSumCert,
    TwoIndexWzBoundaryCert, verify_shift_deformed_two_index_sum, verify_two_index_deformed_sum,
};
use verify::series_links::{SHIFT, SeriesRow};

const MAX_THREADS: usize = 32;
const MOD_P: u64 = 1_000_000_007;
const CONFIRM_BITS: u32 = DEFAULT_PREC_BITS + CONFIRM_PREC_DELTA;

#[derive(Parser)]
#[command(about = "Stage 9.2 Creative-Telescoping & High-Precision PSLQ Discovery")]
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

fn rat_int(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn rat_usize(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn rat_str(q: &BigRational) -> String {
    if q.denom().is_one() {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

fn pow_rat_usize(base: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    let mut cur = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc *= &cur;
        }
        e >>= 1;
        if e > 0 {
            cur = &cur * &cur;
        }
    }
    acc
}

fn exact_binom(n: usize, k: usize) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let m = k.min(n - k);
    let mut num = BigInt::one();
    let mut den = BigInt::one();
    for i in 1..=m {
        num *= BigInt::from(n - m + i);
        den *= BigInt::from(i);
    }
    num / den
}

// ============================================================================
// Modular arithmetic over F_p (p = 1_000_000_007)
// ============================================================================

fn fp_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= MOD_P { s - MOD_P } else { s }
}

fn fp_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + MOD_P - b }
}

fn fp_mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % (MOD_P as u128)) as u64
}

fn fp_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = fp_mul(acc, base);
        }
        base = fp_mul(base, base);
        exp >>= 1;
    }
    acc
}

fn fp_inv(a: u64) -> Option<u64> {
    if a == 0 {
        None
    } else {
        Some(fp_pow(a, MOD_P - 2))
    }
}

fn fp_from_bigint(v: &BigInt) -> u64 {
    let m = BigInt::from(MOD_P);
    let r = v.mod_floor(&m);
    r.to_u64().unwrap_or(0)
}

fn fp_from_rat(q: &BigRational) -> Option<u64> {
    let num = fp_from_bigint(q.numer());
    let den = fp_from_bigint(q.denom());
    let inv = fp_inv(den)?;
    Some(fp_mul(num, inv))
}

/// Compute nullspace basis of an `m x n` matrix over `F_p`.
fn fp_nullspace(mut mat: Vec<Vec<u64>>, n_cols: usize) -> Vec<Vec<u64>> {
    let n_rows = mat.len();
    let mut pivot_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..n_cols {
        if row >= n_rows {
            break;
        }
        let mut piv = None;
        for (r, mr) in mat.iter().enumerate().skip(row) {
            if mr[col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(p_row) = piv else {
            continue;
        };
        mat.swap(row, p_row);
        let Some(inv) = fp_inv(mat[row][col]) else {
            continue;
        };
        for cell in mat[row].iter_mut().take(n_cols).skip(col) {
            *cell = fp_mul(*cell, inv);
        }
        let piv_row_vals = mat[row].clone();
        for (r, mr) in mat.iter_mut().enumerate() {
            if r == row || mr[col] == 0 {
                continue;
            }
            let factor = mr[col];
            for c in col..n_cols {
                mr[c] = fp_sub(mr[c], fp_mul(factor, piv_row_vals[c]));
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut basis = Vec::new();
    for free_col in 0..n_cols {
        if pivot_set.contains(&free_col) {
            continue;
        }
        let mut vec = vec![0u64; n_cols];
        vec[free_col] = 1;
        for &(r, pc) in &pivot_cols {
            if mat[r][free_col] != 0 {
                vec[pc] = fp_sub(0, mat[r][free_col]);
            }
        }
        basis.push(vec);
    }
    basis
}

/// Exact `BigRational` nullspace basis of an `m x n` matrix.
fn rat_nullspace(mut mat: Vec<Vec<BigRational>>, n_cols: usize) -> Vec<Vec<BigRational>> {
    let n_rows = mat.len();
    let mut pivot_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..n_cols {
        if row >= n_rows {
            break;
        }
        let mut piv = None;
        for (r, mr) in mat.iter().enumerate().skip(row) {
            if !mr[col].is_zero() {
                piv = Some(r);
                break;
            }
        }
        let Some(p_row) = piv else {
            continue;
        };
        mat.swap(row, p_row);
        let inv = mat[row][col].recip();
        for cell in mat[row].iter_mut().take(n_cols).skip(col) {
            if !cell.is_zero() {
                *cell = &*cell * &inv;
            }
        }
        let piv_row_vals = mat[row].clone();
        for (r, mr) in mat.iter_mut().enumerate() {
            if r == row || mr[col].is_zero() {
                continue;
            }
            let factor = mr[col].clone();
            for c in col..n_cols {
                if !piv_row_vals[c].is_zero() {
                    let sub = &factor * &piv_row_vals[c];
                    mr[c] = &mr[c] - &sub;
                }
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut basis = Vec::new();
    for free_col in 0..n_cols {
        if pivot_set.contains(&free_col) {
            continue;
        }
        let mut vec = vec![BigRational::zero(); n_cols];
        vec[free_col] = BigRational::one();
        for &(r, pc) in &pivot_cols {
            if !mat[r][free_col].is_zero() {
                vec[pc] = -&mat[r][free_col];
            }
        }
        basis.push(vec);
    }
    basis
}

// ============================================================================
// Exact Bivariate Polynomial & Rational Arithmetic for Creative Telescoping
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct BivMap {
    terms: BTreeMap<(usize, usize), BigRational>,
}

impl BivMap {
    fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    fn one() -> Self {
        let mut terms = BTreeMap::new();
        terms.insert((0, 0), BigRational::one());
        Self { terms }
    }

    fn from_biv_poly(p: &BivPolyQ) -> Self {
        let mut terms = BTreeMap::new();
        for t in &p.terms {
            if !t.coeff.is_zero() {
                let e = terms
                    .entry((t.deg_n, t.deg_k))
                    .or_insert_with(BigRational::zero);
                *e = &*e + &t.coeff;
                if e.is_zero() {
                    terms.remove(&(t.deg_n, t.deg_k));
                }
            }
        }
        Self { terms }
    }

    fn from_affine(f: &AffineNkFactor) -> Self {
        let mut terms = BTreeMap::new();
        if !f.c0.is_zero() {
            terms.insert((0, 0), f.c0.clone());
        }
        if !f.cn.is_zero() {
            terms.insert((1, 0), f.cn.clone());
        }
        if !f.ck.is_zero() {
            terms.insert((0, 1), f.ck.clone());
        }
        Self { terms }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn deg_n(&self) -> usize {
        self.terms.keys().map(|&(dn, _)| dn).max().unwrap_or(0)
    }

    fn deg_k(&self) -> usize {
        self.terms.keys().map(|&(_, dk)| dk).max().unwrap_or(0)
    }

    fn scale(&self, c: &BigRational) -> Self {
        if c.is_zero() {
            return Self::zero();
        }
        let terms = self
            .terms
            .iter()
            .map(|(&k, v)| (k, v * c))
            .filter(|(_, v)| !v.is_zero())
            .collect();
        Self { terms }
    }

    fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (&k, v) in &other.terms {
            let e = terms.entry(k).or_insert_with(BigRational::zero);
            *e = &*e + v;
            if e.is_zero() {
                terms.remove(&k);
            }
        }
        Self { terms }
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut terms = BTreeMap::new();
        for (&(an, ak), av) in &self.terms {
            for (&(bn, bk), bv) in &other.terms {
                let key = (an + bn, ak + bk);
                let prod = av * bv;
                let e = terms.entry(key).or_insert_with(BigRational::zero);
                *e = &*e + &prod;
                if e.is_zero() {
                    terms.remove(&key);
                }
            }
        }
        Self { terms }
    }

    fn pow(&self, mut exp: usize) -> Self {
        let mut acc = Self::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    fn shift(&self, dn: i64, dk: i64) -> Self {
        if (dn == 0 && dk == 0) || self.is_zero() {
            return self.clone();
        }
        let max_n = self.deg_n();
        let max_k = self.deg_k();
        let lin_n = Self::from_affine(&AffineNkFactor::from_ints(dn, 1, 0));
        let lin_k = Self::from_affine(&AffineNkFactor::from_ints(dk, 0, 1));
        let mut pow_n = Vec::with_capacity(max_n + 1);
        pow_n.push(Self::one());
        for i in 0..max_n {
            pow_n.push(pow_n[i].mul(&lin_n));
        }
        let mut pow_k = Vec::with_capacity(max_k + 1);
        pow_k.push(Self::one());
        for i in 0..max_k {
            pow_k.push(pow_k[i].mul(&lin_k));
        }
        let mut acc = Self::zero();
        for (&(en, ek), c) in &self.terms {
            let term = pow_n[en].mul(&pow_k[ek]).scale(c);
            acc = acc.add(&term);
        }
        acc
    }

    fn to_biv_poly(&self) -> BivPolyQ {
        let terms = self
            .terms
            .iter()
            .filter(|(_, v)| !v.is_zero())
            .map(|(&(deg_n, deg_k), c)| BivTermQ {
                deg_n,
                deg_k,
                coeff: c.clone(),
            })
            .collect();
        BivPolyQ { terms }
    }

    /// Exact polynomial division by a pure-`n` affine factor `c0 + cn * n` (`cn != 0`).
    fn div_exact_pure_n(&self, c0: &BigRational, cn: &BigRational) -> Option<Self> {
        if cn.is_zero() {
            return None;
        }
        // Divide column-by-column for each k-exponent.
        let root = -c0 / cn;
        let max_k = self.deg_k();
        let mut out = BTreeMap::new();
        for ek in 0..=max_k {
            let max_n_for_k = self
                .terms
                .keys()
                .filter(|&&(_, k)| k == ek)
                .map(|&(n, _)| n)
                .max();
            let Some(deg) = max_n_for_k else {
                continue;
            };
            if deg == 0 {
                return None;
            }
            let mut coeffs = vec![BigRational::zero(); deg + 1];
            for (en, coeff) in coeffs.iter_mut().enumerate().take(deg + 1) {
                if let Some(v) = self.terms.get(&(en, ek)) {
                    *coeff = v.clone();
                }
            }
            // Synthetic division by (n - root), then divide quotient by cn.
            let mut q = vec![BigRational::zero(); deg];
            let mut rem = coeffs[deg].clone();
            q[deg - 1] = rem.clone();
            for i in (1..deg).rev() {
                rem = &coeffs[i] + &rem * &root;
                q[i - 1] = rem.clone();
            }
            let final_rem = &coeffs[0] + &rem * &root;
            if !final_rem.is_zero() {
                return None;
            }
            for (en, val) in q.into_iter().enumerate() {
                let scaled = val / cn;
                if !scaled.is_zero() {
                    out.insert((en, ek), scaled);
                }
            }
        }
        Some(Self { terms: out })
    }
}

fn normalize_affine(f: &AffineNkFactor) -> Option<(BigRational, Option<AffineNkFactor>)> {
    if !f.cn.is_zero() {
        let s = f.cn.clone();
        let inv = s.recip();
        Some((
            s,
            Some(AffineNkFactor {
                c0: &f.c0 * &inv,
                cn: BigRational::one(),
                ck: &f.ck * &inv,
            }),
        ))
    } else if !f.ck.is_zero() {
        let s = f.ck.clone();
        let inv = s.recip();
        Some((
            s,
            Some(AffineNkFactor {
                c0: &f.c0 * &inv,
                cn: BigRational::zero(),
                ck: BigRational::one(),
            }),
        ))
    } else if !f.c0.is_zero() {
        Some((f.c0.clone(), None))
    } else {
        None
    }
}

#[derive(Clone, Debug)]
struct RatBiv {
    num: BivMap,
    den: BTreeMap<AffineNkFactor, usize>,
}

impl RatBiv {
    fn one() -> Self {
        Self {
            num: BivMap::one(),
            den: BTreeMap::new(),
        }
    }

    fn mul_scalar(&mut self, c: &BigRational) {
        self.num = self.num.scale(c);
    }

    fn mul_poly(&mut self, p: &BivMap) {
        self.num = self.num.mul(p);
    }

    fn mul_affine_pow(&mut self, f: &AffineNkFactor, exp: usize) {
        if exp == 0 {
            return;
        }
        self.num = self.num.mul(&BivMap::from_affine(f).pow(exp));
    }

    fn div_affine_pow(&mut self, f: &AffineNkFactor, exp: usize) -> Option<()> {
        if exp == 0 {
            return Some(());
        }
        let (scale, norm_opt) = normalize_affine(f)?;
        self.num = self.num.scale(&pow_rat_usize(&scale.recip(), exp));
        if let Some(norm) = norm_opt {
            *self.den.entry(norm).or_insert(0) += exp;
        }
        Some(())
    }

    fn mul_or_div_affine(&mut self, f: &AffineNkFactor, power: i8) -> Option<()> {
        let abs_p = usize::from(power.unsigned_abs());
        if power > 0 {
            self.mul_affine_pow(f, abs_p);
            Some(())
        } else {
            self.div_affine_pow(f, abs_p)
        }
    }
}

/// Exact mirror of `verify::creative_telescoping::FiniteHypergeomSummand::shift_n_ratio`.
fn summand_shift_n_ratio(
    summand: &FiniteHypergeomSummand,
    j: usize,
    order: usize,
) -> Option<RatBiv> {
    let u = summand.support_slope;
    let v = summand.support_offset;
    let v_ext = u * order + v;
    let mut ratio = RatBiv::one();

    let d_sup = u * (order - j);
    let p_sup = usize::from(summand.support_binom_pow);
    for t in 0..d_sup {
        let c0 = (v_ext as i64) - (t as i64);
        ratio.mul_affine_pow(&AffineNkFactor::from_ints(c0, u as i64, -1), p_sup);
        ratio.div_affine_pow(&AffineNkFactor::from_ints(c0, u as i64, 0), p_sup)?;
    }

    ratio.mul_scalar(&pow_rat_usize(&summand.z_n, j));
    let shifted_poly = BivMap::from_biv_poly(&summand.poly_num).shift(j as i64, 0);
    ratio.mul_poly(&shifted_poly);

    for d in &summand.den_factors {
        ratio.div_affine_pow(&d.shift(j as i64, 0), 1)?;
    }

    for factor in &summand.binom_factors {
        match factor {
            ExtraBinomFactor::UpperNkLowerK {
                top_n,
                top_k,
                top_c,
                power,
            } => {
                let d_top = top_n * (order - j);
                let c_ext = top_n * order + top_c;
                for t in 0..d_top {
                    let c0 = (c_ext as i64) - (t as i64);
                    let num_f = AffineNkFactor::from_ints(c0, *top_n as i64, (*top_k as i64) - 1);
                    let den_f = AffineNkFactor::from_ints(c0, *top_n as i64, *top_k as i64);
                    ratio.mul_or_div_affine(&num_f, *power)?;
                    ratio.mul_or_div_affine(&den_f, -*power)?;
                }
            }
            ExtraBinomFactor::RisingPochhammer {
                base,
                is_len_k,
                slope_n,
                offset,
                power,
            } => {
                let d = slope_n * j;
                if *is_len_k {
                    for t in 0..d {
                        let num_f = AffineNkFactor {
                            c0: base + rat_usize(offset + t),
                            cn: rat_usize(*slope_n),
                            ck: BigRational::one(),
                        };
                        let den_f = AffineNkFactor {
                            c0: base + rat_usize(t),
                            cn: rat_usize(*slope_n),
                            ck: BigRational::zero(),
                        };
                        ratio.mul_or_div_affine(&num_f, *power)?;
                        ratio.mul_or_div_affine(&den_f, -*power)?;
                    }
                } else {
                    for t in 0..d {
                        let f = AffineNkFactor {
                            c0: base + rat_usize(offset + t),
                            cn: rat_usize(*slope_n),
                            ck: BigRational::zero(),
                        };
                        ratio.mul_or_div_affine(&f, *power)?;
                    }
                }
            }
        }
    }
    Some(ratio)
}

/// Exact mirror of `verify::creative_telescoping::FiniteHypergeomSummand::shift_k_ext_ratio`.
fn summand_shift_k_ext_ratio(summand: &FiniteHypergeomSummand, order: usize) -> Option<RatBiv> {
    let u = summand.support_slope;
    let v_ext = u * order + summand.support_offset;
    let p_sup = usize::from(summand.support_binom_pow);
    let mut ratio = RatBiv::one();

    ratio.mul_affine_pow(
        &AffineNkFactor::from_ints(v_ext as i64, u as i64, -1),
        p_sup,
    );
    ratio.div_affine_pow(&AffineNkFactor::from_ints(1, 0, 1), p_sup)?;
    ratio.mul_scalar(&summand.z_k);

    for factor in &summand.binom_factors {
        match factor {
            ExtraBinomFactor::UpperNkLowerK {
                top_n,
                top_k,
                top_c,
                power,
            } => {
                let c_ext = top_n * order + top_c;
                let k_plus_1 = AffineNkFactor::from_ints(1, 0, 1);
                if *top_k == 0 {
                    let num_f = AffineNkFactor::from_ints(c_ext as i64, *top_n as i64, -1);
                    ratio.mul_or_div_affine(&num_f, *power)?;
                    ratio.mul_or_div_affine(&k_plus_1, -*power)?;
                } else {
                    for t in 1..=*top_k {
                        let num_f = AffineNkFactor::from_ints(
                            (c_ext + t) as i64,
                            *top_n as i64,
                            *top_k as i64,
                        );
                        ratio.mul_or_div_affine(&num_f, *power)?;
                    }
                    ratio.mul_or_div_affine(&k_plus_1, -*power)?;
                    for t in 1..*top_k {
                        let den_f = AffineNkFactor::from_ints(
                            (c_ext + t) as i64,
                            *top_n as i64,
                            (*top_k as i64) - 1,
                        );
                        ratio.mul_or_div_affine(&den_f, -*power)?;
                    }
                }
            }
            ExtraBinomFactor::RisingPochhammer {
                base,
                is_len_k,
                slope_n,
                offset,
                power,
            } => {
                if *is_len_k {
                    let f = AffineNkFactor {
                        c0: base + rat_usize(*offset),
                        cn: rat_usize(*slope_n),
                        ck: BigRational::one(),
                    };
                    ratio.mul_or_div_affine(&f, *power)?;
                }
            }
        }
    }
    Some(ratio)
}

// ============================================================================
// Automated Pure-Rust Zeilberger Creative-Telescoping Solver
// ============================================================================

/// Fast `F_p` evaluation of `S(n) = sum_{k=0}^{U(n)} F(n, k) mod p` for `n = 0..count`.
fn eval_sum_seq_fp(summand: &FiniteHypergeomSummand, count: usize) -> Option<Vec<u64>> {
    // Use exact BigRational eval for small n, reduced mod p (for count <= 22 this is <0.2ms).
    let mut seq = Vec::with_capacity(count);
    for n in 0..count {
        let val = summand.eval_sum(n).ok()?;
        seq.push(fp_from_rat(&val)?);
    }
    Some(seq)
}

/// Fast `F_p` recurrence order and degree pre-screener on sequence `S(0..count) mod p`.
/// Returns candidate `(order, deg_c)` pairs (ordered by increasing `(order, deg_c)`).
fn screen_recurrence_order_fp(
    seq_fp: &[u64],
    n_start: usize,
    max_order: usize,
    max_deg_c: usize,
) -> Vec<(usize, usize)> {
    let mut candidates = Vec::new();
    for order in 1..=max_order {
        for deg_c in 0..=max_deg_c {
            let n_cols = (order + 1) * (deg_c + 1);
            let n_rows = n_cols + 4;
            if n_start + n_rows + order > seq_fp.len() {
                continue;
            }
            let mut mat = Vec::with_capacity(n_rows);
            for offset in 0..n_rows {
                let n = n_start + offset;
                let mut row = Vec::with_capacity(n_cols);
                let mut n_pows = vec![1u64; deg_c + 1];
                let n_mod = (n as u64) % MOD_P;
                for d in 1..=deg_c {
                    n_pows[d] = fp_mul(n_pows[d - 1], n_mod);
                }
                for j in 0..=order {
                    let sv = seq_fp[n + j];
                    for &np in &n_pows {
                        row.push(fp_mul(sv, np));
                    }
                }
                mat.push(row);
            }
            let ns = fp_nullspace(mat, n_cols);
            let has_leading = ns.iter().any(|v| {
                let start = order * (deg_c + 1);
                v[start..n_cols].iter().any(|&x| x != 0)
            });
            if has_leading {
                candidates.push((order, deg_c));
                break; // minimal deg_c for this order
            }
        }
    }
    candidates
}

/// Canonicalize `(c_polys, cert_num)` so all `c_polys` have integer coefficients with
/// global `gcd = 1` and `c_polys[order]` has strictly positive leading coefficient.
fn canonicalize_ct_polys(
    c_polys: &[UniPolyQ],
    cert_num: &BivMap,
) -> Option<(Vec<UniPolyQ>, BivMap)> {
    // Clear denominators across all c_polys.
    let mut den_lcm = BigInt::one();
    for p in c_polys {
        for c in &p.coeffs {
            if !c.is_zero() {
                den_lcm = den_lcm.lcm(c.denom());
            }
        }
    }
    let scale_lcm = BigRational::from_integer(den_lcm);
    let int_polys: Vec<Vec<BigInt>> = c_polys
        .iter()
        .map(|p| {
            p.coeffs
                .iter()
                .map(|c| (c * &scale_lcm).to_integer())
                .collect()
        })
        .collect();

    let mut g = BigInt::zero();
    for p in &int_polys {
        for c in p {
            if !c.is_zero() {
                let ac = c.abs();
                g = if g.is_zero() { ac } else { g.gcd(&ac) };
            }
        }
    }
    if g.is_zero() {
        return None;
    }

    let leading_poly = int_polys.last()?;
    let lead_coeff = leading_poly.iter().rev().find(|c| !c.is_zero())?;
    let sign = if lead_coeff.is_negative() {
        -BigInt::one()
    } else {
        BigInt::one()
    };

    let factor = &scale_lcm * BigRational::new(sign, g);
    let norm_c: Vec<UniPolyQ> = c_polys.iter().map(|p| p.scale(&factor)).collect();
    let norm_cert = cert_num.scale(&factor);
    Some((norm_c, norm_cert))
}

/// Synthesize and independently verify a [`FiniteCreativeTelescopingCert`] for `summand`
/// up to `max_order` (`1..=3`), using `F_p` rank screening followed by exact `BigRational`
/// Gaussian elimination and `verify_creative_telescoping`.
fn synthesize_ct_cert(
    summand: &FiniteHypergeomSummand,
    max_order: usize,
) -> Option<FiniteCreativeTelescopingCert> {
    if summand.validate().is_err() {
        return None;
    }
    let max_deg_c = 4usize;
    let seq_len = (max_order + 1) * (max_deg_c + 1) + max_order + 6;
    let seq_fp = eval_sum_seq_fp(summand, seq_len)?;
    if seq_fp.iter().take(6).all(|&x| x == 0) {
        return None;
    }

    let u = summand.support_slope;
    let v = summand.support_offset;

    // Screen candidate (order, deg_c) over F_p.
    let mut order_deg_candidates = screen_recurrence_order_fp(&seq_fp, 0, max_order, max_deg_c);
    if order_deg_candidates.is_empty() {
        order_deg_candidates = screen_recurrence_order_fp(&seq_fp, 1, max_order, max_deg_c);
    }

    for (order, deg_c_min) in order_deg_candidates {
        let v_ext = u * order + v;

        // Build exact shift ratios R_j and K_ratio.
        let mut r_terms = Vec::with_capacity(order + 1);
        let mut ok = true;
        for j in 0..=order {
            match summand_shift_n_ratio(summand, j, order) {
                Some(r) => r_terms.push(r),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let Some(k_ratio) = summand_shift_k_ext_ratio(summand, order) else {
            continue;
        };

        // Determine feasible n_start in 0..=2 where summand den_factors and negative binoms hold.
        let mut valid_n_start = None;
        for ns in 0..=2usize {
            let dens_ok = summand.den_factors.iter().all(|d| {
                d.certify_nonvanishing_on_extended_range(ns, u, v_ext + 1)
                    .is_ok()
            });
            if dens_ok {
                valid_n_start = Some(ns);
                break;
            }
        }
        let Some(base_n_start) = valid_n_start else {
            continue;
        };

        // Collect universal candidate cert_den_factors from LCM of R_j denominators
        // (keeping only factors strictly non-vanishing on extended range 0 <= k <= U_ext(n) + 1).
        let mut lhs_den_lcm: BTreeMap<AffineNkFactor, usize> = BTreeMap::new();
        for term in &r_terms {
            for (f, &exp) in &term.den {
                if f.certify_nonvanishing_on_extended_range(base_n_start, u, v_ext + 1)
                    .is_ok()
                {
                    let e = lhs_den_lcm.entry(f.clone()).or_insert(0);
                    if exp > *e {
                        *e = exp;
                    }
                }
            }
        }
        let mut cert_den_factors: Vec<AffineNkFactor> = Vec::new();
        for (f, &exp) in &lhs_den_lcm {
            for _ in 0..exp {
                cert_den_factors.push(f.clone());
            }
        }
        if cert_den_factors.len() > MAX_DEN_FACTORS {
            continue;
        }

        // Build g_cur_den and g_nxt_den, then global lcm_den.
        let mut g_cur = RatBiv::one();
        let mut g_nxt = k_ratio.clone();
        let mut den_ok = true;
        for q in &cert_den_factors {
            if g_cur.div_affine_pow(q, 1).is_none()
                || g_nxt.div_affine_pow(&q.shift(0, 1), 1).is_none()
            {
                den_ok = false;
                break;
            }
        }
        if !den_ok {
            continue;
        }

        let mut lcm_den: BTreeMap<AffineNkFactor, usize> = BTreeMap::new();
        for term in r_terms.iter().chain([&g_cur, &g_nxt]) {
            for (f, &exp) in &term.den {
                let e = lcm_den.entry(f.clone()).or_insert(0);
                if exp > *e {
                    *e = exp;
                }
            }
        }

        let clear = |term: &RatBiv| -> BivMap {
            let mut poly = term.num.clone();
            if poly.is_zero() {
                return poly;
            }
            for (f, &lcm_exp) in &lcm_den {
                let cur_exp = term.den.get(f).copied().unwrap_or(0);
                let diff = lcm_exp - cur_exp;
                if diff > 0 {
                    poly = poly.mul(&BivMap::from_affine(f).pow(diff));
                }
            }
            poly
        };

        let m_j: Vec<BivMap> = r_terms.iter().map(&clear).collect();
        let m_cur = clear(&g_cur);
        let m_nxt = clear(&g_nxt);

        let max_j_dn = m_j.iter().map(BivMap::deg_n).max().unwrap_or(0);
        let max_j_dk = m_j.iter().map(BivMap::deg_k).max().unwrap_or(0);
        let max_g_dn = m_cur.deg_n().max(m_nxt.deg_n());
        let min_g_dk = m_cur.deg_k().min(m_nxt.deg_k());

        for deg_c in deg_c_min..=(deg_c_min + 1).min(max_deg_c) {
            let deg_an = (deg_c + max_j_dn)
                .saturating_sub(max_g_dn)
                .saturating_add(1)
                .min(10);
            let deg_ak = max_j_dk
                .saturating_sub(min_g_dk)
                .saturating_add(2)
                .clamp(1, 9);

            // Unknown layout:
            //   [0 .. (order+1)*(deg_c+1)): c_{j, a} (coeff of n^a in c_j(n))
            //   [c_count .. c_count + (deg_an+1)*deg_ak): g_{a, b} (coeff of n^a * k^b, b in 1..=deg_ak)
            let c_count = (order + 1) * (deg_c + 1);
            let g_count = (deg_an + 1) * deg_ak;
            let n_vars = c_count + g_count;
            if n_vars > 150 {
                continue;
            }

            // Build shifted monomials (k + 1)^b for b = 1..=deg_ak.
            let mut kp1_pows: Vec<Vec<BigRational>> = Vec::with_capacity(deg_ak + 1);
            kp1_pows.push(vec![BigRational::one()]);
            for b in 1..=deg_ak {
                let mut row = Vec::with_capacity(b + 1);
                for r in 0..=b {
                    row.push(BigRational::from_integer(exact_binom(b, r)));
                }
                kp1_pows.push(row);
            }

            // Collect monomial equations: map (dn, dk) -> sparse column entries (col_idx, coeff).
            let mut eq_map: BTreeMap<(usize, usize), Vec<(usize, BigRational)>> = BTreeMap::new();

            // Contributions from sum_j c_j(n) * M_j(n, k)
            for (j, mj) in m_j.iter().enumerate() {
                for a in 0..=deg_c {
                    let col = j * (deg_c + 1) + a;
                    for (&(dn, dk), val) in &mj.terms {
                        eq_map
                            .entry((dn + a, dk))
                            .or_default()
                            .push((col, val.clone()));
                    }
                }
            }

            // Contributions from M_cur(n, k) * n^a * k^b - M_nxt(n, k) * n^a * (k + 1)^b
            for a in 0..=deg_an {
                for (b, kp1_row) in kp1_pows.iter().enumerate().take(deg_ak + 1).skip(1) {
                    let col = c_count + a * deg_ak + (b - 1);
                    for (&(dn, dk), val) in &m_cur.terms {
                        eq_map
                            .entry((dn + a, dk + b))
                            .or_default()
                            .push((col, val.clone()));
                    }
                    for (&(dn, dk), val) in &m_nxt.terms {
                        for (r, binom_br) in kp1_row.iter().enumerate() {
                            let contrib = -(val * binom_br);
                            eq_map
                                .entry((dn + a, dk + r))
                                .or_default()
                                .push((col, contrib));
                        }
                    }
                }
            }

            // Stage 1: Fast F_p rank screening on the bivariate CT system!
            let mut fp_mat = Vec::with_capacity(eq_map.len());
            let mut fp_ok = true;
            for entries in eq_map.values() {
                let mut row = vec![0u64; n_vars];
                for (col, val) in entries {
                    let Some(fv) = fp_from_rat(val) else {
                        fp_ok = false;
                        break;
                    };
                    row[*col] = fp_add(row[*col], fv);
                }
                if !fp_ok {
                    break;
                }
                if row.iter().any(|&x| x != 0) {
                    fp_mat.push(row);
                }
            }
            if !fp_ok {
                continue;
            }
            let fp_ns = fp_nullspace(fp_mat, n_vars);
            let lead_start = order * (deg_c + 1);
            let fp_has_leading = fp_ns
                .iter()
                .any(|v| v[lead_start..c_count].iter().any(|&x| x != 0));
            if !fp_has_leading {
                continue;
            }

            // Stage 2: Exact BigRational Gaussian elimination!
            let mut q_mat = Vec::with_capacity(eq_map.len());
            for entries in eq_map.values() {
                let mut row = vec![BigRational::zero(); n_vars];
                for (col, val) in entries {
                    row[*col] = &row[*col] + val;
                }
                if row.iter().any(|x| !x.is_zero()) {
                    q_mat.push(row);
                }
            }
            let q_ns = rat_nullspace(q_mat, n_vars);
            // Prefer basis vectors with non-zero c_order(n) and minimal degree of c_order(n).
            let mut scored_vecs: Vec<(usize, &Vec<BigRational>)> = Vec::new();
            for v in &q_ns {
                if let Some(lead_deg) = (0..=deg_c).rev().find(|&a| !v[lead_start + a].is_zero()) {
                    scored_vecs.push((lead_deg, v));
                }
            }
            scored_vecs.sort_by_key(|&(d, _)| d);

            for (_, sol) in scored_vecs {
                let mut raw_c_polys = Vec::with_capacity(order + 1);
                for j in 0..=order {
                    let mut coeffs = Vec::with_capacity(deg_c + 1);
                    for a in 0..=deg_c {
                        coeffs.push(sol[j * (deg_c + 1) + a].clone());
                    }
                    while coeffs.last().is_some_and(Zero::is_zero) {
                        coeffs.pop();
                    }
                    raw_c_polys.push(UniPolyQ { coeffs });
                }

                let mut raw_cert_terms = BTreeMap::new();
                for a in 0..=deg_an {
                    for b in 1..=deg_ak {
                        let val = &sol[c_count + a * deg_ak + (b - 1)];
                        if !val.is_zero() {
                            raw_cert_terms.insert((a, b), val.clone());
                        }
                    }
                }
                let mut cert_map = BivMap {
                    terms: raw_cert_terms,
                };

                // Cancel pure-n factors in cert_den_factors that divide cert_num exactly.
                let mut reduced_den = Vec::new();
                for qf in &cert_den_factors {
                    if qf.ck.is_zero()
                        && !qf.cn.is_zero()
                        && let Some(divided) = cert_map.div_exact_pure_n(&qf.c0, &qf.cn)
                    {
                        cert_map = divided;
                        continue;
                    }
                    reduced_den.push(qf.clone());
                }

                let Some((norm_c, norm_cert)) = canonicalize_ct_polys(&raw_c_polys, &cert_map)
                else {
                    continue;
                };
                if norm_cert.terms.len() > MAX_BIV_INPUT_TERMS
                    || norm_cert.deg_n() > MAX_BIV_INPUT_DEG
                    || norm_cert.deg_k() > MAX_BIV_INPUT_DEG
                {
                    continue;
                }

                let cert_poly = norm_cert.to_biv_poly();
                for ns in base_n_start..=(base_n_start + 3) {
                    let cert = FiniteCreativeTelescopingCert {
                        summand: summand.clone(),
                        n_start: ns,
                        order,
                        c_polys: norm_c.clone(),
                        cert_num: cert_poly.clone(),
                        cert_den_factors: reduced_den.clone(),
                    };
                    if verify_creative_telescoping(&cert).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Order-1 ClosedHypergeomTerm Synthesis from Verified Recurrence
// ============================================================================

/// Factor a univariate polynomial `P(n)` of degree `<= 4` into linear factors over `Q`
/// with denominators in `1..=6` and integer roots/numerators in `-12..=12`.
/// Returns `(leading_coeff, roots_as_positive_shifts)` where `P(n) = lc * prod (n + r_i)`.
fn factor_linear_over_q(poly: &UniPolyQ) -> Option<(BigRational, Vec<BigRational>)> {
    if poly.is_zero() {
        return None;
    }
    let mut cur = poly.coeffs.clone();
    while cur.last().is_some_and(Zero::is_zero) {
        cur.pop();
    }
    let lc = cur.last()?.clone();
    let mut shifts = Vec::new();
    while cur.len() > 1 {
        let deg = cur.len() - 1;
        // Candidate roots x = -r where P(x) = 0 (so factor is (n - x) = (n + r)).
        let mut found_root = None;
        'search: for den in 1..=6i64 {
            for num in -24..=24i64 {
                if num.gcd(&den) != 1 {
                    continue;
                }
                let x = rat(num, den);
                let mut val = BigRational::zero();
                for c in cur.iter().rev() {
                    val = val * &x + c;
                }
                if val.is_zero() {
                    found_root = Some(x);
                    break 'search;
                }
            }
        }
        let root = found_root?;
        // Synthetic division by (n - root)
        let mut next = vec![BigRational::zero(); deg];
        let mut rem = cur[deg].clone();
        next[deg - 1] = rem.clone();
        for i in (1..deg).rev() {
            rem = &cur[i] + &rem * &root;
            next[i - 1] = rem.clone();
        }
        cur = next;
        shifts.push(-root); // (n + shift)
    }
    Some((lc, shifts))
}

/// Automatically synthesize a [`ClosedHypergeomTerm`] from a verified order-1 CT certificate
/// `c_1(n) S(n + 1) + c_0(n) S(n) = 0`, returning a verified `HypergeomTransformCert`.
fn synthesize_order1_closed_transform(
    ct: &FiniteCreativeTelescopingCert,
) -> Option<HypergeomTransformCert> {
    if ct.order != 1 {
        return None;
    }
    let n_start = ct.n_start;
    let s_start = ct.summand.eval_sum(n_start).ok()?;
    if s_start.is_zero() {
        return None;
    }
    // S(n + 1) / S(n) = -c_0(n) / c_1(n).
    let neg_c0 = ct.c_polys[0].scale(&rat_int(-1));
    let (lc_num, mut num_shifts) = factor_linear_over_q(&neg_c0)?;
    let (lc_den, mut den_shifts) = factor_linear_over_q(&ct.c_polys[1])?;
    let z_n = lc_num / lc_den;
    if z_n.is_zero() {
        return None;
    }

    // Cancel identical shifts between numerator and denominator.
    let mut i = 0;
    while i < num_shifts.len() {
        if let Some(pos) = den_shifts.iter().position(|d| d == &num_shifts[i]) {
            num_shifts.remove(i);
            den_shifts.remove(pos);
        } else {
            i += 1;
        }
    }

    // Require every shift r to satisfy r > 0 (since ClosedPochhammer requires base > 0)
    // when n_start == 0; or shift appropriately if r + n_start > 0.
    // Specifically: prod_{m=0}^{n-1} (m + r) = (r)_n if r > 0!
    // What if a shift r <= 0 (only possible if n_start > 0)? Handle via (r + k)_{n - k} or skip.
    let mut poch_counts: BTreeMap<BigRational, i8> = BTreeMap::new();
    for r in &num_shifts {
        if !r.is_positive() {
            return None;
        }
        *poch_counts.entry(r.clone()).or_insert(0) += 1;
    }
    for r in &den_shifts {
        if !r.is_positive() {
            return None;
        }
        *poch_counts.entry(r.clone()).or_insert(0) -= 1;
    }

    let mut pochhammer_factors = Vec::new();
    for (base, power) in poch_counts {
        if power == 0 {
            continue;
        }
        if power.unsigned_abs() > 6 {
            return None;
        }
        pochhammer_factors.push(ClosedPochhammer {
            base,
            stride_n: 1,
            offset: 0,
            power,
        });
    }

    // Match constant prefactor at n = n_start.
    let probe_term = ClosedHypergeomTerm {
        z_n: z_n.clone(),
        poly_num: UniPolyQ::one(),
        den_factors: vec![],
        binom_factors: vec![],
        pochhammer_factors: pochhammer_factors.clone(),
    };
    let probe_val = probe_term.eval_at(n_start).ok()?;
    if probe_val.is_zero() {
        return None;
    }
    let scale = s_start / probe_val;
    let term = ClosedHypergeomTerm {
        z_n,
        poly_num: UniPolyQ::constant(scale),
        den_factors: vec![],
        binom_factors: vec![],
        pochhammer_factors,
    };
    let transform = HypergeomTransformCert {
        lhs: ct.clone(),
        rhs: TransformRhs::ClosedTerm(term),
    };
    if verify_hypergeom_transform(&transform).is_ok() {
        Some(transform)
    } else {
        None
    }
}

// ============================================================================
// Pretty-Printing and Triviality Filtering for FiniteHypergeomSummand
// ============================================================================

fn format_summand(s: &FiniteHypergeomSummand) -> String {
    let mut parts = Vec::new();
    let u_str = match (s.support_slope, s.support_offset) {
        (1, 0) => "n".to_string(),
        (1, v) => format!("n+{v}"),
        (u, 0) => format!("{u}n"),
        (u, v) => format!("{u}n+{v}"),
    };
    if s.support_binom_pow == 1 {
        parts.push(format!("C({u_str},k)"));
    } else {
        parts.push(format!("C({u_str},k)^{}", s.support_binom_pow));
    }
    for b in &s.binom_factors {
        match b {
            ExtraBinomFactor::UpperNkLowerK {
                top_n,
                top_k,
                top_c,
                power,
            } => {
                let mut top = Vec::new();
                if *top_n > 0 {
                    top.push(if *top_n == 1 {
                        "n".to_string()
                    } else {
                        format!("{top_n}n")
                    });
                }
                if *top_k > 0 {
                    top.push(if *top_k == 1 {
                        "k".to_string()
                    } else {
                        format!("{top_k}k")
                    });
                }
                if *top_c > 0 {
                    top.push(format!("{top_c}"));
                }
                let top_s = top.join("+");
                if *power == 1 {
                    parts.push(format!("C({top_s},k)"));
                } else {
                    parts.push(format!("C({top_s},k)^{power}"));
                }
            }
            ExtraBinomFactor::RisingPochhammer {
                base,
                is_len_k,
                slope_n,
                offset,
                power,
            } => {
                let base_s = if *slope_n == 0 {
                    rat_str(base)
                } else if *slope_n == 1 {
                    format!("{}+n", rat_str(base))
                } else {
                    format!("{}+{slope_n}n", rat_str(base))
                };
                let len_s = if *is_len_k {
                    if *offset == 0 {
                        "k".to_string()
                    } else {
                        format!("k+{offset}")
                    }
                } else if *offset == 0 {
                    format!("{slope_n}n")
                } else {
                    format!("{slope_n}n+{offset}")
                };
                if *power == 1 {
                    parts.push(format!("({base_s})_{{{len_s}}}"));
                } else {
                    parts.push(format!("({base_s})_{{{len_s}}}^{power}"));
                }
            }
        }
    }
    if !s.z_k.is_one() {
        parts.push(format!("({})^k", rat_str(&s.z_k)));
    }
    let inner = parts.join(" * ");
    let mut prefix = String::new();
    if !s.z_n.is_one() {
        prefix.push_str(&format!("({})^n * ", rat_str(&s.z_n)));
    }
    if !s.den_factors.is_empty() {
        let dens: Vec<String> = s
            .den_factors
            .iter()
            .map(|d| {
                format!(
                    "({}+{}n+{}k)",
                    rat_str(&d.c0),
                    rat_str(&d.cn),
                    rat_str(&d.ck)
                )
            })
            .collect();
        return format!(
            "{prefix}sum_{{k=0}}^{{{u_str}}} {inner} / ({})",
            dens.join("*")
        );
    }
    format!("{prefix}sum_{{k=0}}^{{{u_str}}} {inner}")
}

fn format_closed_term(t: &ClosedHypergeomTerm) -> String {
    let mut parts = Vec::new();
    if t.poly_num.coeffs.len() == 1 {
        if !t.poly_num.coeffs[0].is_one() {
            parts.push(rat_str(&t.poly_num.coeffs[0]));
        }
    } else if !t.poly_num.is_zero() {
        parts.push(format_unipoly(&t.poly_num));
    }
    if !t.z_n.is_one() {
        parts.push(format!("({})^n", rat_str(&t.z_n)));
    }
    for b in &t.binom_factors {
        let top = if b.top_c == 0 {
            format!("{}n", b.top_n)
        } else {
            format!("{}n+{}", b.top_n, b.top_c)
        };
        let bot = if b.bot_c == 0 {
            format!("{}n", b.bot_n)
        } else {
            format!("{}n+{}", b.bot_n, b.bot_c)
        };
        if b.power == 1 {
            parts.push(format!("C({top},{bot})"));
        } else {
            parts.push(format!("C({top},{bot})^{}", b.power));
        }
    }
    for p in &t.pochhammer_factors {
        let len = if p.stride_n == 1 && p.offset == 0 {
            "n".to_string()
        } else if p.offset == 0 {
            format!("{}n", p.stride_n)
        } else {
            format!("{}n+{}", p.stride_n, p.offset)
        };
        if p.power == 1 {
            parts.push(format!("({})_{{{len}}}", rat_str(&p.base)));
        } else {
            parts.push(format!("({})_{{{len}}}^{}", rat_str(&p.base), p.power));
        }
    }
    let num_str = if parts.is_empty() {
        "1".to_string()
    } else {
        parts.join(" * ")
    };
    if t.den_factors.is_empty() {
        num_str
    } else {
        let dens: Vec<String> = t.den_factors.iter().map(format_unipoly).collect();
        format!("({num_str}) / ({})", dens.join(" * "))
    }
}

fn format_unipoly(p: &UniPolyQ) -> String {
    let mut terms = Vec::new();
    for (deg, c) in p.coeffs.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let neg = c.is_negative();
        let ac = c.abs();
        let body = match deg {
            0 => rat_str(&ac),
            1 => {
                if ac.is_one() {
                    "n".to_string()
                } else {
                    format!("{}*n", rat_str(&ac))
                }
            }
            d => {
                if ac.is_one() {
                    format!("n^{d}")
                } else {
                    format!("{}*n^{d}", rat_str(&ac))
                }
            }
        };
        if terms.is_empty() {
            if neg {
                terms.push(format!("-{body}"));
            } else {
                terms.push(body);
            }
        } else if neg {
            terms.push(format!(" - {body}"));
        } else {
            terms.push(format!(" + {body}"));
        }
    }
    if terms.is_empty() {
        "0".to_string()
    } else {
        terms.concat()
    }
}

/// True if two finite summands are trivially equivalent: either identical term-by-term
/// `F1(n, k) == F2(n, k)`, or exact reversal `F1(n, k) == F2(n, U(n) - k)`, or constant
/// scalar rescaling of either across `n = 1..=5`.
fn is_trivial_sum_pair(a: &FiniteHypergeomSummand, b: &FiniteHypergeomSummand) -> bool {
    let mut all_same = true;
    let mut all_rev = true;
    for n in 1..=5usize {
        let ua = a.upper_bound(n);
        let ub = b.upper_bound(n);
        if ua != ub {
            all_same = false;
            all_rev = false;
            break;
        }
        for k in 0..=ua {
            let Ok(va) = a.eval_term(n, k as i64) else {
                return true;
            };
            let Ok(vb) = b.eval_term(n, k as i64) else {
                return true;
            };
            let Ok(vb_rev) = b.eval_term(n, (ub - k) as i64) else {
                return true;
            };
            if va != vb {
                all_same = false;
            }
            if va != vb_rev {
                all_rev = false;
            }
        }
    }
    all_same || all_rev
}

/// True if a `Sum == ClosedTerm` transform is trivial (e.g. only `k = 0` contributes, or
/// simple geometric binomial theorem `(1 + z)^n` with `support_binom_pow == 1` and no extra factors).
fn is_trivial_closed_transform(lhs: &FiniteHypergeomSummand) -> bool {
    lhs.support_binom_pow == 1 && lhs.binom_factors.is_empty() && lhs.den_factors.is_empty()
}

// ============================================================================
// Campaign 9A: Candidate Generation & Transform Discovery
// ============================================================================

fn build_campaign_9a_candidates() -> Vec<FiniteHypergeomSummand> {
    let mut out = Vec::new();
    let one = BigRational::one();

    // A1: Asymmetric binomial powers C(n,k)^p C(n+k,k)^q C(2k,k)^r z_k^k z_n^n
    let zk_rich = [
        rat_int(1),
        rat_int(-1),
        rat_int(2),
        rat_int(-2),
        rat_int(3),
        rat_int(-3),
        rat_int(4),
        rat_int(-4),
        rat(1, 2),
        rat(-1, 2),
        rat(1, 4),
        rat(-1, 4),
        rat(3, 2),
        rat(-3, 2),
        rat(2, 3),
        rat(-2, 3),
        rat(1, 8),
        rat(-1, 8),
    ];
    let zk_core = [
        rat_int(1),
        rat_int(-1),
        rat_int(2),
        rat_int(-2),
        rat_int(4),
        rat_int(-4),
        rat(1, 2),
        rat(-1, 2),
        rat(1, 4),
        rat(-1, 4),
    ];
    let zn_set = [
        rat_int(1),
        rat_int(-1),
        rat_int(2),
        rat(1, 2),
        rat_int(3),
        rat(1, 3),
    ];

    for p in 1..=3u8 {
        for q in 0..=2i8 {
            for r in -1..=2i8 {
                let weight =
                    usize::from(p) + usize::from(q.unsigned_abs()) + usize::from(r.unsigned_abs());
                if weight > 4 || (p == 1 && q == 0 && r == 0) {
                    continue;
                }
                if r == 2 && (p > 1 || q > 0) {
                    continue;
                }
                if r == -1 && (p > 2 || q > 1) {
                    continue;
                }
                let zks: &[BigRational] = if weight <= 2 { &zk_rich } else { &zk_core };
                let zns: &[BigRational] = if weight <= 2 && r == 0 {
                    &zn_set
                } else {
                    &zn_set[..2]
                };
                for zk in zks {
                    for zn in zns {
                        let mut binom_factors = Vec::new();
                        if q != 0 {
                            binom_factors.push(ExtraBinomFactor::UpperNkLowerK {
                                top_n: 1,
                                top_k: 1,
                                top_c: 0,
                                power: q,
                            });
                        }
                        if r != 0 {
                            binom_factors.push(ExtraBinomFactor::UpperNkLowerK {
                                top_n: 0,
                                top_k: 2,
                                top_c: 0,
                                power: r,
                            });
                        }
                        out.push(FiniteHypergeomSummand {
                            support_slope: 1,
                            support_offset: 0,
                            support_binom_pow: p,
                            z_n: zn.clone(),
                            z_k: zk.clone(),
                            poly_num: BivPolyQ::one(),
                            den_factors: vec![],
                            binom_factors,
                        });
                    }
                }
            }
        }
    }

    // A2: Half-integer & third-integer Pochhammer sums:
    //   (a) C(n,k) * (a)_k / (b)_k * z_k^k * z_n^n  (Chu-Vandermonde & Pfaff-Euler transformations)
    let a_vals = [
        rat(1, 2),
        rat(3, 2),
        rat(1, 3),
        rat(2, 3),
        rat(1, 4),
        rat(3, 4),
        rat_int(1),
    ];
    let b_vals = [rat_int(1), rat(3, 2), rat(5, 2), rat_int(2), rat_int(3)];
    let zk_poch = [
        rat_int(1),
        rat_int(-1),
        rat_int(2),
        rat_int(-2),
        rat(1, 2),
        rat(-1, 2),
        rat(1, 3),
        rat(-1, 3),
        rat(1, 4),
        rat(-1, 4),
    ];
    let zn_poch = [rat_int(1), rat_int(-1), rat_int(2), rat(1, 2), rat_int(3)];
    for a in &a_vals {
        for b in &b_vals {
            if a == b {
                continue;
            }
            for zk in &zk_poch {
                for zn in &zn_poch {
                    let bf = vec![
                        ExtraBinomFactor::RisingPochhammer {
                            base: a.clone(),
                            is_len_k: true,
                            slope_n: 0,
                            offset: 0,
                            power: 1,
                        },
                        ExtraBinomFactor::RisingPochhammer {
                            base: b.clone(),
                            is_len_k: true,
                            slope_n: 0,
                            offset: 0,
                            power: -1,
                        },
                    ];
                    out.push(FiniteHypergeomSummand {
                        support_slope: 1,
                        support_offset: 0,
                        support_binom_pow: 1,
                        z_n: zn.clone(),
                        z_k: zk.clone(),
                        poly_num: BivPolyQ::one(),
                        den_factors: vec![],
                        binom_factors: bf,
                    });
                }
            }
        }
    }

    //   (b) C(n,k) C(n+k,k) * (a)_k / (b)_k * z_k^k  (Clausen, Legendre-squared, Whipple)
    for a in &[rat(1, 2), rat(3, 2), rat(1, 3), rat(2, 3)] {
        for b in &[rat_int(1), rat(3, 2), rat_int(2)] {
            if a == b {
                continue;
            }
            for zk in &[
                rat_int(1),
                rat_int(-1),
                rat_int(2),
                rat_int(-2),
                rat(1, 2),
                rat(-1, 2),
                rat(1, 4),
                rat(-1, 4),
            ] {
                out.push(FiniteHypergeomSummand {
                    support_slope: 1,
                    support_offset: 0,
                    support_binom_pow: 1,
                    z_n: one.clone(),
                    z_k: zk.clone(),
                    poly_num: BivPolyQ::one(),
                    den_factors: vec![],
                    binom_factors: vec![
                        ExtraBinomFactor::UpperNkLowerK {
                            top_n: 1,
                            top_k: 1,
                            top_c: 0,
                            power: 1,
                        },
                        ExtraBinomFactor::RisingPochhammer {
                            base: a.clone(),
                            is_len_k: true,
                            slope_n: 0,
                            offset: 0,
                            power: 1,
                        },
                        ExtraBinomFactor::RisingPochhammer {
                            base: b.clone(),
                            is_len_k: true,
                            slope_n: 0,
                            offset: 0,
                            power: -1,
                        },
                    ],
                });
            }
        }
    }

    //   (c) Balanced Pfaff-Saalschütz 3F2(1) families:
    //       C(n,k) * C(n+c, k)^(-1) * (a)_k * (b)_k / ((1)_k * (d)_k)
    //       Balanced condition: 1 + d - a - b = c + 1 => d = a + b + c.
    for &(a_num, a_den) in &[(1, 2), (3, 2), (1, 3), (2, 3), (1, 4), (3, 4)] {
        for &(b_num, b_den) in &[(1, 2), (3, 2), (1, 3), (2, 3), (1, 1)] {
            let a = rat(a_num, a_den);
            let b = rat(b_num, b_den);
            if a > b {
                continue;
            }
            for c in 1usize..=2 {
                let d = &a + &b + rat_usize(c);
                let mut bf = vec![ExtraBinomFactor::UpperNkLowerK {
                    top_n: 1,
                    top_k: 0,
                    top_c: c,
                    power: -1,
                }];
                if a == b {
                    bf.push(ExtraBinomFactor::RisingPochhammer {
                        base: a.clone(),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: 2,
                    });
                } else {
                    bf.push(ExtraBinomFactor::RisingPochhammer {
                        base: a.clone(),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: 1,
                    });
                    bf.push(ExtraBinomFactor::RisingPochhammer {
                        base: b.clone(),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: 1,
                    });
                }
                bf.push(ExtraBinomFactor::RisingPochhammer {
                    base: rat_int(1),
                    is_len_k: true,
                    slope_n: 0,
                    offset: 0,
                    power: -1,
                });
                bf.push(ExtraBinomFactor::RisingPochhammer {
                    base: d,
                    is_len_k: true,
                    slope_n: 0,
                    offset: 0,
                    power: -1,
                });
                out.push(FiniteHypergeomSummand {
                    support_slope: 1,
                    support_offset: 0,
                    support_binom_pow: 1,
                    z_n: one.clone(),
                    z_k: one.clone(),
                    poly_num: BivPolyQ::one(),
                    den_factors: vec![],
                    binom_factors: bf,
                });
            }
        }
    }

    //   (d) Explicit affine denominator family: sum C(n,k) (-1)^k / (2k + 1) = (1)_n / (3/2)_n
    //       and sum C(n,k) (-1)^k / (3k + 1), sum C(n,k) (-1)^k / (k + 1), etc.
    for &(c0, ck) in &[(1, 1), (2, 1), (1, 2), (3, 2), (1, 3), (2, 3)] {
        out.push(FiniteHypergeomSummand {
            support_slope: 1,
            support_offset: 0,
            support_binom_pow: 1,
            z_n: one.clone(),
            z_k: rat_int(-1),
            poly_num: BivPolyQ::one(),
            den_factors: vec![AffineNkFactor::from_ints(c0, 0, ck)],
            binom_factors: vec![],
        });
    }

    // A3: Double-slope C(2n, k) sums (Dixon, Vandermonde-2n, Delannoy-2n, Clausen-2n)
    for p in 1..=3u8 {
        for zk in &[rat_int(1), rat_int(-1), rat_int(2), rat_int(-2)] {
            if p == 1 && (zk == &rat_int(1) || zk == &rat_int(-1)) {
                continue;
            }
            out.push(FiniteHypergeomSummand {
                support_slope: 2,
                support_offset: 0,
                support_binom_pow: p,
                z_n: one.clone(),
                z_k: zk.clone(),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
            });
        }
    }
    // Delannoy-2n partner: C(2n, k) C(2n+k, k)
    out.push(FiniteHypergeomSummand {
        support_slope: 2,
        support_offset: 0,
        support_binom_pow: 1,
        z_n: one.clone(),
        z_k: one.clone(),
        poly_num: BivPolyQ::one(),
        den_factors: vec![],
        binom_factors: vec![ExtraBinomFactor::UpperNkLowerK {
            top_n: 2,
            top_k: 1,
            top_c: 0,
            power: 1,
        }],
    });

    // A4: Sheppard non-balanced 3F2(1) transformation pairs (order-2 & order-3 Sum == Sum):
    //   For d = e = b + m (m in {3, 4}), c = b + cb:
    //   LHS = sum_{k=0}^n C(n,k) * (-1)^k * (b)_k * (c)_k / (b + m)_k^2
    //   RHS = ((m)_n^2 / (b + m)_n^2) *
    //         sum_{k=0}^n C(n,k) * C(n + 2m - cb - 1, k) * C(n + m - 1, k)^(-2) * (b)_k / (1)_k
    // Note m - 1 >= order satisfies verify_creative_telescoping's extended top >= k guard,
    // and (m)_n^2 / (b + m)_n^2 uses only 2 extra Pochhammer factors (total <= 6 <= MAX_EXTRA_FACTORS).
    let sheppard_sym_params: &[(i64, i64, usize, usize)] = &[
        // (b_num, b_den, m = d - b = e - b, cb = c - b)
        (1, 2, 3, 0), // b=1/2, c=1/2, d=e=7/2 => m1=2, m_top=5
        (1, 2, 3, 1), // b=1/2, c=3/2, d=e=7/2 => m1=2, m_top=4
        (1, 3, 3, 0), // b=1/3, c=1/3, d=e=10/3 => m1=2, m_top=5
        (2, 3, 3, 0), // b=2/3, c=2/3, d=e=11/3 => m1=2, m_top=5
        (1, 2, 4, 0), // b=1/2, c=1/2, d=e=9/2 => m1=3, m_top=7
        (1, 2, 4, 1), // b=1/2, c=3/2, d=e=9/2 => m1=3, m_top=6
        (1, 3, 4, 0), // b=1/3, c=1/3, d=e=13/3 => m1=3, m_top=7
        (1, 4, 4, 0), // b=1/4, c=1/4, d=e=17/4 => m1=3, m_top=7
    ];
    for &(bn, bd, m_shift, cb) in sheppard_sym_params {
        let b = rat(bn, bd);
        let c = &b + rat_usize(cb);
        let d = &b + rat_usize(m_shift);
        let m1 = m_shift - 1;
        let m_top = 2 * m_shift - cb - 1;
        // LHS
        let mut lhs_bf = Vec::new();
        if cb == 0 {
            lhs_bf.push(ExtraBinomFactor::RisingPochhammer {
                base: b.clone(),
                is_len_k: true,
                slope_n: 0,
                offset: 0,
                power: 2,
            });
        } else {
            lhs_bf.push(ExtraBinomFactor::RisingPochhammer {
                base: b.clone(),
                is_len_k: true,
                slope_n: 0,
                offset: 0,
                power: 1,
            });
            lhs_bf.push(ExtraBinomFactor::RisingPochhammer {
                base: c,
                is_len_k: true,
                slope_n: 0,
                offset: 0,
                power: 1,
            });
        }
        lhs_bf.push(ExtraBinomFactor::RisingPochhammer {
            base: d.clone(),
            is_len_k: true,
            slope_n: 0,
            offset: 0,
            power: -2,
        });
        out.push(FiniteHypergeomSummand {
            support_slope: 1,
            support_offset: 0,
            support_binom_pow: 1,
            z_n: one.clone(),
            z_k: rat_int(-1),
            poly_num: BivPolyQ::one(),
            den_factors: vec![],
            binom_factors: lhs_bf,
        });
        // RHS (6 extra factors)
        out.push(FiniteHypergeomSummand {
            support_slope: 1,
            support_offset: 0,
            support_binom_pow: 1,
            z_n: one.clone(),
            z_k: one.clone(),
            poly_num: BivPolyQ::one(),
            den_factors: vec![],
            binom_factors: vec![
                ExtraBinomFactor::RisingPochhammer {
                    base: rat_usize(m_shift),
                    is_len_k: false,
                    slope_n: 1,
                    offset: 0,
                    power: 2,
                },
                ExtraBinomFactor::RisingPochhammer {
                    base: d,
                    is_len_k: false,
                    slope_n: 1,
                    offset: 0,
                    power: -2,
                },
                ExtraBinomFactor::UpperNkLowerK {
                    top_n: 1,
                    top_k: 0,
                    top_c: m_top,
                    power: 1,
                },
                ExtraBinomFactor::UpperNkLowerK {
                    top_n: 1,
                    top_k: 0,
                    top_c: m1,
                    power: -2,
                },
                ExtraBinomFactor::RisingPochhammer {
                    base: b,
                    is_len_k: true,
                    slope_n: 0,
                    offset: 0,
                    power: 1,
                },
                ExtraBinomFactor::RisingPochhammer {
                    base: rat_int(1),
                    is_len_k: true,
                    slope_n: 0,
                    offset: 0,
                    power: -1,
                },
            ],
        });
    }

    out
}

#[derive(Clone)]
struct ProvedTransform9A {
    id: String,
    kind: String, // "Sum == Sum" or "Sum == ClosedTerm"
    order: usize,
    n_start: usize,
    lhs_desc: String,
    rhs_desc: String,
    recurrence_desc: String,
    first_terms: Vec<String>,
    cert: HypergeomTransformCert,
}

fn format_recurrence(c_polys: &[UniPolyQ]) -> String {
    let mut parts = Vec::new();
    for (j, cp) in c_polys.iter().enumerate().rev() {
        if cp.is_zero() {
            continue;
        }
        let s_str = if j == 0 {
            "S(n)".to_string()
        } else {
            format!("S(n+{j})")
        };
        parts.push(format!("({})*{}", format_unipoly(cp), s_str));
    }
    format!("{} = 0", parts.join(" + "))
}

fn run_campaign_9a() -> (usize, usize, Vec<ProvedTransform9A>) {
    let candidates = build_campaign_9a_candidates();
    let total_candidates = candidates.len();

    // Step 1: Fast parallel F_p sequence evaluation + grouping + order-1 detection.
    struct Screened {
        idx: usize,
        seq_key: Vec<u64>,
        min_order: Option<usize>,
    }

    let screened: Vec<Screened> = candidates
        .par_iter()
        .enumerate()
        .filter_map(|(idx, s)| {
            let seq = eval_sum_seq_fp(s, 18)?;
            if seq.iter().take(6).all(|&x| x == 0) {
                return None;
            }
            let recs = screen_recurrence_order_fp(&seq, 0, 3, 4);
            let min_order = recs.first().map(|&(o, _)| o);
            Some(Screened {
                idx,
                seq_key: seq[..12].to_vec(),
                min_order,
            })
        })
        .collect();

    // Group by identical sequence S(0..12) mod p to prioritize Sum == Sum collision groups,
    // plus keep all order-1 candidates (for Sum == ClosedTerm) and select order-2/3 benchmarks.
    let mut seq_groups: BTreeMap<Vec<u64>, Vec<usize>> = BTreeMap::new();
    let mut selected_indices: BTreeSet<usize> = BTreeSet::new();
    for sc in &screened {
        seq_groups
            .entry(sc.seq_key.clone())
            .or_default()
            .push(sc.idx);
        if sc.min_order == Some(1) {
            selected_indices.insert(sc.idx);
        }
    }
    for indices in seq_groups.values() {
        if indices.len() >= 2 {
            // Check if at least one non-trivial pair exists in this sequence collision group.
            let first = &candidates[indices[0]];
            let has_nontrivial = indices[1..]
                .iter()
                .any(|&j| !is_trivial_sum_pair(first, &candidates[j]));
            if has_nontrivial {
                // Keep up to 4 distinct representatives per collision group.
                let mut reps: Vec<usize> = vec![indices[0]];
                for &j in &indices[1..] {
                    if reps
                        .iter()
                        .all(|&r| !is_trivial_sum_pair(&candidates[r], &candidates[j]))
                    {
                        reps.push(j);
                        if reps.len() >= 4 {
                            break;
                        }
                    }
                }
                for r in reps {
                    selected_indices.insert(r);
                }
            }
        }
    }

    let selected_vec: Vec<usize> = selected_indices.into_iter().collect();

    // Step 2: Parallel automated Zeilberger CT synthesis & verification!
    let verified_cts: Vec<(usize, FiniteCreativeTelescopingCert)> = selected_vec
        .par_iter()
        .filter_map(|&idx| {
            let ct = synthesize_ct_cert(&candidates[idx], 3)?;
            Some((idx, ct))
        })
        .collect();
    let ct_verified_count = verified_cts.len();

    // Step 3: Group verified CT certs by exact canonical (n_start, order, c_polys) and
    // build verified non-trivial HypergeomTransformCerts.
    let mut rec_groups: BTreeMap<(usize, usize, String), Vec<FiniteCreativeTelescopingCert>> =
        BTreeMap::new();
    for (_, ct) in &verified_cts {
        let key = (ct.n_start, ct.order, format_recurrence(&ct.c_polys));
        rec_groups.entry(key).or_default().push(ct.clone());
    }

    let mut proved_transforms: Vec<ProvedTransform9A> = Vec::new();
    let mut seen_sum_pairs: BTreeSet<(Vec<BigRational>, String, String)> = BTreeSet::new();
    let mut seen_closed_seqs: BTreeSet<(Vec<BigRational>, String)> = BTreeSet::new();
    let mut next_id = 1usize;

    // (a) Sum == Sum pairs from identical verified recurrences.
    for group in rec_groups.values() {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let a = &group[i];
                let b = &group[j];
                if is_trivial_sum_pair(&a.summand, &b.summand) {
                    continue;
                }
                let tr = HypergeomTransformCert {
                    lhs: a.clone(),
                    rhs: TransformRhs::Sum(Box::new(b.clone())),
                };
                if verify_hypergeom_transform(&tr).is_ok() {
                    let seq_exact: Vec<BigRational> = (0..6)
                        .filter_map(|n| a.summand.eval_sum(a.n_start + n).ok())
                        .collect();
                    let ld = format_summand(&a.summand);
                    let rd = format_summand(&b.summand);
                    let pair_key = if ld <= rd {
                        (seq_exact.clone(), ld.clone(), rd.clone())
                    } else {
                        (seq_exact.clone(), rd.clone(), ld.clone())
                    };
                    if seen_sum_pairs.insert(pair_key) {
                        proved_transforms.push(ProvedTransform9A {
                            id: format!("9A-{next_id:03}"),
                            kind: "Sum == Sum".to_string(),
                            order: a.order,
                            n_start: a.n_start,
                            lhs_desc: ld,
                            rhs_desc: rd,
                            recurrence_desc: format_recurrence(&a.c_polys),
                            first_terms: seq_exact.iter().take(5).map(rat_str).collect(),
                            cert: tr,
                        });
                        next_id += 1;
                    }
                }
            }
        }
    }

    // (b) Sum == ClosedTerm pairs from order-1 verified CT certificates.
    for (_, ct) in &verified_cts {
        if ct.order != 1 || is_trivial_closed_transform(&ct.summand) {
            continue;
        }
        if let Some(tr) = synthesize_order1_closed_transform(ct) {
            let seq_exact: Vec<BigRational> = (0..6)
                .filter_map(|n| ct.summand.eval_sum(ct.n_start + n).ok())
                .collect();
            let ld = format_summand(&ct.summand);
            if seen_closed_seqs.insert((seq_exact.clone(), ld.clone())) {
                let rd = match &tr.rhs {
                    TransformRhs::ClosedTerm(term) => format_closed_term(term),
                    TransformRhs::Sum(s) => format_summand(&s.summand),
                };
                proved_transforms.push(ProvedTransform9A {
                    id: format!("9A-{next_id:03}"),
                    kind: "Sum == ClosedTerm".to_string(),
                    order: ct.order,
                    n_start: ct.n_start,
                    lhs_desc: ld,
                    rhs_desc: rd,
                    recurrence_desc: format_recurrence(&ct.c_polys),
                    first_terms: seq_exact.iter().take(5).map(rat_str).collect(),
                    cert: tr,
                });
                next_id += 1;
            }
        }
    }

    // Sort: Sum == Sum (descending order) first, then Sum == ClosedTerm.
    proved_transforms.sort_by(|a, b| {
        let ka = if a.kind == "Sum == Sum" { 0 } else { 1 };
        let kb = if b.kind == "Sum == Sum" { 0 } else { 1 };
        ka.cmp(&kb)
            .then_with(|| b.order.cmp(&a.order))
            .then_with(|| a.lhs_desc.cmp(&b.lhs_desc))
    });
    for (i, item) in proved_transforms.iter_mut().enumerate() {
        item.id = format!("9A-{:03}", i + 1);
    }

    (total_candidates, ct_verified_count, proved_transforms)
}

// ============================================================================
// Campaign 9B: Infinite-Series Transformations + PSLQ + WZ Chaining
// ============================================================================

#[derive(Clone)]
struct WeightSpec {
    label: String,
    rate_label: String,
    term: ClosedHypergeomTerm,
}

fn build_campaign_9b_weights() -> Vec<WeightSpec> {
    let mut out = Vec::new();
    let rates: &[(&str, i64, i64)] = &[
        ("1/2", 1, 2),
        ("1/4", 1, 4),
        ("-1/4", -1, 4),
        ("1/8", 1, 8),
        ("-1/8", -1, 8),
        ("1/16", 1, 16),
        ("4/27", 4, 27),
        ("-1/27", -1, 27),
    ];

    // Pure geometric + simple rational denominators
    for &(r_lbl, rn, rd) in rates {
        let z = rat(rn, rd);
        out.push(WeightSpec {
            label: format!("({r_lbl})^n"),
            rate_label: r_lbl.to_string(),
            term: ClosedHypergeomTerm {
                z_n: z.clone(),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
        });
        out.push(WeightSpec {
            label: format!("({r_lbl})^n / (n+1)"),
            rate_label: r_lbl.to_string(),
            term: ClosedHypergeomTerm {
                z_n: z.clone(),
                poly_num: UniPolyQ::one(),
                den_factors: vec![UniPolyQ::from_ints(&[1, 1])],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
        });
        out.push(WeightSpec {
            label: format!("({r_lbl})^n / (2n+1)"),
            rate_label: r_lbl.to_string(),
            term: ClosedHypergeomTerm {
                z_n: z.clone(),
                poly_num: UniPolyQ::one(),
                den_factors: vec![UniPolyQ::from_ints(&[1, 2])],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
        });
        out.push(WeightSpec {
            label: format!("({r_lbl})^n / (n+1)^2"),
            rate_label: r_lbl.to_string(),
            term: ClosedHypergeomTerm {
                z_n: z.clone(),
                poly_num: UniPolyQ::one(),
                den_factors: vec![UniPolyQ::from_ints(&[1, 1]), UniPolyQ::from_ints(&[1, 1])],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
        });
    }

    // Binomial-weighted denominators (yielding rich transcendental closed forms!)
    type BinomWeightEntry<'a> = (
        &'a str,
        &'a str,
        BigRational,
        Vec<UniPolyQ>,
        Vec<UpperLowerN>,
    );
    let binom_specs: Vec<BinomWeightEntry<'_>> = vec![
        (
            "1 / ((n+1) * C(2n,n))",
            "1/4",
            rat_int(1),
            vec![UniPolyQ::from_ints(&[1, 1])],
            vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
        ),
        (
            "1 / ((2n+1) * C(2n,n))",
            "1/4",
            rat_int(1),
            vec![UniPolyQ::from_ints(&[1, 2])],
            vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
        ),
        (
            "(-1)^n / ((n+1)^2 * C(2n,n))",
            "-1/4",
            rat_int(-1),
            vec![UniPolyQ::from_ints(&[1, 1]), UniPolyQ::from_ints(&[1, 1])],
            vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
        ),
        (
            "1 / ((n+1)^2 * C(2n,n))",
            "1/4",
            rat_int(1),
            vec![UniPolyQ::from_ints(&[1, 1]), UniPolyQ::from_ints(&[1, 1])],
            vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
        ),
        (
            "(-1)^n / ((n+1)^3 * C(2n,n) * C(2n+2,n+1))",
            "-1/16",
            rat_int(-1),
            vec![
                UniPolyQ::from_ints(&[1, 1]),
                UniPolyQ::from_ints(&[1, 1]),
                UniPolyQ::from_ints(&[1, 1]),
            ],
            vec![
                UpperLowerN {
                    top_n: 2,
                    top_c: 0,
                    bot_n: 1,
                    bot_c: 0,
                    power: -1,
                },
                UpperLowerN {
                    top_n: 2,
                    top_c: 2,
                    bot_n: 1,
                    bot_c: 1,
                    power: -1,
                },
            ],
        ),
        (
            "1 / (C(2n,n)^2 * (n+1))",
            "1/16",
            rat_int(1),
            vec![UniPolyQ::from_ints(&[1, 1])],
            vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -2,
            }],
        ),
        (
            "1 / (C(3n,n) * (n+1))",
            "4/27",
            rat_int(1),
            vec![UniPolyQ::from_ints(&[1, 1])],
            vec![UpperLowerN {
                top_n: 3,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
        ),
    ];

    for (lbl, r_lbl, z_n, den_factors, binom_factors) in binom_specs {
        out.push(WeightSpec {
            label: lbl.to_string(),
            rate_label: r_lbl.to_string(),
            term: ClosedHypergeomTerm {
                z_n,
                poly_num: UniPolyQ::one(),
                den_factors,
                binom_factors,
                pochhammer_factors: vec![],
            },
        });
    }

    // Explicit Row-138 bridge weight: (3n + 2) / ((n + 1)(2n + 1)^2 C(2n, n))
    out.push(WeightSpec {
        label: "(3n+2) / ((n+1)*(2n+1)^2*C(2n,n))".to_string(),
        rate_label: "1/4".to_string(),
        term: ClosedHypergeomTerm {
            z_n: rat_int(1),
            poly_num: UniPolyQ::from_ints(&[2, 3]),
            den_factors: vec![
                UniPolyQ::from_ints(&[1, 1]),
                UniPolyQ::from_ints(&[1, 2]),
                UniPolyQ::from_ints(&[1, 2]),
            ],
            binom_factors: vec![UpperLowerN {
                top_n: 2,
                top_c: 0,
                bot_n: 1,
                bot_c: 0,
                power: -1,
            }],
            pochhammer_factors: vec![],
        },
    });

    out
}

/// Try to verify a `TransformedSeriesCert` by scanning valid `(rho, n_contraction_start)`.
fn try_verify_transformed_series(
    transform: &HypergeomTransformCert,
    weight: &ClosedHypergeomTerm,
) -> Option<TransformedSeriesCert> {
    let n_start = transform.lhs.n_start;
    let rhos = [rat(1, 2), rat(3, 4), rat(7, 8), rat(9, 10), rat(19, 20)];
    let starts = [n_start, n_start + 2, n_start + 6, n_start + 15];
    for rho in &rhos {
        for &ncs in &starts {
            let cert = TransformedSeriesCert {
                transform: transform.clone(),
                weight: weight.clone(),
                n_contraction_start: ncs,
                rho: rho.clone(),
            };
            if verify_transformed_series(&cert).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}

/// Evaluate a fixed-point partial sum of `sum_{n >= n_start} w(n) * S(n)` in `prec_bits`
/// fixed-point arithmetic using the verified recurrence for `S(n)` and exact step ratio for
/// `w(n)`. The term count is heuristic from `cert.rho` and capped at `2,500` terms, so
/// slow-`rho` series (e.g. `rho` up to `19/20`) are partial-sum approximations rather than
/// certified `prec_bits`-accurate values.
fn eval_transformed_series_fixed(cert: &TransformedSeriesCert, prec_bits: u32) -> Option<BigInt> {
    let n_start = cert.transform.lhs.n_start;
    let order = cert.transform.lhs.order;
    let c_polys = &cert.transform.lhs.c_polys;

    // Heuristic term budget from verified contraction ratio rho, capped at 2,500 terms.
    let rho_f = cert.rho.numer().to_f64()? / cert.rho.denom().to_f64()?;
    if rho_f <= 0.0 || rho_f >= 1.0 {
        return None;
    }
    let bits_per_term = -rho_f.log2();
    let est_terms = (((prec_bits as f64 + 64.0) / bits_per_term).ceil() as usize)
        + cert.n_contraction_start
        + 24;
    let max_terms = est_terms.min(2500);

    // Fast path: if RHS is a ClosedHypergeomTerm, use exact binary splitting!
    if let TransformRhs::ClosedTerm(rhs_term) = &cert.transform.rhs {
        let w0 = cert.weight.eval_at(n_start).ok()?;
        let r0 = rhs_term.eval_at(n_start).ok()?;
        let u0 = w0 * r0;
        if u0.is_zero() {
            return eval_via_recurrence(cert, n_start, order, c_polys, max_terms, prec_bits);
        }
        let (wn, wd) = cert.weight.shift_ratio_poly();
        let (rn, rd) = rhs_term.shift_ratio_poly();
        let step_num_poly = wn.mul(&rn);
        let step_den_poly = wd.mul(&rd);
        // Check that step_den_poly never vanishes on n >= n_start
        if step_den_poly.shifted_nonneg_nonvanishing(n_start).is_ok() {
            // Clear rational denominators of step polynomials into integer polynomials.
            let mut den_lcm = BigInt::one();
            for c in step_num_poly.coeffs.iter().chain(&step_den_poly.coeffs) {
                if !c.is_zero() {
                    den_lcm = den_lcm.lcm(c.denom());
                }
            }
            let scale_q = BigRational::from_integer(den_lcm);
            let num_ints: Vec<BigInt> = step_num_poly
                .coeffs
                .iter()
                .map(|c| (c * &scale_q).to_integer())
                .collect();
            let den_ints: Vec<BigInt> = step_den_poly
                .coeffs
                .iter()
                .map(|c| (c * &scale_q).to_integer())
                .collect();
            let eval_int_poly = |cs: &[BigInt], n: usize| -> BigInt {
                let nb = BigInt::from(n);
                let mut acc = BigInt::zero();
                for c in cs.iter().rev() {
                    acc = acc * &nb + c;
                }
                acc
            };
            return eval_hypergeom_binary_split(
                &u0,
                n_start,
                max_terms,
                prec_bits,
                |_k| (BigInt::one(), BigInt::one()),
                |k| (eval_int_poly(&num_ints, k), eval_int_poly(&den_ints, k)),
            );
        }
    }

    eval_via_recurrence(cert, n_start, order, c_polys, max_terms, prec_bits)
}

fn eval_via_recurrence(
    cert: &TransformedSeriesCert,
    n_start: usize,
    order: usize,
    c_polys: &[UniPolyQ],
    max_terms: usize,
    prec_bits: u32,
) -> Option<BigInt> {
    let mut s_vals: Vec<BigRational> = Vec::with_capacity(order);
    for j in 0..order {
        s_vals.push(cert.transform.lhs.summand.eval_sum(n_start + j).ok()?);
    }
    let (wn, wd) = cert.weight.shift_ratio_poly();
    let mut w_cur = cert.weight.eval_at(n_start).ok()?;

    // Heuristic early stop once |term| <= 2^(-(prec_bits + 48)) for 8 consecutive terms
    // (uncertified partial-sum stopping rule; not an error-bounded tail proof).
    let work_bits = prec_bits + 64;
    let tiny_thresh = BigInt::one() << 16usize; // in work_bits (prec_bits + 64 - 16 = prec_bits + 48)
    let mut acc = BigInt::zero();
    let mut tiny_streak = 0usize;

    for offset in 0..max_terms {
        let n = n_start + offset;
        let s_n = if offset < order {
            s_vals[offset].clone()
        } else {
            let m = (n - order) as i64;
            let lead = c_polys[order].eval_int(m);
            if lead.is_zero() {
                return None;
            }
            let mut rhs = BigRational::zero();
            for j in 0..order {
                rhs -= c_polys[j].eval_int(m) * &s_vals[j];
            }
            let next_s = rhs / lead;
            s_vals.remove(0);
            s_vals.push(next_s.clone());
            next_s
        };

        let term = &w_cur * &s_n;
        let term_fixed = discover::pslq::rational_to_fixed(&term, work_bits);
        acc += &term_fixed;

        if offset >= cert.n_contraction_start && term_fixed.abs() <= tiny_thresh {
            tiny_streak += 1;
            if tiny_streak >= 8 {
                break;
            }
        } else {
            tiny_streak = 0;
        }

        let n_i64 = n as i64;
        let den_v = wd.eval_int(n_i64);
        if den_v.is_zero() {
            return None;
        }
        w_cur *= wn.eval_int(n_i64) / den_v;
    }

    // Round from work_bits to prec_bits.
    let half = BigInt::one() << 63usize;
    let rounded = if acc.is_negative() {
        -((-acc + half) >> 64usize)
    } else {
        (acc + half) >> 64usize
    };
    Some(rounded)
}

#[derive(Clone)]
struct ProvedSeries9B {
    id: String,
    transform_id: String,
    transform_kind: String,
    order: usize,
    weight_label: String,
    rate_label: String,
    lhs_desc: String,
    rhs_desc: String,
    rho: String,
    decimal_40: String,
    pslq_closed_form: Option<String>,
    pslq_non_constant: bool,
    snr_640: Option<u32>,
    snr_768: Option<u32>,
    companion_wz_cert: Option<String>,
    cert: TransformedSeriesCert,
}

/// Build independently verified Row-138 `ShiftDeformedTwoIndexSumCert` (`max_s = 1..4`)
/// proving `sum_{n>=0} 4^n*(3n+2)/((n+1)(2n+1)^3 C(2n,n)^2) = (7/4)*zeta(3)`.
fn build_row138_shift_cert() -> ShiftDeformedTwoIndexSumCert {
    let nt = |terms: &[(usize, usize, i64)]| NtScalarPoly {
        terms: terms
            .iter()
            .map(|&(dn, dt, c)| NtScalarTerm {
                deg_n: dn,
                deg_t: dt,
                coeff: rat_int(c),
            })
            .collect(),
    };
    let mul_nt = |a: &NtScalarPoly, b: &NtScalarPoly| -> NtScalarPoly {
        let mut map: BTreeMap<(usize, usize), BigRational> = BTreeMap::new();
        for ta in &a.terms {
            for tb in &b.terms {
                let e = map
                    .entry((ta.deg_n + tb.deg_n, ta.deg_t + tb.deg_t))
                    .or_insert_with(BigRational::zero);
                *e = &*e + &(&ta.coeff * &tb.coeff);
            }
        }
        NtScalarPoly {
            terms: map
                .into_iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|((deg_n, deg_t), coeff)| NtScalarTerm {
                    deg_n,
                    deg_t,
                    coeff,
                })
                .collect(),
        }
    };

    let n_plus_1 = nt(&[(0, 0, 1), (1, 0, 1)]);
    let two_n_plus_1 = nt(&[(0, 0, 1), (1, 0, 2)]);
    let two_t_plus_n_plus_1 = nt(&[(0, 0, 1), (1, 0, 1), (0, 1, 2)]);
    let two_t_plus_n_plus_2 = nt(&[(0, 0, 2), (1, 0, 1), (0, 1, 2)]);
    let two_t_plus_2n_plus_1 = nt(&[(0, 0, 1), (1, 0, 2), (0, 1, 2)]);
    let two_t_plus_2n_plus_3 = nt(&[(0, 0, 3), (1, 0, 2), (0, 1, 2)]);
    let two_t_plus_2 = nt(&[(0, 0, 2), (0, 1, 2)]);

    let p_n0 = mul_nt(
        &mul_nt(&n_plus_1, &two_t_plus_n_plus_1),
        &two_t_plus_2n_plus_1,
    );
    let q_n0 = mul_nt(
        &two_n_plus_1,
        &mul_nt(&two_t_plus_2n_plus_3, &two_t_plus_2n_plus_3),
    );
    let p_k0 = mul_nt(
        &mul_nt(&two_t_plus_2n_plus_1, &two_t_plus_n_plus_1),
        &two_t_plus_n_plus_2,
    );
    let q_k0 = mul_nt(
        &two_t_plus_2,
        &mul_nt(&two_t_plus_2n_plus_3, &two_t_plus_2n_plus_3),
    );
    let cert_num0 = nt(&[(0, 1, -4), (1, 1, -6), (0, 2, -4)]);
    let cert_den0 = mul_nt(&n_plus_1, &two_n_plus_1);

    ShiftDeformedTwoIndexSumCert {
        max_s: 4,
        n_start: 0,
        k_start: 0,
        p_n0,
        q_n0,
        p_k0,
        q_k0,
        cert_num0,
        cert_den0,
        base_f_num: TScalarPoly {
            coeffs: vec![rat_int(-1)],
        },
        base_f_den: TScalarPoly {
            coeffs: vec![rat_int(2), rat_int(8), rat_int(8)], // 2 * (2t + 1)^2
        },
        r_s: rat(1, 16),
        n_majorant: TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 16),
            t0: rat(1, 4),
            ratio: rat(3, 4),
            start_index: 1,
        },
        k_majorant: TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 16),
            t0: rat(1, 4),
            alpha: rat(3, 2),
            shift: 4,
            start_index: 0,
        },
        growing_disc_eta: rat(1, 64),
        growing_disc_k_start: 1,
        growing_disc_n_start: 1,
        growing_disc_n_ratio: rat(3, 4),
    }
}

/// Build independently verified Koecher-Apéry `TwoIndexDeformedSumCert` proving
/// `sum_{k>=0} 1/(k+1)^3 = (5/2) * sum_{n>=0} (-1)^n / ((n+1)^3 * C(2n+2, n+1))`.
fn build_koecher_apery_two_index_cert() -> Option<TwoIndexDeformedSumCert> {
    let (ms, mt) = (2usize, 2usize);
    let ser_const = |c: i64| -> Option<BivSeries> { BivSeries::constant(ms, mt, rat_int(c)).ok() };
    let ser_lin = |c0: i64, cs: i64, ct: i64| -> Option<BivSeries> {
        BivSeries::shift_factor(ms, mt, rat_int(c0), rat_int(cs), rat_int(ct)).ok()
    };
    let poly_const = |c: i64| -> Option<NkBivPoly> { NkBivPoly::from_series(ser_const(c)?).ok() };
    let linear_nk = |cn: i64, ck: i64, c0: i64, cs: i64, ct: i64| -> Option<NkBivPoly> {
        let mut terms = Vec::new();
        if cn != 0 {
            terms.push(NkTerm {
                deg_n: 1,
                deg_k: 0,
                coeff: ser_const(cn)?,
            });
        }
        if ck != 0 {
            terms.push(NkTerm {
                deg_n: 0,
                deg_k: 1,
                coeff: ser_const(ck)?,
            });
        }
        let s0 = ser_lin(c0, cs, ct)?;
        if !s0.is_zero() {
            terms.push(NkTerm {
                deg_n: 0,
                deg_k: 0,
                coeff: s0,
            });
        }
        Some(NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms,
        })
    };
    let poly_add = |a: &NkBivPoly, b: &NkBivPoly| -> Option<NkBivPoly> {
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        for t in a.terms.iter().chain(&b.terms) {
            let entry = match map.get_mut(&(t.deg_n, t.deg_k)) {
                Some(e) => e,
                None => {
                    map.insert((t.deg_n, t.deg_k), BivSeries::zero(ms, mt).ok()?);
                    map.get_mut(&(t.deg_n, t.deg_k))?
                }
            };
            *entry = entry.add(&t.coeff).ok()?;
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
        Some(NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms,
        })
    };
    let poly_sub = |a: &NkBivPoly, b: &NkBivPoly| -> Option<NkBivPoly> {
        let neg_b = NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms: b
                .terms
                .iter()
                .map(|t| {
                    t.coeff.neg().ok().map(|coeff| NkTerm {
                        deg_n: t.deg_n,
                        deg_k: t.deg_k,
                        coeff,
                    })
                })
                .collect::<Option<Vec<_>>>()?,
        };
        poly_add(a, &neg_b)
    };
    let poly_mul = |a: &NkBivPoly, b: &NkBivPoly| -> Option<NkBivPoly> {
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        for ta in &a.terms {
            for tb in &b.terms {
                let prod = ta.coeff.mul(&tb.coeff).ok()?;
                let key = (ta.deg_n + tb.deg_n, ta.deg_k + tb.deg_k);
                let entry = match map.get_mut(&key) {
                    Some(e) => e,
                    None => {
                        map.insert(key, BivSeries::zero(ms, mt).ok()?);
                        map.get_mut(&key)?
                    }
                };
                *entry = entry.add(&prod).ok()?;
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
        Some(NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms,
        })
    };

    let p_n = poly_mul(
        &poly_const(-1)?,
        &poly_mul(
            &poly_mul(&linear_nk(1, 0, 1, -1, 0)?, &linear_nk(1, 0, 1, 1, 0)?)?,
            &poly_mul(&linear_nk(1, 1, 1, -1, 1)?, &linear_nk(1, 1, 1, 1, 1)?)?,
        )?,
    )?;
    let q_n = poly_mul(
        &poly_mul(&linear_nk(2, 1, 2, 0, 1)?, &linear_nk(2, 1, 3, 0, 1)?)?,
        &poly_mul(&linear_nk(1, 1, 2, -1, 1)?, &linear_nk(1, 1, 2, 1, 1)?)?,
    )?;
    let p_k = poly_mul(
        &linear_nk(0, 1, 1, 0, 1)?,
        &poly_mul(&linear_nk(1, 1, 1, -1, 1)?, &linear_nk(1, 1, 1, 1, 1)?)?,
    )?;
    let q_k = poly_mul(
        &linear_nk(2, 1, 2, 0, 1)?,
        &poly_mul(&linear_nk(1, 1, 2, -1, 1)?, &linear_nk(1, 1, 2, 1, 1)?)?,
    )?;

    let u = linear_nk(0, 1, 1, 0, 1)?;
    let n_poly = linear_nk(1, 0, 0, 0, 0)?;
    let s_poly = linear_nk(0, 0, 0, 1, 0)?;
    let u2 = poly_mul(&u, &u)?;
    let four_nu = poly_mul(&poly_const(4)?, &poly_mul(&n_poly, &u)?)?;
    let two_u = poly_mul(&poly_const(2)?, &u)?;
    let five_n2 = poly_mul(&poly_const(5)?, &poly_mul(&n_poly, &n_poly)?)?;
    let six_n = poly_mul(&poly_const(6)?, &n_poly)?;
    let s2 = poly_mul(&s_poly, &s_poly)?;
    let cert_num = poly_add(
        &poly_sub(
            &poly_add(
                &poly_add(&u2, &four_nu)?,
                &poly_add(&two_u, &poly_add(&five_n2, &six_n)?)?,
            )?,
            &s2,
        )?,
        &poly_const(2)?,
    )?;
    let cert_den = poly_mul(&linear_nk(2, 0, 2, 0, 0)?, &linear_nk(2, 1, 2, 0, 1)?)?;

    let n_majorant = TailMajorant::Geometric {
        axis: TailAxis::N,
        s0: rat(1, 10),
        t0: rat(1, 10),
        ratio: rat(1, 2),
        start_index: 0,
    };
    let k_majorant = TailMajorant::Raabe {
        axis: TailAxis::K,
        s0: rat(1, 10),
        t0: rat(1, 10),
        alpha: rat(2, 1),
        shift: 4,
        start_index: 0,
    };

    Some(TwoIndexDeformedSumCert {
        wz_cert: DeformedWzCert {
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
            tail_majorant: Some(n_majorant.clone()),
        },
        boundary: TwoIndexWzBoundaryCert {
            r_s: rat(1, 10),
            r_t: rat(1, 10),
            n_majorant,
            k_majorant,
        },
    })
}

fn run_campaign_9b(
    transforms: &[ProvedTransform9A],
    basis_640: &StandardBasis200,
    basis_768: &StandardBasis200,
) -> (
    Vec<ProvedSeries9B>,
    ShiftDeformedTwoIndexSumCert,
    Option<TwoIndexDeformedSumCert>,
) {
    // Select diverse representative transforms (deduplicated by first_terms), always
    // prioritizing key bridge transforms (Vandermonde, 1/(2k+1) Row-138 bridge, Dixon,
    // Apéry zeta(2), order-3 Sheppard, Delannoy) plus broad order-1/2/3 coverage.
    let mut selected: Vec<&ProvedTransform9A> = Vec::new();
    let mut seen_seq: BTreeSet<Vec<String>> = BTreeSet::new();
    let is_priority = |tr: &ProvedTransform9A| -> bool {
        let f = &tr.first_terms;
        // Row-138 bridge: 1, 2/3, 8/15, ...
        (f.first().map(String::as_str) == Some("1")
            && f.get(1).map(String::as_str) == Some("2/3")
            && f.get(2).map(String::as_str) == Some("8/15"))
        // Vandermonde: 1, 2, 6, 20, ...
        || (f.first().map(String::as_str) == Some("1")
            && f.get(1).map(String::as_str) == Some("2")
            && f.get(2).map(String::as_str) == Some("6"))
        // C(2n,n)/4^n: 1, 1/2, 3/8, 5/16
        || (f.first().map(String::as_str) == Some("1")
            && f.get(1).map(String::as_str) == Some("1/2")
            && f.get(2).map(String::as_str) == Some("3/8"))
        // Dixon: 1, -6, 90, -1680
        || (f.first().map(String::as_str) == Some("1")
            && f.get(1).map(String::as_str) == Some("-6")
            && f.get(2).map(String::as_str) == Some("90"))
        // Apéry zeta(2): 1, 3, 19, 147
        || (f.first().map(String::as_str) == Some("1")
            && f.get(1).map(String::as_str) == Some("3")
            && f.get(2).map(String::as_str) == Some("19"))
        // Order-3 transforms
        || tr.order >= 3
    };
    for tr in transforms {
        if is_priority(tr) && seen_seq.insert(tr.first_terms.clone()) {
            selected.push(tr);
        }
    }
    for tr in transforms {
        if tr.kind == "Sum == Sum" && seen_seq.insert(tr.first_terms.clone()) && selected.len() < 22
        {
            selected.push(tr);
        }
    }
    for tr in transforms {
        if tr.kind == "Sum == ClosedTerm"
            && seen_seq.insert(tr.first_terms.clone())
            && selected.len() < 42
        {
            selected.push(tr);
        }
    }

    let weights = build_campaign_9b_weights();

    // Verify Row-138 ShiftDeformedTwoIndexSumCert and Koecher-Apéry TwoIndexDeformedSumCert.
    let row138_cert = build_row138_shift_cert();
    let row138_verified = verify_shift_deformed_two_index_sum(&row138_cert).is_ok();
    let apery_cert = build_koecher_apery_two_index_cert();
    let apery_verified = apery_cert
        .as_ref()
        .is_some_and(|c| verify_two_index_deformed_sum(c).is_ok());

    // Build all (transform, weight) tasks and process in parallel.
    let tasks: Vec<(&ProvedTransform9A, &WeightSpec)> = selected
        .iter()
        .flat_map(|&tr| weights.iter().map(move |w| (tr, w)))
        .collect();

    let mut results: Vec<ProvedSeries9B> = tasks
        .par_iter()
        .filter_map(|&(tr, w)| {
            let ts_cert = try_verify_transformed_series(&tr.cert, &w.term)?;
            let val_640 = eval_transformed_series_fixed(&ts_cert, DEFAULT_PREC_BITS)?;
            let decimal_40 = fixed_to_decimal(&val_640, DEFAULT_PREC_BITS, 40);

            // Check PSLQ against StandardBasis200 at 640 bits, then independently confirm at 768 bits.
            let mut pslq_closed_form = None;
            let mut pslq_non_constant = false;
            let mut snr_640 = None;
            let mut snr_768 = None;

            if let Some(rel) = basis_640.identify(&val_640, 20, 160)
                && let Some(val_768) = eval_transformed_series_fixed(&ts_cert, CONFIRM_BITS)
                && let Some(s768) = basis_768.confirm_relation(&val_768, &rel, 600)
            {
                pslq_closed_form = Some(rel.format_closed_form());
                pslq_non_constant = rel.has_non_constant_relation();
                snr_640 = Some(rel.snr_bits);
                snr_768 = Some(s768);
            }

            // Record standalone companion WZ certificates verified separately.
            // Closed-form constant evaluation remains EvidenceLevel::Numeric because formal
            // summand-binding composition between TransformedSeriesCert and the WZ cert is
            // not yet verified end-to-end.
            let mut companion_wz_cert = None;
            if row138_verified
                && w.label == "(3n+2) / ((n+1)*(2n+1)^2*C(2n,n))"
                && tr.first_terms.first().map(String::as_str) == Some("1")
                && tr.first_terms.get(1).map(String::as_str) == Some("2/3")
                && tr.first_terms.get(2).map(String::as_str) == Some("8/15")
            {
                companion_wz_cert = Some(
                    "Companion WZ cert verified separately (summand-binding composition not yet verified end-to-end; closed-form eval Numeric): ShiftDeformedTwoIndexSumCert (Row 138, max_s=4) => (7/4)*zeta(3)"
                        .to_string(),
                );
            } else if apery_verified
                && w.label == "(-1)^n / ((n+1)^3 * C(2n,n) * C(2n+2,n+1))"
                && tr.first_terms.first().map(String::as_str) == Some("1")
                && tr.first_terms.get(1).map(String::as_str) == Some("2")
                && tr.first_terms.get(2).map(String::as_str) == Some("6")
            {
                companion_wz_cert = Some(
                    "Companion WZ cert verified separately (summand-binding composition not yet verified end-to-end; closed-form eval Numeric): TwoIndexDeformedSumCert (Koecher-Apery) => (2/5)*zeta(3)"
                        .to_string(),
                );
            }

            Some(ProvedSeries9B {
                id: String::new(),
                transform_id: tr.id.clone(),
                transform_kind: tr.kind.clone(),
                order: tr.order,
                weight_label: w.label.clone(),
                rate_label: w.rate_label.clone(),
                lhs_desc: tr.lhs_desc.clone(),
                rhs_desc: tr.rhs_desc.clone(),
                rho: rat_str(&ts_cert.rho),
                decimal_40,
                pslq_closed_form,
                pslq_non_constant,
                snr_640,
                snr_768,
                companion_wz_cert,
                cert: ts_cert,
            })
        })
        .collect();

    // Sort: companion WZ cert first, then non-constant PSLQ hits, then Sum == Sum, then others.
    results.sort_by(|a, b| {
        b.companion_wz_cert
            .is_some()
            .cmp(&a.companion_wz_cert.is_some())
            .then_with(|| b.pslq_non_constant.cmp(&a.pslq_non_constant))
            .then_with(|| {
                b.pslq_closed_form
                    .is_some()
                    .cmp(&a.pslq_closed_form.is_some())
            })
            .then_with(|| a.transform_id.cmp(&b.transform_id))
            .then_with(|| a.weight_label.cmp(&b.weight_label))
    });
    for (i, item) in results.iter_mut().enumerate() {
        item.id = format!("9B-{:03}", i + 1);
    }

    (results, row138_cert, apery_cert)
}

// ============================================================================
// Exact TrackBRegistry Sequence Index (for Zero-Leakage Exact Exclusion in 9C)
// ============================================================================

/// Evaluate the exact `n`-th term `u(n)` (`n >= 1`) of any `SeriesRow` in `TrackBRegistry`
/// (including harmonic atoms `7..=18`, where `r = (id - 7) / 4` gives order `r + 1` and
/// `j = (id - 7) % 4` gives multiplier `m in [1, 2, 3, 6]`, i.e. `H_{m*n}^{(r+1)}`).
/// Returns `None` only if a shifted denominator hits a zero pole.
fn eval_series_row_terms_exact(row: &SeriesRow, max_n: usize) -> Option<Vec<BigRational>> {
    let atoms = [(row.4, row.6), (row.5, row.7), (row.12, row.13)];
    let needs_harmonic = atoms
        .iter()
        .any(|&(id, w)| w != 0 && (7..=18).contains(&id));
    let exp = row.0;
    let rate = rat(i64::from(row.1), i64::from(row.2));
    let s = usize::from(row.3);

    let mut k_val = BigRational::one();
    let mut r_pow = BigRational::one();
    let mut h_vals: [[Option<BigRational>; 4]; 3] =
        std::array::from_fn(|_| std::array::from_fn(|_| None));
    if needs_harmonic {
        for row_h in &mut h_vals {
            for cell in row_h {
                *cell = Some(BigRational::zero());
            }
        }
    }
    let mut terms = Vec::with_capacity(max_n);
    for n in 1..=max_n {
        let ni = n as i64;
        // Update K(n) using exact same factors as auto_series.rs / series_links.rs:
        // d = 2: ((2n-1)/(2n))^e0
        // d = 3: (((3n-1)/(3n)) * ((3n-2)/(3n)))^e1
        // d = 4: (((4n-1)/(4n)) * ((4n-3)/(4n)))^e2
        // d = 6: (((6n-1)/(6n)) * ((6n-5)/(6n)))^e3
        for &(d, p) in [(2i64, exp[0]), (3, exp[1]), (4, exp[2]), (6, exp[3])].iter() {
            if p == 0 {
                continue;
            }
            let a = rat(d * ni - 1, d * ni);
            let step = if d == 2 {
                a
            } else {
                a * rat(d * ni - (d - 1), d * ni)
            };
            let abs_p = usize::from(p.unsigned_abs());
            let f = pow_rat_usize(&step, abs_p);
            if p > 0 {
                k_val *= f;
            } else {
                k_val /= f;
            }
        }
        r_pow *= &rate;

        if needs_harmonic {
            for (j, &m) in [1usize, 2, 3, 6].iter().enumerate() {
                for z in (n - 1) * m + 1..=n * m {
                    let zi = z as i64;
                    let inv1 = rat(1, zi);
                    let inv2 = &inv1 * &inv1;
                    let inv3 = &inv2 * &inv1;
                    if let Some(h) = &mut h_vals[0][j] {
                        *h += &inv1;
                    }
                    if let Some(h) = &mut h_vals[1][j] {
                        *h += &inv2;
                    }
                    if let Some(h) = &mut h_vals[2][j] {
                        *h += &inv3;
                    }
                }
            }
        }

        let mut atom_sum = BigRational::zero();
        for &(id, w) in &atoms {
            if w == 0 {
                continue;
            }
            let factor = match id {
                0 => rat_int(ni),
                1..=6 => {
                    let pow = usize::from(id - 1);
                    pow_rat_usize(&rat(1, ni), pow)
                }
                7..=18 => {
                    let r = usize::from((id - 7) / 4);
                    let j = usize::from((id - 7) % 4);
                    h_vals[r][j].clone()?
                }
                19..=42 => {
                    let idx = usize::from((id - 19) % 12);
                    let (m, d_off) = SHIFT[idx];
                    let denom = i64::from(m) * ni + i64::from(d_off);
                    if denom == 0 {
                        return None;
                    }
                    let inv = rat(1, denom);
                    if id < 31 { inv } else { &inv * &inv }
                }
                _ => return None,
            };
            atom_sum += rat_int(i64::from(w)) * factor;
        }
        let n_pow_s = pow_rat_usize(&rat(1, ni), s);
        terms.push(&k_val * &r_pow * atom_sum * n_pow_s);
    }
    Some(terms)
}

/// Canonical normalized window of `len` consecutive terms starting at `start_idx`,
/// dividing by the first non-zero term so it is invariant under non-zero scalar multiples.
fn normalized_window(
    terms: &[BigRational],
    start_idx: usize,
    len: usize,
) -> Option<Vec<BigRational>> {
    if start_idx + len > terms.len() {
        return None;
    }
    let slice = &terms[start_idx..(start_idx + len)];
    let first_nz = slice.iter().find(|x| !x.is_zero())?;
    let inv = first_nz.recip();
    Some(slice.iter().map(|x| x * &inv).collect())
}

/// Build an exact lookup index of normalized term windows across all non-harmonic records
/// in `TrackBRegistry::load_default()` (supporting shifts `n -> n + delta` for `delta in -2..=2`).
fn build_registry_sequence_index(
    registry: &TrackBRegistry,
) -> (usize, BTreeMap<Vec<BigRational>, String>) {
    let mut index = BTreeMap::new();
    let mut indexed_non_harmonic = 0usize;
    for rec in registry.records() {
        if let Some(terms) = eval_series_row_terms_exact(&rec.row, 14) {
            indexed_non_harmonic += 1;
            // Index 8-term windows starting at indices 0..=5 (corresponding to n = 1..=6).
            for start in 0..=5usize {
                if let Some(win) = normalized_window(&terms, start, 8) {
                    index.entry(win).or_insert_with(|| rec.id.clone());
                }
            }
        }
    }
    (indexed_non_harmonic, index)
}

// ============================================================================
// Campaign 9C: High-Precision PSLQ Scan on Novel Hypergeometric Series
// ============================================================================

#[derive(Clone, Debug)]
struct QDenSpec {
    label: String,
    /// Power of `n` in denominator.
    n_pow: usize,
    /// Linear factors `(m, d)` representing `(m * n + d)^e` in denominator.
    lin_factors: Vec<(i64, i64, usize)>,
}

impl QDenSpec {
    fn eval_bigint(&self, n: usize) -> BigInt {
        let nb = BigInt::from(n);
        let mut acc = nb.pow(self.n_pow as u32);
        for &(m, d, e) in &self.lin_factors {
            let f = BigInt::from(m) * &nb + BigInt::from(d);
            acc *= f.pow(e as u32);
        }
        acc
    }

    fn eval_rat(&self, n: usize) -> BigRational {
        BigRational::from_integer(self.eval_bigint(n))
    }
}

#[derive(Clone, Debug)]
struct SeriesFamily9C {
    a_c2: i8, // exponent of C(2n, n) in denominator (so C(2n, n)^(-a_c2))
    b_c3: i8, // exponent of C(3n, n) in denominator (so C(3n, n)^(-b_c3))
    z_num: i64,
    z_den: i64,
    net_rate_label: String,
    rho_abs: f64,
    q_spec: QDenSpec,
}

impl SeriesFamily9C {
    /// Core `core(n) = z^n / (C(2n, n)^a * C(3n, n)^b)` evaluated at `n = 1`.
    fn core_at_1(&self) -> BigRational {
        let mut val = rat(self.z_num, self.z_den);
        // C(2, 1) = 2, C(3, 1) = 3.
        let c2 = rat_int(2);
        let c3 = rat_int(3);
        if self.a_c2 > 0 {
            val /= pow_rat_usize(&c2, self.a_c2 as usize);
        } else if self.a_c2 < 0 {
            val *= pow_rat_usize(&c2, (-self.a_c2) as usize);
        }
        if self.b_c3 > 0 {
            val /= pow_rat_usize(&c3, self.b_c3 as usize);
        } else if self.b_c3 < 0 {
            val *= pow_rat_usize(&c3, (-self.b_c3) as usize);
        }
        val
    }

    /// Exact step ratio `core(n + 1) / core(n) = (num, den)` as `BigInt` pair.
    /// - `C(2n+2, n+1) / C(2n, n) = 2 * (2n + 1) / (n + 1)`
    /// - `C(3n+3, n+1) / C(3n, n) = 3 * (3n + 1) * (3n + 2) / ((2n + 1) * (2n + 2))`
    ///   `= 3 * (3n + 1) * (3n + 2) / (2 * (n + 1) * (2n + 1))`
    fn core_step(&self, n: usize) -> (BigInt, BigInt) {
        let mut num = BigInt::from(self.z_num);
        let mut den = BigInt::from(self.z_den);

        let np1 = BigInt::from(n + 1);
        let tnp1 = BigInt::from(2 * n + 1);
        if self.a_c2 != 0 {
            let c2_num = BigInt::from(2u32) * &tnp1;
            let c2_den = np1.clone();
            let p = self.a_c2.unsigned_abs() as u32;
            if self.a_c2 > 0 {
                // 1 / C(2n, n)^a => multiply num by c2_den^p, den by c2_num^p
                num *= c2_den.pow(p);
                den *= c2_num.pow(p);
            } else {
                num *= c2_num.pow(p);
                den *= c2_den.pow(p);
            }
        }
        if self.b_c3 != 0 {
            let c3_num = BigInt::from(3u32) * BigInt::from(3 * n + 1) * BigInt::from(3 * n + 2);
            let c3_den = BigInt::from(2u32) * &np1 * &tnp1;
            let p = self.b_c3.unsigned_abs() as u32;
            if self.b_c3 > 0 {
                num *= c3_den.pow(p);
                den *= c3_num.pow(p);
            } else {
                num *= c3_num.pow(p);
                den *= c3_den.pow(p);
            }
        }
        (num, den)
    }

    /// Evaluate exact terms `u(n)` for `n = 1..=max_n` for polynomial numerator `p_coeffs`.
    fn eval_exact_terms(&self, p_coeffs: &[BigInt], max_n: usize) -> Vec<BigRational> {
        let mut core = self.core_at_1();
        let mut out = Vec::with_capacity(max_n);
        for n in 1..=max_n {
            let nb = BigInt::from(n);
            let mut p_val = BigInt::zero();
            for c in p_coeffs.iter().rev() {
                p_val = p_val * &nb + c;
            }
            let q_val = self.q_spec.eval_rat(n);
            out.push(&core * BigRational::from_integer(p_val) / q_val);
            let (sn, sd) = self.core_step(n);
            core *= BigRational::new(sn, sd);
        }
        out
    }

    fn terms_needed(&self, prec_bits: u32) -> usize {
        let bits_per_term = -self.rho_abs.log2();
        (((prec_bits as f64 + 64.0) / bits_per_term).ceil() as usize).clamp(160, 1400)
    }
}

fn build_campaign_9c_families() -> Vec<SeriesFamily9C> {
    // Kernel (a_c2, b_c3, z_num, z_den, net_rate_label, rho_abs) across all 9 target rates:
    // 1/4, -1/4, 1/8, -1/8, 4/27, -4/27, 1/16, -1/16, 2/27.
    let kernels: &[(i8, i8, i64, i64, &str, f64)] = &[
        // a=1, b=0: C(2n,n)^(-1)
        (1, 0, 1, 1, "1/4", 0.25),
        (1, 0, -1, 1, "-1/4", 0.25),
        (1, 0, 1, 2, "1/8", 0.125),
        (1, 0, -1, 2, "-1/8", 0.125),
        (1, 0, 1, 4, "1/16", 0.0625),
        (1, 0, -1, 4, "-1/16", 0.0625),
        // a=2, b=0: C(2n,n)^(-2)
        (2, 0, 4, 1, "1/4", 0.25),
        (2, 0, -4, 1, "-1/4", 0.25),
        (2, 0, 2, 1, "1/8", 0.125),
        (2, 0, -2, 1, "-1/8", 0.125),
        (2, 0, 1, 1, "1/16", 0.0625),
        (2, 0, -1, 1, "-1/16", 0.0625),
        // a=3, b=0: C(2n,n)^(-3)
        (3, 0, 16, 1, "1/4", 0.25),
        (3, 0, -16, 1, "-1/4", 0.25),
        (3, 0, 8, 1, "1/8", 0.125),
        (3, 0, -8, 1, "-1/8", 0.125),
        (3, 0, 4, 1, "1/16", 0.0625),
        (3, 0, -4, 1, "-1/16", 0.0625),
        // a=0, b=1: C(3n,n)^(-1)
        (0, 1, 1, 1, "4/27", 4.0 / 27.0),
        (0, 1, -1, 1, "-4/27", 4.0 / 27.0),
        (0, 1, 1, 2, "2/27", 2.0 / 27.0),
        // a=1, b=1: C(2n,n)^(-1) C(3n,n)^(-1)
        (1, 1, 4, 1, "4/27", 4.0 / 27.0),
        (1, 1, -4, 1, "-4/27", 4.0 / 27.0),
        (1, 1, 2, 1, "2/27", 2.0 / 27.0),
        // a=-1, b=1: C(2n,n) / C(3n,n)
        (-1, 1, 1, 4, "4/27", 4.0 / 27.0),
        (-1, 1, -1, 4, "-4/27", 4.0 / 27.0),
        (-1, 1, 1, 8, "2/27", 2.0 / 27.0),
    ];

    let q_specs = vec![
        QDenSpec {
            label: "n^3".to_string(),
            n_pow: 3,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^4".to_string(),
            n_pow: 4,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^5".to_string(),
            n_pow: 5,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^2*(2n-1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, -1, 1)],
        },
        QDenSpec {
            label: "n^3*(2n-1)".to_string(),
            n_pow: 3,
            lin_factors: vec![(2, -1, 1)],
        },
        QDenSpec {
            label: "n^2*(2n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, 1, 1)],
        },
        QDenSpec {
            label: "n^3*(2n+1)".to_string(),
            n_pow: 3,
            lin_factors: vec![(2, 1, 1)],
        },
        QDenSpec {
            label: "n^2*(2n-1)*(2n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, -1, 1), (2, 1, 1)],
        },
        QDenSpec {
            label: "n^3*(2n-1)*(2n+1)".to_string(),
            n_pow: 3,
            lin_factors: vec![(2, -1, 1), (2, 1, 1)],
        },
        QDenSpec {
            label: "n^2*(2n-1)^2".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, -1, 2)],
        },
        QDenSpec {
            label: "n^3*(2n-1)^2".to_string(),
            n_pow: 3,
            lin_factors: vec![(2, -1, 2)],
        },
        QDenSpec {
            label: "n^2*(3n-1)*(3n-2)".to_string(),
            n_pow: 2,
            lin_factors: vec![(3, -1, 1), (3, -2, 1)],
        },
        QDenSpec {
            label: "n^3*(3n-1)*(3n-2)".to_string(),
            n_pow: 3,
            lin_factors: vec![(3, -1, 1), (3, -2, 1)],
        },
        QDenSpec {
            label: "n^2*(3n+1)*(3n+2)".to_string(),
            n_pow: 2,
            lin_factors: vec![(3, 1, 1), (3, 2, 1)],
        },
        QDenSpec {
            label: "n^2*(n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(1, 1, 1)],
        },
        QDenSpec {
            label: "n^3*(n+1)".to_string(),
            n_pow: 3,
            lin_factors: vec![(1, 1, 1)],
        },
    ];

    let mut out = Vec::new();
    for &(a_c2, b_c3, z_num, z_den, rate_lbl, rho_abs) in kernels {
        for q_spec in &q_specs {
            // Focus 3n+-1, 3n+-2 denominators on C(3n,n) kernels; 2n+-1 on all.
            if q_spec.label.contains("3n") && b_c3 == 0 {
                continue;
            }
            out.push(SeriesFamily9C {
                a_c2,
                b_c3,
                z_num,
                z_den,
                net_rate_label: rate_lbl.to_string(),
                rho_abs,
                q_spec: q_spec.clone(),
            });
        }
    }
    out
}

fn format_p_poly(coeffs: &[BigInt]) -> String {
    let mut terms = Vec::new();
    for (deg, c) in coeffs.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let neg = c.is_negative();
        let ac = c.abs();
        let body = match deg {
            0 => ac.to_string(),
            1 => {
                if ac.is_one() {
                    "n".to_string()
                } else {
                    format!("{ac}*n")
                }
            }
            d => {
                if ac.is_one() {
                    format!("n^{d}")
                } else {
                    format!("{ac}*n^{d}")
                }
            }
        };
        if terms.is_empty() {
            if neg {
                terms.push(format!("-{body}"));
            } else {
                terms.push(body);
            }
        } else if neg {
            terms.push(format!(" - {body}"));
        } else {
            terms.push(format!(" + {body}"));
        }
    }
    if terms.is_empty() {
        "0".to_string()
    } else {
        terms.concat()
    }
}

fn format_9c_series(fam: &SeriesFamily9C, p_coeffs: &[BigInt]) -> String {
    let z_part = if fam.z_num == 1 && fam.z_den == 1 {
        String::new()
    } else if fam.z_den == 1 {
        format!("({})^n * ", fam.z_num)
    } else {
        format!("({}/{})^n * ", fam.z_num, fam.z_den)
    };
    let mut num_parts = Vec::new();
    if fam.a_c2 < 0 {
        let p = (-fam.a_c2) as usize;
        if p == 1 {
            num_parts.push("C(2n,n)".to_string());
        } else {
            num_parts.push(format!("C(2n,n)^{p}"));
        }
    }
    if fam.b_c3 < 0 {
        let p = (-fam.b_c3) as usize;
        if p == 1 {
            num_parts.push("C(3n,n)".to_string());
        } else {
            num_parts.push(format!("C(3n,n)^{p}"));
        }
    }
    num_parts.push(format!("({})", format_p_poly(p_coeffs)));

    let mut den_parts = vec![fam.q_spec.label.clone()];
    if fam.a_c2 > 0 {
        if fam.a_c2 == 1 {
            den_parts.push("C(2n,n)".to_string());
        } else {
            den_parts.push(format!("C(2n,n)^{}", fam.a_c2));
        }
    }
    if fam.b_c3 > 0 {
        if fam.b_c3 == 1 {
            den_parts.push("C(3n,n)".to_string());
        } else {
            den_parts.push(format!("C(3n,n)^{}", fam.b_c3));
        }
    }
    format!(
        "sum_{{n>=1}} {z_part}{} / ({})",
        num_parts.join(" * "),
        den_parts.join(" * ")
    )
}

#[derive(Clone)]
struct PslqHit9C {
    id: String,
    a_c2: i8,
    b_c3: i8,
    z_num: i64,
    z_den: i64,
    rate_label: String,
    p_degree: usize,
    series_desc: String,
    closed_form: String,
    snr_640: u32,
    snr_768: u32,
    max_coeff_bits: u32,
    decimal_40: String,
    registry_status: String,
    wz_proof_attempt: String,
    canonical_sig: Vec<BigRational>,
}

#[derive(Clone)]
struct KernelGroup9C {
    a_c2: i8,
    b_c3: i8,
    z_num: i64,
    z_den: i64,
    rate_label: String,
    hit_count: usize,
    representative: PslqHit9C,
}

fn group_9c_hits_by_kernel(hits: &[PslqHit9C]) -> Vec<KernelGroup9C> {
    let mut by_kernel: BTreeMap<(i8, i8, i64, i64), Vec<&PslqHit9C>> = BTreeMap::new();
    for h in hits {
        by_kernel
            .entry((h.a_c2, h.b_c3, h.z_num, h.z_den))
            .or_default()
            .push(h);
    }
    let mut groups = Vec::with_capacity(by_kernel.len());
    for ((a_c2, b_c3, z_num, z_den), mut members) in by_kernel {
        members.sort_by(|x, y| {
            x.max_coeff_bits
                .cmp(&y.max_coeff_bits)
                .then_with(|| x.closed_form.len().cmp(&y.closed_form.len()))
                .then_with(|| y.snr_768.cmp(&x.snr_768))
                .then_with(|| x.id.cmp(&y.id))
        });
        if let Some(rep) = members.first() {
            groups.push(KernelGroup9C {
                a_c2,
                b_c3,
                z_num,
                z_den,
                rate_label: rep.rate_label.clone(),
                hit_count: members.len(),
                representative: (*rep).clone(),
            });
        }
    }
    groups
}

fn run_campaign_9c(
    registry_index: &BTreeMap<Vec<BigRational>, String>,
    basis_640: &StandardBasis200,
    basis_768: &StandardBasis200,
) -> (usize, usize, usize, Vec<PslqHit9C>) {
    let families = build_campaign_9c_families();
    let total_families = families.len();

    let raw_results: Vec<(usize, Vec<PslqHit9C>)> = families
        .par_iter()
        .map(|fam| {
            let n_terms_640 = fam.terms_needed(DEFAULT_PREC_BITS);
            let core_1 = fam.core_at_1();

            // Compute S_0, S_1, S_2, S_3 to 640 bits using exact BigInt binary splitting.
            let mut s_640 = Vec::with_capacity(4);
            for j in 0..4u32 {
                let Some(val) = eval_hypergeom_binary_split(
                    &core_1,
                    1,
                    n_terms_640,
                    DEFAULT_PREC_BITS,
                    |n| (BigInt::from(n).pow(j), fam.q_spec.eval_bigint(n)),
                    |n| fam.core_step(n),
                ) else {
                    return (0, Vec::new());
                };
                s_640.push(val);
            }

            // Simultaneous LLL search over [S_0, S_1, S_2, S_3, StandardBasis200].
            // max_coeff_bits = 18 at prec_bits = 640 (m = 18 => 640/18 = 35.5 bits >> 18).
            let combos = basis_640.identify_combination(&s_640, 18, 160);
            if combos.is_empty() {
                return (0, Vec::new());
            }

            // Compute S_0..S_3 at 768 bits for independent confirmation!
            let n_terms_768 = fam.terms_needed(CONFIRM_BITS);
            let mut s_768 = Vec::with_capacity(4);
            for j in 0..4u32 {
                let Some(val) = eval_hypergeom_binary_split(
                    &core_1,
                    1,
                    n_terms_768,
                    CONFIRM_BITS,
                    |n| (BigInt::from(n).pow(j), fam.q_spec.eval_bigint(n)),
                    |n| fam.core_step(n),
                ) else {
                    return (0, Vec::new());
                };
                s_768.push(val);
            }

            let mut excluded_by_registry = 0usize;
            let mut hits = Vec::new();

            for (p_coeffs, b_coeffs, snr_640) in combos {
                // Require at least one transcendental basis constant (index >= 1).
                if !b_coeffs.iter().skip(1).any(|c| !c.is_zero()) {
                    continue;
                }
                // Confirm relation independently at 768 bits!
                let mut vec_768 = Vec::with_capacity(4 + basis_768.values.len());
                vec_768.extend(s_768.iter().cloned());
                vec_768.extend(basis_768.values.iter().cloned());
                let mut full_rel = Vec::with_capacity(4 + b_coeffs.len());
                full_rel.extend(p_coeffs.iter().cloned());
                full_rel.extend(b_coeffs.iter().cloned());
                let snr_768 = compute_snr_bits(&vec_768, &full_rel, CONFIRM_BITS);
                if snr_768 < 650 {
                    continue;
                }

                // Exact canonical term-sequence check against ALL 1,359 TrackBRegistry records!
                let exact_terms = fam.eval_exact_terms(&p_coeffs, 14);
                let mut matched_reg: Option<String> = None;
                for start in 0..=4usize {
                    if let Some(win) = normalized_window(&exact_terms, start, 8)
                        && let Some(rec_id) = registry_index.get(&win)
                    {
                        matched_reg = Some(rec_id.clone());
                        break;
                    }
                }
                if matched_reg.is_some() {
                    excluded_by_registry += 1;
                    continue;
                }

                // Canonical deduplication signature (normalized window starting at n = 1, else n = 2).
                let Some(canonical_sig) = normalized_window(&exact_terms, 0, 10)
                    .or_else(|| normalized_window(&exact_terms, 1, 10))
                else {
                    continue;
                };

                // Compute value S = sum_{j=0}^3 p_j * S_j for display.
                let mut sum_640 = BigInt::zero();
                for (p, sv) in p_coeffs.iter().zip(&s_640) {
                    sum_640 += p * sv;
                }

                // Format closed form: sum p_j S_j = -sum b_i B_i (target_coeff = 1).
                let rel = BasisRelation {
                    target_coeff: BigInt::one(),
                    basis_coeffs: b_coeffs.clone(),
                    basis_names: basis_640.names.clone(),
                    snr_bits: snr_640,
                    max_coeff_bits: full_rel
                        .iter()
                        .map(|c| c.abs().bits() as u32)
                        .max()
                        .unwrap_or(0),
                };
                let p_degree = (0..4).rev().find(|&d| !p_coeffs[d].is_zero()).unwrap_or(0);

                hits.push(PslqHit9C {
                    id: String::new(),
                    a_c2: fam.a_c2,
                    b_c3: fam.b_c3,
                    z_num: fam.z_num,
                    z_den: fam.z_den,
                    rate_label: fam.net_rate_label.clone(),
                    p_degree,
                    series_desc: format_9c_series(fam, &p_coeffs),
                    closed_form: rel.format_closed_form(),
                    snr_640,
                    snr_768,
                    max_coeff_bits: rel.max_coeff_bits,
                    decimal_40: fixed_to_decimal(&sum_640, DEFAULT_PREC_BITS, 40),
                    registry_status:
                        "not_matched_by_8term_fingerprint (TrackBRegistry 1,359 finite sequence fingerprint filter)"
                            .to_string(),
                    wz_proof_attempt: "numeric (proof_search_not_attempted)".to_string(),
                    canonical_sig,
                });
            }

            (excluded_by_registry, hits)
        })
        .collect();

    let mut total_excluded = 0usize;
    let mut raw_hits = Vec::new();
    for (ex, hs) in raw_results {
        total_excluded += ex;
        raw_hits.extend(hs);
    }

    // Deduplicate across Q_spec families by exact canonical normalized sequence signature,
    // keeping the simplest representation (smallest max_coeff_bits, then shortest description).
    raw_hits.sort_by(|a, b| {
        a.max_coeff_bits
            .cmp(&b.max_coeff_bits)
            .then_with(|| b.snr_768.cmp(&a.snr_768))
            .then_with(|| a.series_desc.len().cmp(&b.series_desc.len()))
    });
    let mut deduped: Vec<PslqHit9C> = Vec::new();
    let mut seen_sigs: BTreeSet<Vec<BigRational>> = BTreeSet::new();
    for h in raw_hits {
        if seen_sigs.insert(h.canonical_sig.clone()) {
            deduped.push(h);
        }
    }

    // Re-rank by (complexity/SNR, favoring quadratic/cubic P(n) and high-weight constants).
    deduped.sort_by(|a, b| {
        a.max_coeff_bits
            .cmp(&b.max_coeff_bits)
            .then_with(|| b.p_degree.cmp(&a.p_degree))
            .then_with(|| b.snr_768.cmp(&a.snr_768))
    });
    let total_unique = deduped.len();
    for (i, item) in deduped.iter_mut().enumerate() {
        item.id = format!("9C-{:03}", i + 1);
    }

    (total_families, total_excluded, total_unique, deduped)
}

// ============================================================================
// Campaign 9D: Harmonic-Weighted Inverse-Binomial & Mixed-Binomial PSLQ Scan
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HarmonicKind9D {
    H1,  // H_n = sum_{j=1}^n 1/j
    H2n, // H_{2n} = sum_{j=1}^{2n} 1/j
    H2,  // H_n^{(2)} = sum_{j=1}^n 1/j^2
}

impl HarmonicKind9D {
    fn label(self) -> &'static str {
        match self {
            Self::H1 => "H_n",
            Self::H2n => "H_{2n}",
            Self::H2 => "H_n^{(2)}",
        }
    }
}

#[derive(Clone, Debug)]
struct HarmonicFamily9D {
    a_c2: i8,
    b_c3: i8,
    z_num: i64,
    z_den: i64,
    net_rate_label: String,
    rho_abs: f64,
    q_spec: QDenSpec,
    h_kind: HarmonicKind9D,
}

fn round_div_bigint(num: &BigInt, den: &BigInt) -> BigInt {
    let half = den >> 1usize;
    if num.is_negative() {
        -((-num + half) / den)
    } else {
        (num + half) / den
    }
}

fn round_shift_right_bigint(val: &BigInt, shift: u32) -> BigInt {
    if shift == 0 {
        return val.clone();
    }
    let half = BigInt::one() << (shift - 1);
    if val.is_negative() {
        -((-val + half) >> shift)
    } else {
        (val + half) >> shift
    }
}

impl HarmonicFamily9D {
    fn core_at_1(&self) -> BigRational {
        let mut val = rat(self.z_num, self.z_den);
        let c2 = rat_int(2);
        let c3 = rat_int(3);
        if self.a_c2 > 0 {
            val /= pow_rat_usize(&c2, self.a_c2 as usize);
        } else if self.a_c2 < 0 {
            val *= pow_rat_usize(&c2, (-self.a_c2) as usize);
        }
        if self.b_c3 > 0 {
            val /= pow_rat_usize(&c3, self.b_c3 as usize);
        } else if self.b_c3 < 0 {
            val *= pow_rat_usize(&c3, (-self.b_c3) as usize);
        }
        val
    }

    fn core_step(&self, n: usize) -> (BigInt, BigInt) {
        let mut num = BigInt::from(self.z_num);
        let mut den = BigInt::from(self.z_den);
        let np1 = BigInt::from(n + 1);
        let tnp1 = BigInt::from(2 * n + 1);
        if self.a_c2 != 0 {
            let c2_num = BigInt::from(2u32) * &tnp1;
            let c2_den = np1.clone();
            let p = self.a_c2.unsigned_abs() as u32;
            if self.a_c2 > 0 {
                num *= c2_den.pow(p);
                den *= c2_num.pow(p);
            } else {
                num *= c2_num.pow(p);
                den *= c2_den.pow(p);
            }
        }
        if self.b_c3 != 0 {
            let c3_num = BigInt::from(3u32) * BigInt::from(3 * n + 1) * BigInt::from(3 * n + 2);
            let c3_den = BigInt::from(2u32) * &np1 * &tnp1;
            let p = self.b_c3.unsigned_abs() as u32;
            if self.b_c3 > 0 {
                num *= c3_den.pow(p);
                den *= c3_num.pow(p);
            } else {
                num *= c3_num.pow(p);
                den *= c3_den.pow(p);
            }
        }
        (num, den)
    }

    fn terms_needed(&self, prec_bits: u32) -> usize {
        let bits_per_term = -self.rho_abs.log2();
        (((prec_bits as f64 + 80.0) / bits_per_term).ceil() as usize).clamp(160, 1400)
    }

    /// Evaluate `[S_0, S_1, S_2]` for `S_j = sum_{n>=1} n^j * H_kind(n) * core(n) / Q(n)`
    /// at `prec_bits` fixed-point precision using `128` internal guard bits.
    fn eval_basis_fixed(&self, prec_bits: u32) -> [BigInt; 3] {
        const GUARD: u32 = 128;
        let work_bits = prec_bits + GUARD;
        let n_terms = self.terms_needed(prec_bits);
        let one_work = BigInt::one() << work_bits;

        let c1 = self.core_at_1();
        let mut core_fixed = round_div_bigint(&(c1.numer() << work_bits), c1.denom());
        let mut h_fixed = BigInt::zero();
        let mut sums = [BigInt::zero(), BigInt::zero(), BigInt::zero()];

        for n in 1..=n_terms {
            match self.h_kind {
                HarmonicKind9D::H1 => {
                    h_fixed += &one_work / BigInt::from(n);
                }
                HarmonicKind9D::H2n => {
                    h_fixed += &one_work / BigInt::from(2 * n - 1);
                    h_fixed += &one_work / BigInt::from(2 * n);
                }
                HarmonicKind9D::H2 => {
                    let nb = BigInt::from(n);
                    h_fixed += &one_work / (&nb * &nb);
                }
            }

            let prod = round_shift_right_bigint(&(&core_fixed * &h_fixed), work_bits);
            let q_val = self.q_spec.eval_bigint(n);
            let nb = BigInt::from(n);
            let n2 = &nb * &nb;
            sums[0] += round_div_bigint(&prod, &q_val);
            sums[1] += round_div_bigint(&(&prod * &nb), &q_val);
            sums[2] += round_div_bigint(&(&prod * &n2), &q_val);

            if n < n_terms {
                let (sn, sd) = self.core_step(n);
                core_fixed = round_div_bigint(&(&core_fixed * &sn), &sd);
            }
        }

        [
            round_shift_right_bigint(&sums[0], GUARD),
            round_shift_right_bigint(&sums[1], GUARD),
            round_shift_right_bigint(&sums[2], GUARD),
        ]
    }

    fn eval_exact_terms(&self, p_coeffs: &[BigInt], max_n: usize) -> Vec<BigRational> {
        let mut core = self.core_at_1();
        let mut h_val = BigRational::zero();
        let mut out = Vec::with_capacity(max_n);
        for n in 1..=max_n {
            let ni = n as i64;
            match self.h_kind {
                HarmonicKind9D::H1 => h_val += rat(1, ni),
                HarmonicKind9D::H2n => {
                    h_val += rat(1, 2 * ni - 1);
                    h_val += rat(1, 2 * ni);
                }
                HarmonicKind9D::H2 => h_val += rat(1, ni * ni),
            }
            let nb = BigInt::from(n);
            let mut p_val = BigInt::zero();
            for c in p_coeffs.iter().rev() {
                p_val = p_val * &nb + c;
            }
            let q_val = self.q_spec.eval_rat(n);
            out.push(&core * &h_val * BigRational::from_integer(p_val) / q_val);
            let (sn, sd) = self.core_step(n);
            core *= BigRational::new(sn, sd);
        }
        out
    }

    fn format_series(&self, p_coeffs: &[BigInt]) -> String {
        let z_part = if self.z_num == 1 && self.z_den == 1 {
            String::new()
        } else if self.z_den == 1 {
            format!("({})^n * ", self.z_num)
        } else {
            format!("({}/{})^n * ", self.z_num, self.z_den)
        };
        let mut den_parts = vec![self.q_spec.label.clone()];
        if self.a_c2 == 1 {
            den_parts.push("C(2n,n)".to_string());
        } else if self.a_c2 > 1 {
            den_parts.push(format!("C(2n,n)^{}", self.a_c2));
        }
        if self.b_c3 == 1 {
            den_parts.push("C(3n,n)".to_string());
        } else if self.b_c3 > 1 {
            den_parts.push(format!("C(3n,n)^{}", self.b_c3));
        }
        format!(
            "sum_{{n>=1}} {z_part}({}) * {} / ({})",
            format_p_poly(p_coeffs),
            self.h_kind.label(),
            den_parts.join(" * ")
        )
    }

    fn kernel_label(&self) -> String {
        format!(
            "harmonic({}, a={}, b={}, z={}/{})",
            self.h_kind.label(),
            self.a_c2,
            self.b_c3,
            self.z_num,
            self.z_den
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MixedKernelKind9D {
    InvC2SqC3,        // 1 / (C(2n,n)^2 * C(3n,n))
    C4OverC2Cubed,    // C(4n,2n) / C(2n,n)^3
    PochHalfThirds,   // (1/2)_n (1/3)_n (2/3)_n / (1)_n^3
    InvC4C2,          // 1 / (C(4n,2n) * C(2n,n))
    PochHalfQuarters, // (1/2)_n (1/4)_n (3/4)_n / (1)_n^3
}

impl MixedKernelKind9D {
    fn label(self) -> &'static str {
        match self {
            Self::InvC2SqC3 => "1/(C(2n,n)^2*C(3n,n))",
            Self::C4OverC2Cubed => "C(4n,2n)/C(2n,n)^3",
            Self::PochHalfThirds => "(1/2)_n*(1/3)_n*(2/3)_n/(1)_n^3",
            Self::InvC4C2 => "1/(C(4n,2n)*C(2n,n))",
            Self::PochHalfQuarters => "(1/2)_n*(1/4)_n*(3/4)_n/(1)_n^3",
        }
    }

    fn has_third_factors(self) -> bool {
        matches!(self, Self::InvC2SqC3 | Self::PochHalfThirds)
    }
}

#[derive(Clone, Debug)]
struct MixedFamily9D {
    kind: MixedKernelKind9D,
    z_num: i64,
    z_den: i64,
    net_rate_label: String,
    rho_abs: f64,
    q_spec: QDenSpec,
}

impl MixedFamily9D {
    fn core_at_1(&self) -> BigRational {
        let base = match self.kind {
            MixedKernelKind9D::InvC2SqC3 => rat(1, 12),
            MixedKernelKind9D::C4OverC2Cubed => rat(3, 4),
            MixedKernelKind9D::PochHalfThirds => rat(1, 9),
            MixedKernelKind9D::InvC4C2 => rat(1, 12),
            MixedKernelKind9D::PochHalfQuarters => rat(3, 32),
        };
        base * rat(self.z_num, self.z_den)
    }

    fn core_step(&self, n: usize) -> (BigInt, BigInt) {
        let np1 = BigInt::from(n + 1);
        let tnp1 = BigInt::from(2 * n + 1);
        let (kn, kd) = match self.kind {
            MixedKernelKind9D::InvC2SqC3 => (
                np1.pow(3),
                BigInt::from(6u32) * &tnp1 * BigInt::from(3 * n + 1) * BigInt::from(3 * n + 2),
            ),
            MixedKernelKind9D::C4OverC2Cubed => (
                np1.pow(2) * BigInt::from(4 * n + 1) * BigInt::from(4 * n + 3),
                BigInt::from(4u32) * tnp1.pow(4),
            ),
            MixedKernelKind9D::PochHalfThirds => (
                &tnp1 * BigInt::from(3 * n + 1) * BigInt::from(3 * n + 2),
                BigInt::from(18u32) * np1.pow(3),
            ),
            MixedKernelKind9D::InvC4C2 => (
                np1.pow(2),
                BigInt::from(4u32) * BigInt::from(4 * n + 1) * BigInt::from(4 * n + 3),
            ),
            MixedKernelKind9D::PochHalfQuarters => (
                &tnp1 * BigInt::from(4 * n + 1) * BigInt::from(4 * n + 3),
                BigInt::from(32u32) * np1.pow(3),
            ),
        };
        (kn * BigInt::from(self.z_num), kd * BigInt::from(self.z_den))
    }

    fn terms_needed(&self, prec_bits: u32) -> usize {
        let bits_per_term = -self.rho_abs.log2();
        (((prec_bits as f64 + 64.0) / bits_per_term).ceil() as usize).clamp(160, 1400)
    }

    fn eval_exact_terms(&self, p_coeffs: &[BigInt], max_n: usize) -> Vec<BigRational> {
        let mut core = self.core_at_1();
        let mut out = Vec::with_capacity(max_n);
        for n in 1..=max_n {
            let nb = BigInt::from(n);
            let mut p_val = BigInt::zero();
            for c in p_coeffs.iter().rev() {
                p_val = p_val * &nb + c;
            }
            let q_val = self.q_spec.eval_rat(n);
            out.push(&core * BigRational::from_integer(p_val) / q_val);
            let (sn, sd) = self.core_step(n);
            core *= BigRational::new(sn, sd);
        }
        out
    }

    fn format_series(&self, p_coeffs: &[BigInt]) -> String {
        let z_part = if self.z_num == 1 && self.z_den == 1 {
            String::new()
        } else if self.z_den == 1 {
            format!("({})^n * ", self.z_num)
        } else {
            format!("({}/{})^n * ", self.z_num, self.z_den)
        };
        let q_part = if self.q_spec.label == "1" {
            String::new()
        } else {
            format!(" / ({})", self.q_spec.label)
        };
        format!(
            "sum_{{n>=1}} {z_part}({}) * {}{q_part}",
            format_p_poly(p_coeffs),
            self.kind.label()
        )
    }

    fn kernel_label(&self) -> String {
        format!(
            "mixed({}, z={}/{})",
            self.kind.label(),
            self.z_num,
            self.z_den
        )
    }
}

#[derive(Clone)]
struct PslqHit9D {
    id: String,
    subfamily: String,
    kernel_label: String,
    rate_label: String,
    p_degree: usize,
    series_desc: String,
    closed_form: String,
    snr_640: u32,
    snr_768: u32,
    max_coeff_bits: u32,
    decimal_40: String,
    has_high_weight_target: bool,
    wz_proof_attempt: String,
    canonical_sig: Vec<BigRational>,
}

fn has_high_weight_target(b_coeffs: &[BigInt]) -> bool {
    // StandardBasis200 indices:
    // 5: G, 6: L(2,chi_-3), 7: zeta(3), 9: pi^2*ln(2), 11: pi*G, 12: pi^4, 13: zeta(5)
    for &idx in &[5usize, 6, 7, 9, 11, 12, 13] {
        if let Some(c) = b_coeffs.get(idx)
            && !c.is_zero()
        {
            return true;
        }
    }
    false
}

fn build_campaign_9d_harmonic_families() -> Vec<HarmonicFamily9D> {
    let kernels: &[(i8, i8, i64, i64, &str, f64)] = &[
        // a=1, b=0: 1/C(2n,n)
        (1, 0, 1, 1, "1/4", 0.25),
        (1, 0, -1, 1, "-1/4", 0.25),
        (1, 0, 1, 2, "1/8", 0.125),
        (1, 0, -1, 2, "-1/8", 0.125),
        (1, 0, 1, 4, "1/16", 0.0625),
        (1, 0, -1, 4, "-1/16", 0.0625),
        // a=2, b=0: 1/C(2n,n)^2
        (2, 0, 4, 1, "1/4", 0.25),
        (2, 0, -4, 1, "-1/4", 0.25),
        (2, 0, 2, 1, "1/8", 0.125),
        (2, 0, -2, 1, "-1/8", 0.125),
        (2, 0, 1, 1, "1/16", 0.0625),
        (2, 0, -1, 1, "-1/16", 0.0625),
        // a=3, b=0: 1/C(2n,n)^3
        (3, 0, 16, 1, "1/4", 0.25),
        (3, 0, -16, 1, "-1/4", 0.25),
        (3, 0, 8, 1, "1/8", 0.125),
        (3, 0, -8, 1, "-1/8", 0.125),
        (3, 0, 4, 1, "1/16", 0.0625),
        (3, 0, -4, 1, "-1/16", 0.0625),
        // a=0, b=1: 1/C(3n,n)
        (0, 1, 1, 1, "4/27", 4.0 / 27.0),
        (0, 1, -1, 1, "-4/27", 4.0 / 27.0),
        // a=1, b=1: 1/(C(2n,n)*C(3n,n))
        (1, 1, 4, 1, "4/27", 4.0 / 27.0),
        (1, 1, -4, 1, "-4/27", 4.0 / 27.0),
    ];

    let q_specs = vec![
        QDenSpec {
            label: "n^2".to_string(),
            n_pow: 2,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^3".to_string(),
            n_pow: 3,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^4".to_string(),
            n_pow: 4,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^2*(2n-1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, -1, 1)],
        },
        QDenSpec {
            label: "n^2*(2n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, 1, 1)],
        },
    ];

    let h_kinds = [HarmonicKind9D::H1, HarmonicKind9D::H2n, HarmonicKind9D::H2];
    let mut out = Vec::new();
    for &(a_c2, b_c3, z_num, z_den, rate_lbl, rho_abs) in kernels {
        for q_spec in &q_specs {
            if b_c3 != 0 && !q_spec.lin_factors.is_empty() {
                continue;
            }
            for &h_kind in &h_kinds {
                out.push(HarmonicFamily9D {
                    a_c2,
                    b_c3,
                    z_num,
                    z_den,
                    net_rate_label: rate_lbl.to_string(),
                    rho_abs,
                    q_spec: q_spec.clone(),
                    h_kind,
                });
            }
        }
    }
    out
}

fn build_campaign_9d_mixed_families() -> Vec<MixedFamily9D> {
    let kernels: &[(MixedKernelKind9D, i64, i64, &str, f64)] = &[
        // 1 / (C(2n,n)^2 * C(3n,n))
        (MixedKernelKind9D::InvC2SqC3, 27, 1, "1/4", 0.25),
        (MixedKernelKind9D::InvC2SqC3, -27, 1, "-1/4", 0.25),
        (MixedKernelKind9D::InvC2SqC3, 27, 2, "1/8", 0.125),
        (MixedKernelKind9D::InvC2SqC3, -27, 2, "-1/8", 0.125),
        (MixedKernelKind9D::InvC2SqC3, 27, 4, "1/16", 0.0625),
        (MixedKernelKind9D::InvC2SqC3, -27, 4, "-1/16", 0.0625),
        (MixedKernelKind9D::InvC2SqC3, 16, 1, "4/27", 4.0 / 27.0),
        (MixedKernelKind9D::InvC2SqC3, -16, 1, "-4/27", 4.0 / 27.0),
        (MixedKernelKind9D::InvC2SqC3, 8, 1, "2/27", 2.0 / 27.0),
        (MixedKernelKind9D::InvC2SqC3, -8, 1, "-2/27", 2.0 / 27.0),
        // C(4n,2n) / C(2n,n)^3
        (MixedKernelKind9D::C4OverC2Cubed, 1, 1, "1/4", 0.25),
        (MixedKernelKind9D::C4OverC2Cubed, -1, 1, "-1/4", 0.25),
        (MixedKernelKind9D::C4OverC2Cubed, 1, 2, "1/8", 0.125),
        (MixedKernelKind9D::C4OverC2Cubed, -1, 2, "-1/8", 0.125),
        (MixedKernelKind9D::C4OverC2Cubed, 1, 4, "1/16", 0.0625),
        (MixedKernelKind9D::C4OverC2Cubed, -1, 4, "-1/16", 0.0625),
        (MixedKernelKind9D::C4OverC2Cubed, 16, 27, "4/27", 4.0 / 27.0),
        (
            MixedKernelKind9D::C4OverC2Cubed,
            -16,
            27,
            "-4/27",
            4.0 / 27.0,
        ),
        (MixedKernelKind9D::C4OverC2Cubed, 8, 27, "2/27", 2.0 / 27.0),
        (
            MixedKernelKind9D::C4OverC2Cubed,
            -8,
            27,
            "-2/27",
            2.0 / 27.0,
        ),
        // (1/2)_n (1/3)_n (2/3)_n / (1)_n^3
        (MixedKernelKind9D::PochHalfThirds, 1, 4, "1/4", 0.25),
        (MixedKernelKind9D::PochHalfThirds, -1, 4, "-1/4", 0.25),
        (MixedKernelKind9D::PochHalfThirds, 1, 16, "1/16", 0.0625),
        (MixedKernelKind9D::PochHalfThirds, -1, 16, "-1/16", 0.0625),
        (MixedKernelKind9D::PochHalfThirds, 4, 27, "4/27", 4.0 / 27.0),
        (
            MixedKernelKind9D::PochHalfThirds,
            -4,
            27,
            "-4/27",
            4.0 / 27.0,
        ),
        (MixedKernelKind9D::PochHalfThirds, 2, 27, "2/27", 2.0 / 27.0),
        (
            MixedKernelKind9D::PochHalfThirds,
            -2,
            27,
            "-2/27",
            2.0 / 27.0,
        ),
        // 1 / (C(4n,2n) * C(2n,n))
        (MixedKernelKind9D::InvC4C2, 16, 1, "1/4", 0.25),
        (MixedKernelKind9D::InvC4C2, -16, 1, "-1/4", 0.25),
        (MixedKernelKind9D::InvC4C2, 4, 1, "1/16", 0.0625),
        (MixedKernelKind9D::InvC4C2, -4, 1, "-1/16", 0.0625),
        (MixedKernelKind9D::InvC4C2, 1, 1, "1/64", 1.0 / 64.0),
        (MixedKernelKind9D::InvC4C2, -1, 1, "-1/64", 1.0 / 64.0),
        // (1/2)_n (1/4)_n (3/4)_n / (1)_n^3
        (MixedKernelKind9D::PochHalfQuarters, 1, 4, "1/4", 0.25),
        (MixedKernelKind9D::PochHalfQuarters, -1, 4, "-1/4", 0.25),
        (MixedKernelKind9D::PochHalfQuarters, 1, 16, "1/16", 0.0625),
        (MixedKernelKind9D::PochHalfQuarters, -1, 16, "-1/16", 0.0625),
    ];

    let q_specs = vec![
        QDenSpec {
            label: "1".to_string(),
            n_pow: 0,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n".to_string(),
            n_pow: 1,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^2".to_string(),
            n_pow: 2,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^3".to_string(),
            n_pow: 3,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^4".to_string(),
            n_pow: 4,
            lin_factors: vec![],
        },
        QDenSpec {
            label: "n^2*(2n-1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, -1, 1)],
        },
        QDenSpec {
            label: "n^2*(2n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(2, 1, 1)],
        },
        QDenSpec {
            label: "n^2*(n+1)".to_string(),
            n_pow: 2,
            lin_factors: vec![(1, 1, 1)],
        },
        QDenSpec {
            label: "n^2*(3n+1)*(3n+2)".to_string(),
            n_pow: 2,
            lin_factors: vec![(3, 1, 1), (3, 2, 1)],
        },
    ];

    let mut out = Vec::new();
    for &(kind, z_num, z_den, rate_lbl, rho_abs) in kernels {
        for q_spec in &q_specs {
            if q_spec.label.contains("3n") && !kind.has_third_factors() {
                continue;
            }
            out.push(MixedFamily9D {
                kind,
                z_num,
                z_den,
                net_rate_label: rate_lbl.to_string(),
                rho_abs,
                q_spec: q_spec.clone(),
            });
        }
    }
    out
}

fn run_campaign_9d(
    registry_index: &BTreeMap<Vec<BigRational>, String>,
    basis_640: &StandardBasis200,
    basis_768: &StandardBasis200,
) -> (usize, usize, usize, Vec<PslqHit9D>) {
    let harmonic_families = build_campaign_9d_harmonic_families();
    let mixed_families = build_campaign_9d_mixed_families();
    let total_harmonic = harmonic_families.len();
    let total_mixed = mixed_families.len();

    let harm_results: Vec<(usize, Vec<PslqHit9D>)> = harmonic_families
        .par_iter()
        .map(|fam| {
            let s_640 = fam.eval_basis_fixed(DEFAULT_PREC_BITS);
            let combos = basis_640.identify_combination(&s_640, 18, 160);
            if combos.is_empty() {
                return (0, Vec::new());
            }
            let s_768 = fam.eval_basis_fixed(CONFIRM_BITS);
            let mut excluded = 0usize;
            let mut hits = Vec::new();

            for (p_coeffs, b_coeffs, snr_640) in combos {
                if !b_coeffs.iter().skip(1).any(|c| !c.is_zero()) {
                    continue;
                }
                let mut vec_768 = Vec::with_capacity(3 + basis_768.values.len());
                vec_768.extend(s_768.iter().cloned());
                vec_768.extend(basis_768.values.iter().cloned());
                let mut full_rel = Vec::with_capacity(3 + b_coeffs.len());
                full_rel.extend(p_coeffs.iter().cloned());
                full_rel.extend(b_coeffs.iter().cloned());
                let snr_768 = compute_snr_bits(&vec_768, &full_rel, CONFIRM_BITS);
                if snr_768 < 650 {
                    continue;
                }

                let exact_terms = fam.eval_exact_terms(&p_coeffs, 14);
                let mut matched_reg = false;
                for start in 0..=4usize {
                    if let Some(win) = normalized_window(&exact_terms, start, 8)
                        && registry_index.contains_key(&win)
                    {
                        matched_reg = true;
                        break;
                    }
                }
                if matched_reg {
                    excluded += 1;
                    continue;
                }

                let Some(canonical_sig) = normalized_window(&exact_terms, 0, 10)
                    .or_else(|| normalized_window(&exact_terms, 1, 10))
                else {
                    continue;
                };

                let mut sum_640 = BigInt::zero();
                for (p, sv) in p_coeffs.iter().zip(&s_640) {
                    sum_640 += p * sv;
                }
                let rel = BasisRelation {
                    target_coeff: BigInt::one(),
                    basis_coeffs: b_coeffs.clone(),
                    basis_names: basis_640.names.clone(),
                    snr_bits: snr_640,
                    max_coeff_bits: full_rel
                        .iter()
                        .map(|c| c.abs().bits() as u32)
                        .max()
                        .unwrap_or(0),
                };
                let p_degree = (0..3).rev().find(|&d| !p_coeffs[d].is_zero()).unwrap_or(0);
                let hw = has_high_weight_target(&b_coeffs);

                hits.push(PslqHit9D {
                    id: String::new(),
                    subfamily: "9D-A (Harmonic-Binomial)".to_string(),
                    kernel_label: fam.kernel_label(),
                    rate_label: fam.net_rate_label.clone(),
                    p_degree,
                    series_desc: fam.format_series(&p_coeffs),
                    closed_form: rel.format_closed_form(),
                    snr_640,
                    snr_768,
                    max_coeff_bits: rel.max_coeff_bits,
                    decimal_40: fixed_to_decimal(&sum_640, DEFAULT_PREC_BITS, 40),
                    has_high_weight_target: hw,
                    wz_proof_attempt: "numeric (proof_search_not_attempted)".to_string(),
                    canonical_sig,
                });
            }
            (excluded, hits)
        })
        .collect();

    let mixed_results: Vec<(usize, Vec<PslqHit9D>)> = mixed_families
        .par_iter()
        .map(|fam| {
            let n_terms_640 = fam.terms_needed(DEFAULT_PREC_BITS);
            let core_1 = fam.core_at_1();
            let mut s_640 = Vec::with_capacity(4);
            for j in 0..4u32 {
                let Some(val) = eval_hypergeom_binary_split(
                    &core_1,
                    1,
                    n_terms_640,
                    DEFAULT_PREC_BITS,
                    |n| (BigInt::from(n).pow(j), fam.q_spec.eval_bigint(n)),
                    |n| fam.core_step(n),
                ) else {
                    return (0, Vec::new());
                };
                s_640.push(val);
            }

            let combos = basis_640.identify_combination(&s_640, 18, 160);
            if combos.is_empty() {
                return (0, Vec::new());
            }

            let n_terms_768 = fam.terms_needed(CONFIRM_BITS);
            let mut s_768 = Vec::with_capacity(4);
            for j in 0..4u32 {
                let Some(val) = eval_hypergeom_binary_split(
                    &core_1,
                    1,
                    n_terms_768,
                    CONFIRM_BITS,
                    |n| (BigInt::from(n).pow(j), fam.q_spec.eval_bigint(n)),
                    |n| fam.core_step(n),
                ) else {
                    return (0, Vec::new());
                };
                s_768.push(val);
            }

            let mut excluded = 0usize;
            let mut hits = Vec::new();
            for (p_coeffs, b_coeffs, snr_640) in combos {
                if !b_coeffs.iter().skip(1).any(|c| !c.is_zero()) {
                    continue;
                }
                let mut vec_768 = Vec::with_capacity(4 + basis_768.values.len());
                vec_768.extend(s_768.iter().cloned());
                vec_768.extend(basis_768.values.iter().cloned());
                let mut full_rel = Vec::with_capacity(4 + b_coeffs.len());
                full_rel.extend(p_coeffs.iter().cloned());
                full_rel.extend(b_coeffs.iter().cloned());
                let snr_768 = compute_snr_bits(&vec_768, &full_rel, CONFIRM_BITS);
                if snr_768 < 650 {
                    continue;
                }

                let exact_terms = fam.eval_exact_terms(&p_coeffs, 14);
                let mut matched_reg = false;
                for start in 0..=4usize {
                    if let Some(win) = normalized_window(&exact_terms, start, 8)
                        && registry_index.contains_key(&win)
                    {
                        matched_reg = true;
                        break;
                    }
                }
                if matched_reg {
                    excluded += 1;
                    continue;
                }

                let Some(canonical_sig) = normalized_window(&exact_terms, 0, 10)
                    .or_else(|| normalized_window(&exact_terms, 1, 10))
                else {
                    continue;
                };

                let mut sum_640 = BigInt::zero();
                for (p, sv) in p_coeffs.iter().zip(&s_640) {
                    sum_640 += p * sv;
                }
                let rel = BasisRelation {
                    target_coeff: BigInt::one(),
                    basis_coeffs: b_coeffs.clone(),
                    basis_names: basis_640.names.clone(),
                    snr_bits: snr_640,
                    max_coeff_bits: full_rel
                        .iter()
                        .map(|c| c.abs().bits() as u32)
                        .max()
                        .unwrap_or(0),
                };
                let p_degree = (0..4).rev().find(|&d| !p_coeffs[d].is_zero()).unwrap_or(0);
                let hw = has_high_weight_target(&b_coeffs);

                hits.push(PslqHit9D {
                    id: String::new(),
                    subfamily: "9D-B (Mixed-Binomial/Pochhammer)".to_string(),
                    kernel_label: fam.kernel_label(),
                    rate_label: fam.net_rate_label.clone(),
                    p_degree,
                    series_desc: fam.format_series(&p_coeffs),
                    closed_form: rel.format_closed_form(),
                    snr_640,
                    snr_768,
                    max_coeff_bits: rel.max_coeff_bits,
                    decimal_40: fixed_to_decimal(&sum_640, DEFAULT_PREC_BITS, 40),
                    has_high_weight_target: hw,
                    wz_proof_attempt: "numeric (proof_search_not_attempted)".to_string(),
                    canonical_sig,
                });
            }
            (excluded, hits)
        })
        .collect();

    let mut total_excluded = 0usize;
    let mut raw_hits = Vec::new();
    for (ex, hs) in harm_results.into_iter().chain(mixed_results) {
        total_excluded += ex;
        raw_hits.extend(hs);
    }

    raw_hits.sort_by(|a, b| {
        a.max_coeff_bits
            .cmp(&b.max_coeff_bits)
            .then_with(|| b.snr_768.cmp(&a.snr_768))
            .then_with(|| a.series_desc.len().cmp(&b.series_desc.len()))
    });
    let mut deduped = Vec::new();
    let mut seen_sigs = BTreeSet::new();
    for h in raw_hits {
        if seen_sigs.insert(h.canonical_sig.clone()) {
            deduped.push(h);
        }
    }

    deduped.sort_by(|a, b| {
        b.has_high_weight_target
            .cmp(&a.has_high_weight_target)
            .then_with(|| a.max_coeff_bits.cmp(&b.max_coeff_bits))
            .then_with(|| b.snr_768.cmp(&a.snr_768))
            .then_with(|| a.subfamily.cmp(&b.subfamily))
    });
    for (i, item) in deduped.iter_mut().enumerate() {
        item.id = format!("9D-{:03}", i + 1);
    }

    (total_harmonic, total_mixed, total_excluded, deduped)
}

// ============================================================================
// Negative Mutation Audits (>= 5 per Proved Family, 100% Rejected)
// ============================================================================

struct MutationAudit {
    family: String,
    total: usize,
    rejected: usize,
    cases: Vec<(String, bool)>,
}

fn run_negative_mutations(
    transforms_9a: &[ProvedTransform9A],
    series_9b: &[ProvedSeries9B],
    row138_cert: &ShiftDeformedTwoIndexSumCert,
    apery_cert: Option<&TwoIndexDeformedSumCert>,
) -> Vec<MutationAudit> {
    let mut audits = Vec::new();

    // 1. Family 9A (HypergeomTransformCert): 6 targeted mutations on a Sum == Sum and a Sum == ClosedTerm.
    if let Some(tr_sum) = transforms_9a.iter().find(|t| t.kind == "Sum == Sum") {
        let mut cases = Vec::new();

        // M1: Perturb c_polys[0] by +1 on LHS
        let mut m1 = tr_sum.cert.clone();
        if let Some(c0) = m1.lhs.c_polys[0].coeffs.first_mut() {
            *c0 = &*c0 + BigRational::one();
        }
        cases.push((
            "9A_mut1_perturb_lhs_c_poly".to_string(),
            verify_hypergeom_transform(&m1).is_err(),
        ));

        // M2: Perturb cert_num[0] by +1
        let mut m2 = tr_sum.cert.clone();
        if let Some(t0) = m2.lhs.cert_num.terms.first_mut() {
            t0.coeff = &t0.coeff + BigRational::one();
        }
        cases.push((
            "9A_mut2_perturb_cert_num".to_string(),
            verify_hypergeom_transform(&m2).is_err(),
        ));

        // M3: Break boundary vanishing G(n, 0) = 0 by adding constant term (0, 0, 1)
        let mut m3 = tr_sum.cert.clone();
        m3.lhs.cert_num.terms.push(BivTermQ {
            deg_n: 0,
            deg_k: 0,
            coeff: BigRational::one(),
        });
        cases.push((
            "9A_mut3_break_k0_boundary".to_string(),
            verify_hypergeom_transform(&m3).is_err(),
        ));

        // M4: Inject vanishing pole (n - k + 1) into cert_den_factors
        let mut m4 = tr_sum.cert.clone();
        m4.lhs
            .cert_den_factors
            .push(AffineNkFactor::from_ints(1, 1, -1));
        cases.push((
            "9A_mut4_inject_vanishing_pole".to_string(),
            verify_hypergeom_transform(&m4).is_err(),
        ));

        // M5: Scale RHS recurrence c_polys & cert_num by 2 (valid RHS, mismatched c_polys)
        let mut m5 = tr_sum.cert.clone();
        if let TransformRhs::Sum(ref mut rhs) = m5.rhs {
            let two = rat_int(2);
            rhs.c_polys = rhs.c_polys.iter().map(|p| p.scale(&two)).collect();
            if let Ok(sc) = rhs.cert_num.scale(&two) {
                rhs.cert_num = sc;
            }
        }
        cases.push((
            "9A_mut5_recurrence_mismatch".to_string(),
            verify_hypergeom_transform(&m5).is_err(),
        ));

        // M6: Scale RHS summand poly_num by 2 (breaks base cases while keeping same recurrence)
        let mut m6 = tr_sum.cert.clone();
        if let TransformRhs::Sum(ref mut rhs) = m6.rhs {
            let two = rat_int(2);
            if let Ok(sp) = rhs.summand.poly_num.scale(&two) {
                rhs.summand.poly_num = sp;
            }
            if let Ok(sc) = rhs.cert_num.scale(&two) {
                rhs.cert_num = sc;
            }
        }
        cases.push((
            "9A_mut6_base_case_mismatch".to_string(),
            verify_hypergeom_transform(&m6).is_err(),
        ));

        let rejected = cases.iter().filter(|(_, r)| *r).count();
        audits.push(MutationAudit {
            family: format!("Family 9A HypergeomTransformCert ({})", tr_sum.id),
            total: cases.len(),
            rejected,
            cases,
        });
    }

    // 2. Family 9B (TransformedSeriesCert): 6 targeted mutations.
    if let Some(ts) = series_9b.first() {
        let mut cases = Vec::new();

        // M1: Set rho = 1 (non-contractive)
        let mut m1 = ts.cert.clone();
        m1.rho = BigRational::one();
        cases.push((
            "9B_mut1_rho_eq_one".to_string(),
            verify_transformed_series(&m1).is_err(),
        ));

        // M2: Set divergent weight z_n = 16
        let mut m2 = ts.cert.clone();
        m2.weight.z_n = rat_int(16);
        cases.push((
            "9B_mut2_divergent_weight".to_string(),
            verify_transformed_series(&m2).is_err(),
        ));

        // M3: Zero weight poly_num
        let mut m3 = ts.cert.clone();
        m3.weight.poly_num = UniPolyQ::zero();
        cases.push((
            "9B_mut3_zero_weight".to_string(),
            verify_transformed_series(&m3).is_err(),
        ));

        // M4: Inject vanishing weight denominator (n - 3)
        let mut m4 = ts.cert.clone();
        m4.weight.den_factors.push(UniPolyQ::from_ints(&[-3, 1]));
        cases.push((
            "9B_mut4_vanishing_weight_den".to_string(),
            verify_transformed_series(&m4).is_err(),
        ));

        // M5: Falsely tight rho = 1/1000
        let mut m5 = ts.cert.clone();
        m5.rho = rat(1, 1000);
        cases.push((
            "9B_mut5_false_tight_rho".to_string(),
            verify_transformed_series(&m5).is_err(),
        ));

        // M6: Mutate inner transform cert_num
        let mut m6 = ts.cert.clone();
        if let Some(t0) = m6.transform.lhs.cert_num.terms.first_mut() {
            t0.coeff = &t0.coeff + BigRational::one();
        }
        cases.push((
            "9B_mut6_inner_transform_corrupt".to_string(),
            verify_transformed_series(&m6).is_err(),
        ));

        let rejected = cases.iter().filter(|(_, r)| *r).count();
        audits.push(MutationAudit {
            family: format!("Family 9B TransformedSeriesCert ({})", ts.id),
            total: cases.len(),
            rejected,
            cases,
        });
    }

    // 3. Chained ShiftDeformedTwoIndexSumCert (Row 138): 5 targeted mutations.
    {
        let mut cases = Vec::new();
        let mut m1 = row138_cert.clone();
        m1.cert_num0.terms[0].coeff = &m1.cert_num0.terms[0].coeff + BigRational::one();
        cases.push((
            "Chain_Row138_mut1_cert_num0".to_string(),
            verify_shift_deformed_two_index_sum(&m1).is_err(),
        ));

        let mut m2 = row138_cert.clone();
        m2.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 16),
            t0: rat(1, 4),
            ratio: rat(1, 2), // too tight at n = 1
            start_index: 1,
        };
        cases.push((
            "Chain_Row138_mut2_tight_n_ratio".to_string(),
            verify_shift_deformed_two_index_sum(&m2).is_err(),
        ));

        let mut m3 = row138_cert.clone();
        m3.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 16),
            t0: rat(1, 4),
            alpha: rat(1, 1), // non-convergent Raabe
            shift: 4,
            start_index: 0,
        };
        cases.push((
            "Chain_Row138_mut3_nonconvergent_raabe".to_string(),
            verify_shift_deformed_two_index_sum(&m3).is_err(),
        ));

        let mut m4 = row138_cert.clone();
        m4.base_f_den.coeffs[0] = rat_int(0); // vanishes at t = 0
        cases.push((
            "Chain_Row138_mut4_base_f_pole".to_string(),
            verify_shift_deformed_two_index_sum(&m4).is_err(),
        ));

        let mut m5 = row138_cert.clone();
        m5.growing_disc_n_ratio = rat(1, 1);
        cases.push((
            "Chain_Row138_mut5_growing_disc_ratio_one".to_string(),
            verify_shift_deformed_two_index_sum(&m5).is_err(),
        ));

        let rejected = cases.iter().filter(|(_, r)| *r).count();
        audits.push(MutationAudit {
            family: "Chained ShiftDeformedTwoIndexSumCert (Row 138)".to_string(),
            total: cases.len(),
            rejected,
            cases,
        });
    }

    // 4. Chained TwoIndexDeformedSumCert (Koecher-Apéry): 5 targeted mutations.
    if let Some(ap) = apery_cert {
        let mut cases = Vec::new();
        let mut m1 = ap.clone();
        m1.boundary.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 10),
            t0: rat(1, 10),
            ratio: rat(1, 1),
            start_index: 0,
        };
        cases.push((
            "Chain_Apery_mut1_n_ratio_one".to_string(),
            verify_two_index_deformed_sum(&m1).is_err(),
        ));

        let mut m2 = ap.clone();
        m2.boundary.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 10),
            t0: rat(1, 10),
            alpha: rat(1, 1), // violates alpha - d_G > 0 since d_G = 1
            shift: 4,
            start_index: 0,
        };
        cases.push((
            "Chain_Apery_mut2_raabe_margin_zero".to_string(),
            verify_two_index_deformed_sum(&m2).is_err(),
        ));

        let mut m3 = ap.clone();
        m3.boundary.r_s = rat(1, 2); // violates r_s < 1/2
        cases.push((
            "Chain_Apery_mut3_polydisc_r_s_half".to_string(),
            verify_two_index_deformed_sum(&m3).is_err(),
        ));

        let mut m4 = ap.clone();
        if let Some(t0) = m4.wz_cert.cert_num.terms.first_mut()
            && let Ok(one_s) = BivSeries::one(t0.coeff.max_s, t0.coeff.max_t)
            && let Ok(perturbed) = t0.coeff.add(&one_s)
        {
            t0.coeff = perturbed;
        }
        cases.push((
            "Chain_Apery_mut4_perturb_cert_num".to_string(),
            verify_two_index_deformed_sum(&m4).is_err(),
        ));

        let mut m5 = ap.clone();
        m5.boundary.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::K, // wrong axis
            s0: rat(1, 10),
            t0: rat(1, 10),
            ratio: rat(1, 2),
            start_index: 0,
        };
        cases.push((
            "Chain_Apery_mut5_wrong_majorant_axis".to_string(),
            verify_two_index_deformed_sum(&m5).is_err(),
        ));

        let rejected = cases.iter().filter(|(_, r)| *r).count();
        audits.push(MutationAudit {
            family: "Chained TwoIndexDeformedSumCert (Koecher-Apery)".to_string(),
            total: cases.len(),
            rejected,
            cases,
        });
    }

    audits
}

// ============================================================================
// Main Entrypoint
// ============================================================================

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();
    let threads = cli.threads.clamp(1, MAX_THREADS);
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global()?;

    let t_total = Instant::now();

    // Sanity check H2 shift ratios at n = 2, z = 1 (exact rational values).
    {
        let q1 = QDenSpec {
            label: "1".to_string(),
            n_pow: 0,
            lin_factors: Vec::new(),
        };
        let c4_fam = MixedFamily9D {
            kind: MixedKernelKind9D::C4OverC2Cubed,
            z_num: 1,
            z_den: 1,
            net_rate_label: "1/4".to_string(),
            rho_abs: 0.25,
            q_spec: q1.clone(),
        };
        let c4_terms = c4_fam.eval_exact_terms(&[BigInt::one()], 2);
        if c4_terms.get(1) != Some(&rat(35, 108)) {
            return Err(format!(
                "C4OverC2Cubed n=2,z=1 mismatch: got {:?}, expected 35/108",
                c4_terms.get(1)
            )
            .into());
        }
        let inv_fam = MixedFamily9D {
            kind: MixedKernelKind9D::InvC4C2,
            z_num: 1,
            z_den: 1,
            net_rate_label: "1/64".to_string(),
            rho_abs: 1.0 / 64.0,
            q_spec: q1,
        };
        let inv_terms = inv_fam.eval_exact_terms(&[BigInt::one()], 2);
        if inv_terms.get(1) != Some(&rat(1, 420)) {
            return Err(format!(
                "InvC4C2 n=2,z=1 mismatch: got {:?}, expected 1/420",
                inv_terms.get(1)
            )
            .into());
        }
    }

    // 0. Precompute StandardBasis200 at 640 bits and 768 bits, and load TrackBRegistry.
    let t_setup = Instant::now();
    let basis_640 = StandardBasis200::compute(DEFAULT_PREC_BITS)
        .ok_or("failed to compute StandardBasis200 at 640 bits")?;
    let basis_768 = StandardBasis200::compute(CONFIRM_BITS)
        .ok_or("failed to compute StandardBasis200 at 768 bits")?;
    let registry = TrackBRegistry::load_default(&cli.root)?;
    let registry_total = registry.records().len();
    let (indexed_non_harmonic, registry_seq_index) = build_registry_sequence_index(&registry);
    let setup_secs = t_setup.elapsed().as_secs_f64();

    // 1. Campaign 9A: Finite-Sum Creative-Telescoping Transformations
    let t_9a = Instant::now();
    let (cand_9a, ct_verified_9a, transforms_9a) = run_campaign_9a();
    let secs_9a = t_9a.elapsed().as_secs_f64();
    let sum_eq_sum_count = transforms_9a
        .iter()
        .filter(|t| t.kind == "Sum == Sum")
        .count();
    let sum_eq_closed_count = transforms_9a
        .iter()
        .filter(|t| t.kind == "Sum == ClosedTerm")
        .count();
    let order1_9a = transforms_9a.iter().filter(|t| t.order == 1).count();
    let order2_9a = transforms_9a.iter().filter(|t| t.order == 2).count();
    let order3_9a = transforms_9a.iter().filter(|t| t.order == 3).count();

    // 2. Campaign 9B: Infinite-Series Transformations + PSLQ + WZ Chaining
    let t_9b = Instant::now();
    let (series_9b, row138_cert, apery_cert) =
        run_campaign_9b(&transforms_9a, &basis_640, &basis_768);
    let secs_9b = t_9b.elapsed().as_secs_f64();
    let pslq_total_9b = series_9b
        .iter()
        .filter(|s| s.pslq_closed_form.is_some())
        .count();
    let pslq_non_const_9b = series_9b.iter().filter(|s| s.pslq_non_constant).count();
    let companion_wz_9b = series_9b
        .iter()
        .filter(|s| s.companion_wz_cert.is_some())
        .count();

    // 3. Campaign 9C: High-Precision PSLQ Scan on Novel Hypergeometric Series
    let t_9c = Instant::now();
    let (families_9c, excluded_9c, unique_9c, hits_9c) =
        run_campaign_9c(&registry_seq_index, &basis_640, &basis_768);
    let grouped_9c = group_9c_hits_by_kernel(&hits_9c);
    let secs_9c = t_9c.elapsed().as_secs_f64();

    // 4. Campaign 9D: Harmonic-Weighted Inverse-Binomial & Mixed-Binomial PSLQ Scan
    let t_9d = Instant::now();
    let (harmonic_families_9d, mixed_families_9d, excluded_9d, hits_9d) =
        run_campaign_9d(&registry_seq_index, &basis_640, &basis_768);
    let secs_9d = t_9d.elapsed().as_secs_f64();

    // 5. Negative Mutation Audits
    let t_mut = Instant::now();
    let audits = run_negative_mutations(
        &transforms_9a,
        &series_9b,
        &row138_cert,
        apery_cert.as_ref(),
    );
    let secs_mut = t_mut.elapsed().as_secs_f64();
    let mut_total: usize = audits.iter().map(|a| a.total).sum();
    let mut_rejected: usize = audits.iter().map(|a| a.rejected).sum();
    if mut_rejected != mut_total {
        return Err(format!(
            "negative mutation check failed: only {mut_rejected}/{mut_total} rejected"
        )
        .into());
    }

    let total_secs = t_total.elapsed().as_secs_f64();

    if cli.json {
        let report: Value = json!({
            "threads": threads,
            "runtime_secs": {
                "setup": setup_secs,
                "campaign_9a": secs_9a,
                "campaign_9b": secs_9b,
                "campaign_9c": secs_9c,
                "campaign_9d": secs_9d,
                "mutations": secs_mut,
                "total": total_secs,
            },
            "registry": {
                "total_records": registry_total,
                "indexed_non_harmonic_sequences": indexed_non_harmonic,
                "indexed_shifted_windows": registry_seq_index.len(),
            },
            "campaign_9a": {
                "evidence_level": format!("{:?}", EvidenceLevel::Proved),
                "candidates_scanned": cand_9a,
                "ct_certs_verified": ct_verified_9a,
                "nontrivial_transforms_proved": transforms_9a.len(),
                "sum_eq_sum": sum_eq_sum_count,
                "sum_eq_closed": sum_eq_closed_count,
                "by_order": { "order_1": order1_9a, "order_2": order2_9a, "order_3": order3_9a },
                "transforms": transforms_9a.iter().map(|t| json!({
                    "id": t.id,
                    "kind": t.kind,
                    "order": t.order,
                    "n_start": t.n_start,
                    "lhs": t.lhs_desc,
                    "rhs": t.rhs_desc,
                    "recurrence": t.recurrence_desc,
                    "first_terms": t.first_terms,
                })).collect::<Vec<_>>(),
            },
            "campaign_9b": {
                "series_equality_evidence_level": format!("{:?}", EvidenceLevel::Proved),
                "closed_form_evaluation_evidence_level": format!("{:?}", EvidenceLevel::Numeric),
                "transformed_series_proved": series_9b.len(),
                "pslq_confirmed_hits": pslq_total_9b,
                "pslq_non_constant_hits": pslq_non_const_9b,
                "companion_wz_certs_verified_separately": companion_wz_9b,
                "series": series_9b.iter().take(40).map(|s| json!({
                    "id": s.id,
                    "transform_id": s.transform_id,
                    "transform_kind": s.transform_kind,
                    "order": s.order,
                    "weight": s.weight_label,
                    "rate": s.rate_label,
                    "lhs": s.lhs_desc,
                    "rhs": s.rhs_desc,
                    "rho": s.rho,
                    "decimal_40": s.decimal_40,
                    "pslq_closed_form": s.pslq_closed_form,
                    "pslq_non_constant": s.pslq_non_constant,
                    "snr_640": s.snr_640,
                    "snr_768": s.snr_768,
                    "companion_wz_cert": s.companion_wz_cert,
                })).collect::<Vec<_>>(),
            },
            "campaign_9c": {
                "evidence_level": format!("{:?}", EvidenceLevel::Numeric),
                "families_scanned": families_9c,
                "hits_excluded_by_registry": excluded_9c,
                "unique_confirmed_hits": unique_9c,
                "distinct_kernels": grouped_9c.len(),
                "grouped_kernels": grouped_9c.iter().map(|g| json!({
                    "a_c2": g.a_c2,
                    "b_c3": g.b_c3,
                    "z_num": g.z_num,
                    "z_den": g.z_den,
                    "rate": g.rate_label,
                    "hit_count": g.hit_count,
                    "rep_id": g.representative.id,
                    "rep_series": g.representative.series_desc,
                    "rep_closed_form": g.representative.closed_form,
                    "rep_snr_640": g.representative.snr_640,
                    "rep_snr_768": g.representative.snr_768,
                    "rep_max_coeff_bits": g.representative.max_coeff_bits,
                })).collect::<Vec<_>>(),
                "hits": hits_9c.iter().take(40).map(|h| json!({
                    "id": h.id,
                    "rate": h.rate_label,
                    "p_degree": h.p_degree,
                    "series": h.series_desc,
                    "closed_form": h.closed_form,
                    "snr_640": h.snr_640,
                    "snr_768": h.snr_768,
                    "max_coeff_bits": h.max_coeff_bits,
                    "decimal_40": h.decimal_40,
                    "registry_status": h.registry_status,
                    "wz_proof_attempt": h.wz_proof_attempt,
                })).collect::<Vec<_>>(),
            },
            "campaign_9d": {
                "evidence_level": format!("{:?}", EvidenceLevel::Numeric),
                "harmonic_families_scanned": harmonic_families_9d,
                "mixed_families_scanned": mixed_families_9d,
                "hits_excluded_by_registry": excluded_9d,
                "unique_confirmed_hits": hits_9d.len(),
                "hits": hits_9d.iter().map(|h| json!({
                    "id": h.id,
                    "subfamily": h.subfamily,
                    "kernel": h.kernel_label,
                    "rate": h.rate_label,
                    "p_degree": h.p_degree,
                    "series": h.series_desc,
                    "closed_form": h.closed_form,
                    "snr_640": h.snr_640,
                    "snr_768": h.snr_768,
                    "max_coeff_bits": h.max_coeff_bits,
                    "decimal_40": h.decimal_40,
                    "has_high_weight_target": h.has_high_weight_target,
                    "wz_proof_attempt": h.wz_proof_attempt,
                })).collect::<Vec<_>>(),
            },
            "negative_mutations": {
                "total": mut_total,
                "rejected": mut_rejected,
                "families": audits.iter().map(|a| json!({
                    "family": a.family,
                    "total": a.total,
                    "rejected": a.rejected,
                    "cases": a.cases,
                })).collect::<Vec<_>>(),
            }
        });
        println!("{}", serde_json::to_string_pretty(&report)?);
        return Ok(());
    }

    println!("=== Stage 9.2: Creative-Telescoping & High-Precision PSLQ Discovery ===");
    println!(
        "Threads: {threads} | Total runtime: {total_secs:.3}s (setup {setup_secs:.3}s, 9A {secs_9a:.3}s, 9B {secs_9b:.3}s, 9C {secs_9c:.3}s, 9D {secs_9d:.3}s, mutations {secs_mut:.3}s)"
    );
    println!(
        "TrackBRegistry: {registry_total} records ({indexed_non_harmonic} finite-prefix sequences incl. harmonic, {} 8-term shifted fingerprint windows indexed)",
        registry_seq_index.len()
    );
    println!();

    println!(
        "--- Family 9A: Finite-Sum Creative-Telescoping Transformations [Evidence: Proved] ---"
    );
    println!(
        "Scanned: {cand_9a} | Verified CT certs: {ct_verified_9a} | Non-trivial transforms proved: {} (Sum==Sum: {sum_eq_sum_count}, Sum==ClosedTerm: {sum_eq_closed_count} | order1={order1_9a}, order2={order2_9a}, order3={order3_9a})",
        transforms_9a.len()
    );
    for tr in transforms_9a.iter().take(25) {
        println!(
            "  [{}] ({}, ord={}, n>={}) {}  ==  {}   [terms: {}]",
            tr.id,
            tr.kind,
            tr.order,
            tr.n_start,
            tr.lhs_desc,
            tr.rhs_desc,
            tr.first_terms.join(", ")
        );
    }
    println!();

    println!(
        "--- Family 9B: Infinite-Series Transformations [Series Eq: Proved | Closed-Form Eval: Numeric] ---"
    );
    println!(
        "Proved TransformedSeriesCerts: {} | PSLQ confirmed (640 & 768 bits): {pslq_total_9b} (non-constant: {pslq_non_const_9b}) | Companion WZ certs verified separately (closed-form eval Numeric): {companion_wz_9b}",
        series_9b.len()
    );
    for s in series_9b.iter().take(25) {
        let cf = s
            .pslq_closed_form
            .as_deref()
            .unwrap_or("(no basis relation)");
        let snr = match (s.snr_640, s.snr_768) {
            (Some(a), Some(b)) => format!("SNR={a}/{b}b"),
            _ => "SNR=-".to_string(),
        };
        let chain = s
            .companion_wz_cert
            .as_deref()
            .map(|c| format!(" | {c}"))
            .unwrap_or_default();
        println!(
            "  [{}] ({}, ord={}, w={}, rho={}) => {cf} [{snr}]{chain}",
            s.id, s.transform_id, s.order, s.weight_label, s.rho
        );
    }
    println!();

    println!(
        "--- Family 9C: High-Precision PSLQ Scan on Hypergeometric Series [Evidence: Numeric] ---"
    );
    println!(
        "Families scanned: {families_9c} | Excluded by TrackBRegistry 8-term fingerprint filter: {excluded_9c} | Unique confirmed PSLQ hits (640 & 768 bits, 10-term fingerprint dedup): {unique_9c} across {} distinct (a, b, z) kernels",
        grouped_9c.len()
    );
    println!(
        "All {} distinct (a, b, z) kernels in 9C (1 canonical representative per kernel):",
        grouped_9c.len()
    );
    for g in &grouped_9c {
        let z_str = if g.z_den == 1 {
            format!("{}", g.z_num)
        } else {
            format!("{}/{}", g.z_num, g.z_den)
        };
        println!(
            "  kernel(a={}, b={}, z={}, rate={}) [hits={}] rep [{}] (bits={}, SNR={}/{}b): {}  =  {}",
            g.a_c2,
            g.b_c3,
            z_str,
            g.rate_label,
            g.hit_count,
            g.representative.id,
            g.representative.max_coeff_bits,
            g.representative.snr_640,
            g.representative.snr_768,
            g.representative.series_desc,
            g.representative.closed_form
        );
    }
    println!();

    println!(
        "--- Family 9D: Harmonic-Binomial & Mixed-Binomial/Pochhammer PSLQ Scan [Evidence: Numeric] ---"
    );
    println!(
        "Harmonic families scanned: {harmonic_families_9d} | Mixed-binomial/Pochhammer families scanned: {mixed_families_9d} | Excluded by TrackBRegistry: {excluded_9d} | Unique confirmed novel PSLQ hits (640 & 768 bits): {}",
        hits_9d.len()
    );
    for h in &hits_9d {
        println!(
            "  [{}] ({}, kernel={}, rate={}, degP={}, bits={}, SNR={}/{}b, hw={}) {}  =  {}  [{}]",
            h.id,
            h.subfamily,
            h.kernel_label,
            h.rate_label,
            h.p_degree,
            h.max_coeff_bits,
            h.snr_640,
            h.snr_768,
            h.has_high_weight_target,
            h.series_desc,
            h.closed_form,
            h.wz_proof_attempt
        );
    }
    println!();

    println!("--- Negative Mutation Audits ---");
    for a in &audits {
        println!("  {}: {}/{} rejected (100%)", a.family, a.rejected, a.total);
    }
    println!("Total mutations rejected: {mut_rejected}/{mut_total} (100%)");

    // Suppress unused helper warning cleanly
    let _ = eval_rational_series_fixed(0, 0, DEFAULT_PREC_BITS, |_| Some(BigRational::zero()));

    Ok(())
}
