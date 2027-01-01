//! Exact truncated bivariate power-series ring `Q[s, t] / (s^(M + 1), t^(N + 1))`
//! and `(s, t)`-deformed hypergeometric telescoping (WZ) certificates.
//!
//! This module provides three layers in pure Rust (zero C dependencies):
//! 1. [`BivSeries`]: exact arithmetic (`add`, `sub`, `mul`, `scale`, `inv`, `shift_factor`,
//!    `rising_factorial`) in `Q[s, t] / (s^(M + 1), t^(N + 1))` for `M, N <= 4`.
//! 2. [`DeformedWzCert`]: exact verification of a deformed hypergeometric WZ pair
//!    `F(n + 1, k; s, t) - F(n, k; s, t) = G(n, k + 1; s, t) - G(n, k; s, t)` via
//!    cleared multivariate polynomial evaluation on a sufficient `(deg_n + 1) x (deg_k + 1)`
//!    grid over [`BivSeries`], together with algebraic domain-positivity guards and a
//!    certified uniform geometric or Raabe tail majorant on `|s| <= s0, |t| <= t0`
//!    (`0 < s0, t0 < 1/2`).
//! 3. [`DeformedHarmonicGoal`]: exact symbolic extraction of harmonic-weighted summands
//!    (`H_n`, `H_n^(2)`, `H_{2n}`, `H_n * H_n^(2)`, and shifted variants) from rising
//!    factorials, bound to a verified [`DeformedWzCert`] and its boundary series.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

/// Maximum truncation order `M` or `N` in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
pub const MAX_SERIES_ORDER: usize = 4;
/// Maximum number of `(n, k)` monomial terms in one [`NkBivPoly`].
pub const MAX_POLY_TERMS: usize = 64;
/// Maximum degree in `n` or `k` for one [`NkBivPoly`].
pub const MAX_NK_DEGREE: usize = 12;
/// Maximum grid degree allowed for cleared polynomial checks.
pub const MAX_GRID_DEGREE: usize = 32;
/// Maximum rising-factorial factors in one [`DeformedHarmonicGoal`].
pub const MAX_RISING_FACTORS: usize = 12;
const MAX_CERT_BITS: u64 = 8192;

/// Error returned when a bivariate series operation or deformed WZ certificate fails.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DeformSeriesError {
    #[error("series truncation order ({max_s}, {max_t}) exceeds maximum {MAX_SERIES_ORDER}")]
    OrderOutOfBounds { max_s: usize, max_t: usize },
    #[error("malformed bivariate series: {0}")]
    MalformedSeries(String),
    #[error("series shape mismatch: left {lhs:?}, right {rhs:?}")]
    ShapeMismatch {
        lhs: (usize, usize),
        rhs: (usize, usize),
    },
    #[error("cannot invert bivariate series with zero constant term")]
    ZeroConstantTermInverse,
    #[error("rational value has non-positive denominator or exceeds bit limit")]
    InvalidRational,
    #[error("invalid (n, k) polynomial: {0}")]
    InvalidPoly(String),
    #[error("hypergeometric shift compatibility failed at (n={n}, k={k})")]
    CompatibilityIdentityFailed { n: i64, k: i64 },
    #[error("deformed WZ telescoping identity failed at (n={n}, k={k})")]
    TelescopingIdentityFailed { n: i64, k: i64 },
    #[error("domain positivity guard failed: {0}")]
    DomainPositivityFailed(String),
    #[error("uniform tail majorant check failed: {0}")]
    InvalidTailMajorant(String),
    #[error("deformed harmonic goal failed: {0}")]
    HarmonicGoalMismatch(String),
}

fn rat_int(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn valid_rational(q: &BigRational) -> bool {
    q.denom().is_positive()
}

fn within_bits(q: &BigRational, max_bits: u64) -> bool {
    q.denom().is_positive() && q.numer().bits().max(q.denom().bits()) <= max_bits
}

fn binomial_usize(n: usize, k: usize) -> BigInt {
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

/// Element of the exact truncated bivariate power-series ring
/// `Q[s, t] / (s^(max_s + 1), t^(max_t + 1))` with `max_s, max_t <= 4`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BivSeries {
    pub max_s: usize,
    pub max_t: usize,
    /// `coeffs[a][b]` holds the exact rational coefficient of `s^a * t^b`.
    pub coeffs: Vec<Vec<BigRational>>,
}

impl BivSeries {
    /// Validate dimensions, order limits (`<= 4`), and rational denominators.
    pub fn validate(&self) -> Result<(), DeformSeriesError> {
        if self.max_s > MAX_SERIES_ORDER || self.max_t > MAX_SERIES_ORDER {
            return Err(DeformSeriesError::OrderOutOfBounds {
                max_s: self.max_s,
                max_t: self.max_t,
            });
        }
        if self.coeffs.len() != self.max_s + 1 {
            return Err(DeformSeriesError::MalformedSeries(format!(
                "expected {} rows, got {}",
                self.max_s + 1,
                self.coeffs.len()
            )));
        }
        for (a, row) in self.coeffs.iter().enumerate() {
            if row.len() != self.max_t + 1 {
                return Err(DeformSeriesError::MalformedSeries(format!(
                    "row {a} has length {}, expected {}",
                    row.len(),
                    self.max_t + 1
                )));
            }
            if row.iter().any(|c| !valid_rational(c)) {
                return Err(DeformSeriesError::InvalidRational);
            }
        }
        Ok(())
    }

    fn check_bounds(max_s: usize, max_t: usize) -> Result<(), DeformSeriesError> {
        if max_s > MAX_SERIES_ORDER || max_t > MAX_SERIES_ORDER {
            return Err(DeformSeriesError::OrderOutOfBounds { max_s, max_t });
        }
        Ok(())
    }

    fn check_same_shape(&self, rhs: &Self) -> Result<(), DeformSeriesError> {
        self.validate()?;
        rhs.validate()?;
        if self.max_s != rhs.max_s || self.max_t != rhs.max_t {
            return Err(DeformSeriesError::ShapeMismatch {
                lhs: (self.max_s, self.max_t),
                rhs: (rhs.max_s, rhs.max_t),
            });
        }
        Ok(())
    }

    /// Construct the additive identity `0` in `Q[s, t] / (s^(max_s + 1), t^(max_t + 1))`.
    pub fn zero(max_s: usize, max_t: usize) -> Result<Self, DeformSeriesError> {
        Self::check_bounds(max_s, max_t)?;
        Ok(Self {
            max_s,
            max_t,
            coeffs: vec![vec![BigRational::zero(); max_t + 1]; max_s + 1],
        })
    }

    /// Construct the multiplicative identity `1` in `Q[s, t] / (s^(max_s + 1), t^(max_t + 1))`.
    pub fn one(max_s: usize, max_t: usize) -> Result<Self, DeformSeriesError> {
        Self::constant(max_s, max_t, BigRational::one())
    }

    /// Construct a constant series `value` in `Q[s, t] / (s^(max_s + 1), t^(max_t + 1))`.
    pub fn constant(
        max_s: usize,
        max_t: usize,
        value: BigRational,
    ) -> Result<Self, DeformSeriesError> {
        if !valid_rational(&value) {
            return Err(DeformSeriesError::InvalidRational);
        }
        let mut s = Self::zero(max_s, max_t)?;
        s.coeffs[0][0] = value;
        Ok(s)
    }

    /// Construct the affine shift factor `base + coeff_s * s + coeff_t * t`, truncated
    /// to `(max_s, max_t)`.
    pub fn shift_factor(
        max_s: usize,
        max_t: usize,
        base: BigRational,
        coeff_s: BigRational,
        coeff_t: BigRational,
    ) -> Result<Self, DeformSeriesError> {
        if !valid_rational(&base) || !valid_rational(&coeff_s) || !valid_rational(&coeff_t) {
            return Err(DeformSeriesError::InvalidRational);
        }
        let mut out = Self::constant(max_s, max_t, base)?;
        if max_s >= 1 {
            out.coeffs[1][0] = coeff_s;
        }
        if max_t >= 1 {
            out.coeffs[0][1] = coeff_t;
        }
        Ok(out)
    }

    /// Return the exact coefficient of `s^a * t^b`, or `None` if out of range.
    pub fn coeff(&self, a: usize, b: usize) -> Option<&BigRational> {
        self.coeffs.get(a).and_then(|row| row.get(b))
    }

    /// Return the constant term `[s^0 t^0]`.
    pub fn const_term(&self) -> Result<&BigRational, DeformSeriesError> {
        self.validate()?;
        Ok(&self.coeffs[0][0])
    }

    /// Return `true` when every stored coefficient equals zero.
    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|row| row.iter().all(Zero::is_zero))
    }

    /// Exact series addition.
    pub fn add(&self, rhs: &Self) -> Result<Self, DeformSeriesError> {
        self.check_same_shape(rhs)?;
        let mut out = Self::zero(self.max_s, self.max_t)?;
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                out.coeffs[a][b] = &self.coeffs[a][b] + &rhs.coeffs[a][b];
            }
        }
        Ok(out)
    }

    /// Exact series subtraction.
    pub fn sub(&self, rhs: &Self) -> Result<Self, DeformSeriesError> {
        self.check_same_shape(rhs)?;
        let mut out = Self::zero(self.max_s, self.max_t)?;
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                out.coeffs[a][b] = &self.coeffs[a][b] - &rhs.coeffs[a][b];
            }
        }
        Ok(out)
    }

    /// Exact additive negation.
    pub fn neg(&self) -> Result<Self, DeformSeriesError> {
        self.validate()?;
        let mut out = Self::zero(self.max_s, self.max_t)?;
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                out.coeffs[a][b] = -&self.coeffs[a][b];
            }
        }
        Ok(out)
    }

    /// Multiply every coefficient by a rational scalar.
    pub fn scale(&self, factor: &BigRational) -> Result<Self, DeformSeriesError> {
        self.validate()?;
        if !valid_rational(factor) {
            return Err(DeformSeriesError::InvalidRational);
        }
        let mut out = Self::zero(self.max_s, self.max_t)?;
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                out.coeffs[a][b] = &self.coeffs[a][b] * factor;
            }
        }
        Ok(out)
    }

    /// Exact Cauchy product truncated modulo `(s^(max_s + 1), t^(max_t + 1))`.
    pub fn mul(&self, rhs: &Self) -> Result<Self, DeformSeriesError> {
        self.check_same_shape(rhs)?;
        let mut out = Self::zero(self.max_s, self.max_t)?;
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                let mut acc = BigRational::zero();
                for i in 0..=a {
                    for j in 0..=b {
                        let lhs_v = &self.coeffs[i][j];
                        let rhs_v = &rhs.coeffs[a - i][b - j];
                        if !lhs_v.is_zero() && !rhs_v.is_zero() {
                            acc += lhs_v * rhs_v;
                        }
                    }
                }
                out.coeffs[a][b] = acc;
            }
        }
        Ok(out)
    }

    /// Exact multiplicative inverse modulo `(s^(max_s + 1), t^(max_t + 1))`.
    ///
    /// Fails with [`DeformSeriesError::ZeroConstantTermInverse`] when `[s^0 t^0] == 0`.
    pub fn inv(&self) -> Result<Self, DeformSeriesError> {
        self.validate()?;
        let c0 = &self.coeffs[0][0];
        if c0.is_zero() {
            return Err(DeformSeriesError::ZeroConstantTermInverse);
        }
        let inv_c0 = c0.recip();
        let mut out = Self::zero(self.max_s, self.max_t)?;
        out.coeffs[0][0] = inv_c0.clone();
        for a in 0..=self.max_s {
            for b in 0..=self.max_t {
                if a == 0 && b == 0 {
                    continue;
                }
                let mut sum = BigRational::zero();
                for i in 0..=a {
                    for j in 0..=b {
                        if i == 0 && j == 0 {
                            continue;
                        }
                        let a_ij = &self.coeffs[i][j];
                        let b_rem = &out.coeffs[a - i][b - j];
                        if !a_ij.is_zero() && !b_rem.is_zero() {
                            sum += a_ij * b_rem;
                        }
                    }
                }
                out.coeffs[a][b] = -&inv_c0 * sum;
            }
        }
        Ok(out)
    }

    /// Exact series division `self * rhs.inv()`.
    pub fn div(&self, rhs: &Self) -> Result<Self, DeformSeriesError> {
        let inv = rhs.inv()?;
        self.mul(&inv)
    }

    /// Exact non-negative integer power in `BivSeries`.
    pub fn pow(&self, exp: u32) -> Result<Self, DeformSeriesError> {
        self.validate()?;
        let mut acc = Self::one(self.max_s, self.max_t)?;
        let mut cur = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&cur)?;
            }
            e >>= 1;
            if e > 0 {
                cur = cur.mul(&cur)?;
            }
        }
        Ok(acc)
    }

    /// Exact rising factorial `(base + coeff_s * s + coeff_t * t)_n` in `BivSeries`.
    pub fn rising_factorial(
        max_s: usize,
        max_t: usize,
        base: BigRational,
        coeff_s: BigRational,
        coeff_t: BigRational,
        n: usize,
    ) -> Result<Self, DeformSeriesError> {
        let mut acc = Self::one(max_s, max_t)?;
        for j in 0..n {
            let factor = Self::shift_factor(
                max_s,
                max_t,
                &base + rat_int(j as i64),
                coeff_s.clone(),
                coeff_t.clone(),
            )?;
            acc = acc.mul(&factor)?;
        }
        Ok(acc)
    }
}

/// One monomial term `coeff * n^deg_n * k^deg_k` with coefficient in [`BivSeries`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NkTerm {
    pub deg_n: usize,
    pub deg_k: usize,
    pub coeff: BivSeries,
}

/// Bivariate polynomial in integer indices `(n, k)` over `BivSeries`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NkBivPoly {
    pub max_s: usize,
    pub max_t: usize,
    pub terms: Vec<NkTerm>,
}

impl NkBivPoly {
    /// Validate bounds, term count, degree limits, and coefficient shapes.
    pub fn validate(&self) -> Result<(), DeformSeriesError> {
        BivSeries::check_bounds(self.max_s, self.max_t)?;
        if self.terms.len() > MAX_POLY_TERMS {
            return Err(DeformSeriesError::InvalidPoly(format!(
                "term count {} exceeds limit {MAX_POLY_TERMS}",
                self.terms.len()
            )));
        }
        for term in &self.terms {
            if term.deg_n > MAX_NK_DEGREE || term.deg_k > MAX_NK_DEGREE {
                return Err(DeformSeriesError::InvalidPoly(format!(
                    "monomial degree ({}, {}) exceeds limit {MAX_NK_DEGREE}",
                    term.deg_n, term.deg_k
                )));
            }
            term.coeff.validate()?;
            if term.coeff.max_s != self.max_s || term.coeff.max_t != self.max_t {
                return Err(DeformSeriesError::ShapeMismatch {
                    lhs: (self.max_s, self.max_t),
                    rhs: (term.coeff.max_s, term.coeff.max_t),
                });
            }
            for row in &term.coeff.coeffs {
                if row.iter().any(|c| !within_bits(c, MAX_CERT_BITS)) {
                    return Err(DeformSeriesError::InvalidRational);
                }
            }
        }
        Ok(())
    }

    /// Construct a constant `(n, k)` polynomial from a single [`BivSeries`].
    pub fn from_series(coeff: BivSeries) -> Result<Self, DeformSeriesError> {
        coeff.validate()?;
        Ok(Self {
            max_s: coeff.max_s,
            max_t: coeff.max_t,
            terms: vec![NkTerm {
                deg_n: 0,
                deg_k: 0,
                coeff,
            }],
        })
    }

    /// Maximum degree in `n`.
    pub fn deg_n(&self) -> usize {
        self.terms.iter().map(|t| t.deg_n).max().unwrap_or(0)
    }

    /// Maximum degree in `k`.
    pub fn deg_k(&self) -> usize {
        self.terms.iter().map(|t| t.deg_k).max().unwrap_or(0)
    }

    /// Evaluate the polynomial at exact integers `(n, k)`, returning a [`BivSeries`].
    pub fn eval(&self, n: i64, k: i64) -> Result<BivSeries, DeformSeriesError> {
        self.validate()?;
        let n_big = BigInt::from(n);
        let k_big = BigInt::from(k);
        let mut acc = BivSeries::zero(self.max_s, self.max_t)?;
        for term in &self.terms {
            let factor = BigRational::from_integer(
                n_big.pow(term.deg_n as u32) * k_big.pow(term.deg_k as u32),
            );
            let scaled = term.coeff.scale(&factor)?;
            acc = acc.add(&scaled)?;
        }
        Ok(acc)
    }

    /// Collect shifted polynomial `P(n + shift_n, k + shift_k; s, t)` into a canonical map
    /// `(deg_n, deg_k) -> BivSeries`.
    fn shifted_map(
        &self,
        shift_n: usize,
        shift_k: usize,
    ) -> Result<BTreeMap<(usize, usize), BivSeries>, DeformSeriesError> {
        self.validate()?;
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        let sn = BigInt::from(shift_n);
        let sk = BigInt::from(shift_k);
        for term in &self.terms {
            for i in 0..=term.deg_n {
                let cn = binomial_usize(term.deg_n, i) * sn.pow((term.deg_n - i) as u32);
                if cn.is_zero() {
                    continue;
                }
                for j in 0..=term.deg_k {
                    let ck = binomial_usize(term.deg_k, j) * sk.pow((term.deg_k - j) as u32);
                    if ck.is_zero() {
                        continue;
                    }
                    let scale = BigRational::from_integer(&cn * ck);
                    let contrib = term.coeff.scale(&scale)?;
                    match map.get_mut(&(i, j)) {
                        Some(existing) => {
                            *existing = existing.add(&contrib)?;
                        }
                        None => {
                            map.insert((i, j), contrib);
                        }
                    }
                }
            }
        }
        Ok(map)
    }
}

/// Which summation index carries the uniform tail majorant or harmonic extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TailAxis {
    /// Summation over `n` (with `k >= k_start` fixed).
    N,
    /// Summation over `k` (with `n >= n_start` fixed).
    K,
}

/// Certified uniform convergence majorant on the closed polydisc
/// `|s| <= s0, |t| <= t0` (`0 < s0, t0 < 1/2`).
///
/// Proves that coefficient extraction `[s^a t^b]` commutes with the infinite sum
/// along `axis`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum TailMajorant {
    /// Uniform geometric bound `|u(m + 1) / u(m)| <= ratio < 1` for all `m >= start_index`.
    Geometric {
        axis: TailAxis,
        s0: BigRational,
        t0: BigRational,
        ratio: BigRational,
        start_index: usize,
    },
    /// Uniform Raabe bound `|u(m + 1) / u(m)| <= 1 - alpha / (m + shift)` with `alpha > 1`
    /// and `shift >= 1` for all `m >= start_index`.
    Raabe {
        axis: TailAxis,
        s0: BigRational,
        t0: BigRational,
        alpha: BigRational,
        shift: usize,
        start_index: usize,
    },
}

impl TailMajorant {
    /// Return the summation axis governed by this majorant.
    pub fn axis(&self) -> TailAxis {
        match self {
            Self::Geometric { axis, .. } | Self::Raabe { axis, .. } => *axis,
        }
    }

    /// Return the certified polydisc radii `(s0, t0)`.
    pub fn polydisc(&self) -> (&BigRational, &BigRational) {
        match self {
            Self::Geometric { s0, t0, .. } | Self::Raabe { s0, t0, .. } => (s0, t0),
        }
    }
}

/// Certificate for an `(s, t)`-deformed hypergeometric WZ / telescoping identity:
///
/// `F(n + 1, k; s, t) - F(n, k; s, t) = G(n, k + 1; s, t) - G(n, k; s, t)`,
///
/// where `F(n + 1, k) / F(n, k) = p_n / q_n`, `F(n, k + 1) / F(n, k) = p_k / q_k`,
/// and `G(n, k) / F(n, k) = cert_num / cert_den`.
///
/// A 1D deformed telescoping sum `H(k) = G(k + 1) - G(k)` is represented by setting
/// `p_n = 2`, `q_n = 1` (so `p_n / q_n - 1 = 1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeformedWzCert {
    pub max_s: usize,
    pub max_t: usize,
    #[serde(default)]
    pub n_start: usize,
    #[serde(default)]
    pub k_start: usize,
    pub p_n: NkBivPoly,
    pub q_n: NkBivPoly,
    pub p_k: NkBivPoly,
    pub q_k: NkBivPoly,
    pub cert_num: NkBivPoly,
    pub cert_den: NkBivPoly,
    /// Required uniform tail majorant certifying `[s^a t^b]` commutes with the infinite sum.
    pub tail_majorant: Option<TailMajorant>,
}

/// Exact scalar polynomial in `(n, k)` represented as `(deg_n, deg_k) -> BigRational`.
type ScalarNkPoly = BTreeMap<(usize, usize), BigRational>;

fn scalar_add_scaled(acc: &mut ScalarNkPoly, poly: &ScalarNkPoly, scale: &BigRational) {
    if scale.is_zero() {
        return;
    }
    for (&key, coeff) in poly {
        let entry = acc.entry(key).or_insert_with(BigRational::zero);
        *entry += coeff * scale;
    }
}

fn scalar_mul_linear_axis(
    poly: &ScalarNkPoly,
    axis: TailAxis,
    const_term: &BigRational,
) -> ScalarNkPoly {
    let mut out = ScalarNkPoly::new();
    for (&(dn, dk), coeff) in poly {
        if coeff.is_zero() {
            continue;
        }
        let shifted_key = match axis {
            TailAxis::N => (dn + 1, dk),
            TailAxis::K => (dn, dk + 1),
        };
        *out.entry(shifted_key).or_insert_with(BigRational::zero) += coeff.clone();
        if !const_term.is_zero() {
            *out.entry((dn, dk)).or_insert_with(BigRational::zero) += coeff * const_term;
        }
    }
    out
}

/// Certify that the constant-term polynomial `poly(n + n0, k + k0; 0, 0)` has uniform
/// non-zero sign (`+1` or `-1`) for all integers `n >= 0, k >= 0`.
///
/// Sufficient algebraic condition: all shifted monomial coefficients have the same sign
/// and the shifted constant term `(0, 0)` is strictly non-zero.
fn certify_uniform_const_sign(
    poly: &NkBivPoly,
    n0: usize,
    k0: usize,
    label: &str,
) -> Result<i8, DeformSeriesError> {
    let map = poly.shifted_map(n0, k0)?;
    let c0 = map
        .get(&(0, 0))
        .map(|s| s.coeffs[0][0].clone())
        .unwrap_or_else(BigRational::zero);
    if c0.is_zero() {
        return Err(DeformSeriesError::DomainPositivityFailed(format!(
            "{label} constant term vanishes at (n={n0}, k={k0})"
        )));
    }
    let sign: i8 = if c0.is_positive() { 1 } else { -1 };
    for ((dn, dk), series) in &map {
        let val = &series.coeffs[0][0];
        if (sign > 0 && val.is_negative()) || (sign < 0 && val.is_positive()) {
            return Err(DeformSeriesError::DomainPositivityFailed(format!(
                "{label} constant term has mixed sign at monomial n^{dn} k^{dk}"
            )));
        }
    }
    Ok(sign)
}

/// Compute an exact coefficient-wise upper-bound polynomial `P^up(n, k)` such that
/// `|P(n + n0, k + k0; s, t)| <= P^up(n, k)` for all `n, k >= 0` and `|s| <= s0, |t| <= t0`.
fn upper_bound_poly(
    poly: &NkBivPoly,
    n0: usize,
    k0: usize,
    s0: &BigRational,
    t0: &BigRational,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let map = poly.shifted_map(n0, k0)?;
    let mut out = ScalarNkPoly::new();
    for (key, series) in map {
        let mut bound = BigRational::zero();
        for (a, row) in series.coeffs.iter().enumerate() {
            let sa = s0.pow(a as i32);
            for (b, c) in row.iter().enumerate() {
                if !c.is_zero() {
                    bound += c.abs() * &sa * t0.pow(b as i32);
                }
            }
        }
        if !bound.is_zero() {
            out.insert(key, bound);
        }
    }
    Ok(out)
}

/// Compute an exact coefficient-wise lower-bound polynomial `Q^lo(n, k)` such that
/// `|Q(n + n0, k + k0; s, t)| >= Q^lo(n, k) > 0` for all `n, k >= 0` and
/// `|s| <= s0, |t| <= t0`.
fn lower_bound_poly(
    poly: &NkBivPoly,
    n0: usize,
    k0: usize,
    s0: &BigRational,
    t0: &BigRational,
    sign: i8,
    label: &str,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let map = poly.shifted_map(n0, k0)?;
    let sign_rat = rat_int(i64::from(sign));
    let mut out = ScalarNkPoly::new();
    for (key, series) in map {
        let base = &series.coeffs[0][0] * &sign_rat;
        let mut pert = BigRational::zero();
        for (a, row) in series.coeffs.iter().enumerate() {
            let sa = s0.pow(a as i32);
            for (b, c) in row.iter().enumerate() {
                if a == 0 && b == 0 {
                    continue;
                }
                if !c.is_zero() {
                    pert += c.abs() * &sa * t0.pow(b as i32);
                }
            }
        }
        let lo = base - pert;
        if lo.is_negative() {
            return Err(DeformSeriesError::InvalidTailMajorant(format!(
                "{label} lower bound becomes negative at monomial n^{} k^{}",
                key.0, key.1
            )));
        }
        if !lo.is_zero() {
            out.insert(key, lo);
        }
    }
    let lo_const = out.get(&(0, 0)).cloned().unwrap_or_else(BigRational::zero);
    if !lo_const.is_positive() {
        return Err(DeformSeriesError::InvalidTailMajorant(format!(
            "{label} constant lower bound is not strictly positive on polydisc"
        )));
    }
    Ok(out)
}

fn validate_polydisc_radii(s0: &BigRational, t0: &BigRational) -> Result<(), DeformSeriesError> {
    let half = BigRational::new(BigInt::one(), BigInt::from(2));
    if !within_bits(s0, MAX_CERT_BITS) || !within_bits(t0, MAX_CERT_BITS) {
        return Err(DeformSeriesError::InvalidRational);
    }
    if !s0.is_positive() || s0 >= &half || !t0.is_positive() || t0 >= &half {
        return Err(DeformSeriesError::InvalidTailMajorant(
            "polydisc radii s0, t0 must satisfy 0 < s0, t0 < 1/2".into(),
        ));
    }
    Ok(())
}

/// Verify a [`DeformedWzCert`] identically in `(n, k)` over `BivSeries`.
///
/// Checks:
/// 1. All six polynomials share `(max_s, max_t)` and obey degree/bit bounds.
/// 2. Domain positivity: `q_n`, `q_k`, and `cert_den` have uniform non-zero constant-term
///    sign for all integers `n >= n_start, k >= k_start`.
/// 3. Discrete shift compatibility on a `(deg_n + 1) x (deg_k + 1)` grid over `BivSeries`.
/// 4. Cleared WZ telescoping identity on a `(deg_n + 1) x (deg_k + 1)` grid over `BivSeries`.
/// 5. Explicit uniform geometric or Raabe tail majorant on `|s| <= s0, |t| <= t0`
///    (`0 < s0, t0 < 1/2`), proving analyticity on the polydisc and commutation of
///    `[s^a t^b]` with the infinite sum.
pub fn verify_deformed_wz(cert: &DeformedWzCert) -> Result<(), DeformSeriesError> {
    BivSeries::check_bounds(cert.max_s, cert.max_t)?;
    for poly in [
        &cert.p_n,
        &cert.q_n,
        &cert.p_k,
        &cert.q_k,
        &cert.cert_num,
        &cert.cert_den,
    ] {
        poly.validate()?;
        if poly.max_s != cert.max_s || poly.max_t != cert.max_t {
            return Err(DeformSeriesError::ShapeMismatch {
                lhs: (cert.max_s, cert.max_t),
                rhs: (poly.max_s, poly.max_t),
            });
        }
    }

    // 1. Domain positivity guard on all denominators for n >= n_start, k >= k_start.
    let q_n_sign = certify_uniform_const_sign(&cert.q_n, cert.n_start, cert.k_start, "q_n")?;
    let q_k_sign = certify_uniform_const_sign(&cert.q_k, cert.n_start, cert.k_start, "q_k")?;
    let cert_den_sign =
        certify_uniform_const_sign(&cert.cert_den, cert.n_start, cert.k_start, "cert_den")?;

    // 2. Exact hypergeometric compatibility on sufficient grid:
    // P_n(n, k) * P_k(n + 1, k) * Q_k(n, k) * Q_n(n, k + 1)
    //   == P_k(n, k) * P_n(n, k + 1) * Q_n(n, k) * Q_k(n + 1, k).
    let compat_deg_n = cert.p_n.deg_n() + cert.p_k.deg_n() + cert.q_k.deg_n() + cert.q_n.deg_n();
    let compat_deg_k = cert.p_n.deg_k() + cert.p_k.deg_k() + cert.q_k.deg_k() + cert.q_n.deg_k();
    if compat_deg_n > MAX_GRID_DEGREE || compat_deg_k > MAX_GRID_DEGREE {
        return Err(DeformSeriesError::InvalidPoly(format!(
            "compatibility grid degree ({compat_deg_n}, {compat_deg_k}) exceeds limit {MAX_GRID_DEGREE}"
        )));
    }
    let n0_i64 = i64::try_from(cert.n_start)
        .map_err(|_| DeformSeriesError::InvalidPoly("n_start overflows i64".into()))?;
    let k0_i64 = i64::try_from(cert.k_start)
        .map_err(|_| DeformSeriesError::InvalidPoly("k_start overflows i64".into()))?;

    for dn in 0..=compat_deg_n as i64 {
        let n = n0_i64 + dn;
        for dk in 0..=compat_deg_k as i64 {
            let k = k0_i64 + dk;
            let lhs = cert
                .p_n
                .eval(n, k)?
                .mul(&cert.p_k.eval(n + 1, k)?)?
                .mul(&cert.q_k.eval(n, k)?)?
                .mul(&cert.q_n.eval(n, k + 1)?)?;
            let rhs = cert
                .p_k
                .eval(n, k)?
                .mul(&cert.p_n.eval(n, k + 1)?)?
                .mul(&cert.q_n.eval(n, k)?)?
                .mul(&cert.q_k.eval(n + 1, k)?)?;
            if lhs != rhs {
                return Err(DeformSeriesError::CompatibilityIdentityFailed { n, k });
            }
        }
    }

    // 3. Exact cleared WZ telescoping identity on sufficient grid:
    // (P_n(n, k) - Q_n(n, k)) * Q_k(n, k) * B(n, k + 1) * B(n, k)
    //   == Q_n(n, k) * (P_k(n, k) * A(n, k + 1) * B(n, k) - Q_k(n, k) * A(n, k) * B(n, k + 1)).
    let wz_deg_n =
        (cert.p_n.deg_n().max(cert.q_n.deg_n()) + cert.q_k.deg_n() + 2 * cert.cert_den.deg_n())
            .max(
                cert.q_n.deg_n()
                    + cert.p_k.deg_n().max(cert.q_k.deg_n())
                    + cert.cert_num.deg_n()
                    + cert.cert_den.deg_n(),
            );
    let wz_deg_k =
        (cert.p_n.deg_k().max(cert.q_n.deg_k()) + cert.q_k.deg_k() + 2 * cert.cert_den.deg_k())
            .max(
                cert.q_n.deg_k()
                    + cert.p_k.deg_k().max(cert.q_k.deg_k())
                    + cert.cert_num.deg_k()
                    + cert.cert_den.deg_k(),
            );
    if wz_deg_n > MAX_GRID_DEGREE || wz_deg_k > MAX_GRID_DEGREE {
        return Err(DeformSeriesError::InvalidPoly(format!(
            "WZ grid degree ({wz_deg_n}, {wz_deg_k}) exceeds limit {MAX_GRID_DEGREE}"
        )));
    }

    for dn in 0..=wz_deg_n as i64 {
        let n = n0_i64 + dn;
        for dk in 0..=wz_deg_k as i64 {
            let k = k0_i64 + dk;
            let pn = cert.p_n.eval(n, k)?;
            let qn = cert.q_n.eval(n, k)?;
            let pk = cert.p_k.eval(n, k)?;
            let qk = cert.q_k.eval(n, k)?;
            let a_cur = cert.cert_num.eval(n, k)?;
            let a_nxt = cert.cert_num.eval(n, k + 1)?;
            let b_cur = cert.cert_den.eval(n, k)?;
            let b_nxt = cert.cert_den.eval(n, k + 1)?;

            let lhs = pn.sub(&qn)?.mul(&qk)?.mul(&b_nxt)?.mul(&b_cur)?;
            let rhs_inner = pk
                .mul(&a_nxt)?
                .mul(&b_cur)?
                .sub(&qk.mul(&a_cur)?.mul(&b_nxt)?)?;
            let rhs = qn.mul(&rhs_inner)?;
            if lhs != rhs {
                return Err(DeformSeriesError::TelescopingIdentityFailed { n, k });
            }
        }
    }

    // 4. Required uniform geometric or Raabe tail majorant on |s| <= s0, |t| <= t0.
    let Some(majorant) = &cert.tail_majorant else {
        return Err(DeformSeriesError::InvalidTailMajorant(
            "missing required uniform tail majorant".into(),
        ));
    };

    // Certify cert_den is strictly non-vanishing on the entire polydisc |s| <= s0, |t| <= t0.
    let (maj_s0, maj_t0) = majorant.polydisc();
    validate_polydisc_radii(maj_s0, maj_t0)?;
    let _ = lower_bound_poly(
        &cert.cert_den,
        cert.n_start,
        cert.k_start,
        maj_s0,
        maj_t0,
        cert_den_sign,
        "cert_den",
    )?;

    match majorant {
        TailMajorant::Geometric {
            axis,
            s0,
            t0,
            ratio,
            start_index,
        } => {
            validate_polydisc_radii(s0, t0)?;
            if !within_bits(ratio, MAX_CERT_BITS)
                || !ratio.is_positive()
                || ratio >= &BigRational::one()
            {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "geometric contraction ratio must satisfy 0 < ratio < 1".into(),
                ));
            }
            let (p_axis, q_axis, q_sign, tail_n0, tail_k0, label) = match axis {
                TailAxis::N => {
                    if *start_index < cert.n_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= n_start".into(),
                        ));
                    }
                    (
                        &cert.p_n,
                        &cert.q_n,
                        q_n_sign,
                        *start_index,
                        cert.k_start,
                        "q_n",
                    )
                }
                TailAxis::K => {
                    if *start_index < cert.k_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= k_start".into(),
                        ));
                    }
                    (
                        &cert.p_k,
                        &cert.q_k,
                        q_k_sign,
                        cert.n_start,
                        *start_index,
                        "q_k",
                    )
                }
            };
            // Ensure denominator is non-vanishing on the entire polydisc from (n_start, k_start).
            let _ = lower_bound_poly(q_axis, cert.n_start, cert.k_start, s0, t0, q_sign, label)?;
            let q_lo = lower_bound_poly(q_axis, tail_n0, tail_k0, s0, t0, q_sign, label)?;
            let p_up = upper_bound_poly(p_axis, tail_n0, tail_k0, s0, t0)?;

            // Certify ratio * Q^lo(n, k) - P^up(n, k) has all non-negative coefficients.
            let mut margin = ScalarNkPoly::new();
            scalar_add_scaled(&mut margin, &q_lo, ratio);
            scalar_add_scaled(&mut margin, &p_up, &rat_int(-1));
            for ((dn, dk), val) in &margin {
                if val.is_negative() {
                    return Err(DeformSeriesError::InvalidTailMajorant(format!(
                        "geometric majorant fails at monomial n^{dn} k^{dk}"
                    )));
                }
            }
        }
        TailMajorant::Raabe {
            axis,
            s0,
            t0,
            alpha,
            shift,
            start_index,
        } => {
            validate_polydisc_radii(s0, t0)?;
            if !within_bits(alpha, MAX_CERT_BITS) || alpha <= &BigRational::one() {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "Raabe exponent alpha must satisfy alpha > 1".into(),
                ));
            }
            if *shift == 0 {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "Raabe shift must be >= 1".into(),
                ));
            }
            let (p_axis, q_axis, q_sign, tail_n0, tail_k0, label) = match axis {
                TailAxis::N => {
                    if *start_index < cert.n_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= n_start".into(),
                        ));
                    }
                    (
                        &cert.p_n,
                        &cert.q_n,
                        q_n_sign,
                        *start_index,
                        cert.k_start,
                        "q_n",
                    )
                }
                TailAxis::K => {
                    if *start_index < cert.k_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= k_start".into(),
                        ));
                    }
                    (
                        &cert.p_k,
                        &cert.q_k,
                        q_k_sign,
                        cert.n_start,
                        *start_index,
                        "q_k",
                    )
                }
            };
            let base_shift = rat_int((*start_index + *shift) as i64);
            let shifted_minus_alpha = &base_shift - alpha;
            if shifted_minus_alpha.is_negative() {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "start_index + shift must be >= alpha for Raabe bound".into(),
                ));
            }

            // Ensure denominator is non-vanishing on the entire polydisc from (n_start, k_start).
            let _ = lower_bound_poly(q_axis, cert.n_start, cert.k_start, s0, t0, q_sign, label)?;
            let q_lo = lower_bound_poly(q_axis, tail_n0, tail_k0, s0, t0, q_sign, label)?;
            let p_up = upper_bound_poly(p_axis, tail_n0, tail_k0, s0, t0)?;

            // Certify (m + start_index + shift - alpha) * Q^lo - (m + start_index + shift) * P^up >= 0
            // coefficient by coefficient for all shifted m >= 0.
            let lhs = scalar_mul_linear_axis(&q_lo, *axis, &shifted_minus_alpha);
            let rhs = scalar_mul_linear_axis(&p_up, *axis, &base_shift);
            let mut margin = lhs;
            scalar_add_scaled(&mut margin, &rhs, &rat_int(-1));
            for ((dn, dk), val) in &margin {
                if val.is_negative() {
                    return Err(DeformSeriesError::InvalidTailMajorant(format!(
                        "Raabe majorant fails at monomial n^{dn} k^{dk}"
                    )));
                }
            }
        }
    }

    Ok(())
}

/// One rising-factorial factor `((base + coeff_s * s + coeff_t * t)_{stride * m + offset})^power`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RisingFactorSpec {
    pub base: BigRational,
    pub coeff_s: BigRational,
    pub coeff_t: BigRational,
    pub stride: usize,
    pub offset: usize,
    pub power: i8,
}

impl RisingFactorSpec {
    fn validate(&self) -> Result<(), DeformSeriesError> {
        if !within_bits(&self.base, MAX_CERT_BITS)
            || !within_bits(&self.coeff_s, MAX_CERT_BITS)
            || !within_bits(&self.coeff_t, MAX_CERT_BITS)
        {
            return Err(DeformSeriesError::InvalidRational);
        }
        if !self.base.is_positive() {
            return Err(DeformSeriesError::HarmonicGoalMismatch(
                "rising-factorial base must be strictly positive".into(),
            ));
        }
        if self.stride > 4 || self.offset > 8 {
            return Err(DeformSeriesError::HarmonicGoalMismatch(
                "rising-factorial stride must be <= 4 and offset <= 8".into(),
            ));
        }
        if self.power == 0 || self.power.unsigned_abs() > 4 {
            return Err(DeformSeriesError::HarmonicGoalMismatch(
                "rising-factorial power must be non-zero with |power| <= 4".into(),
            ));
        }
        Ok(())
    }

    /// Evaluate the normalized rising-factorial ratio
    /// `((base + coeff_s * s + coeff_t * t)_L / (base)_L)^power` at `L = stride * m + offset`.
    pub fn eval_normalized(
        &self,
        max_s: usize,
        max_t: usize,
        m: usize,
    ) -> Result<BivSeries, DeformSeriesError> {
        self.validate()?;
        let len = self.stride * m + self.offset;
        let num = BivSeries::rising_factorial(
            max_s,
            max_t,
            self.base.clone(),
            self.coeff_s.clone(),
            self.coeff_t.clone(),
            len,
        )?;
        let den = BivSeries::rising_factorial(
            max_s,
            max_t,
            self.base.clone(),
            BigRational::zero(),
            BigRational::zero(),
            len,
        )?;
        let ratio = num.div(&den)?;
        let p = u32::from(self.power.unsigned_abs());
        if self.power > 0 {
            ratio.pow(p)
        } else {
            ratio.inv()?.pow(p)
        }
    }

    /// Evaluate the unnormalized rising factorial `((base + coeff_s * s + coeff_t * t)_L)^power`
    /// at `L = stride * m + offset`.
    pub fn eval_raw(
        &self,
        max_s: usize,
        max_t: usize,
        m: usize,
    ) -> Result<BivSeries, DeformSeriesError> {
        self.validate()?;
        let len = self.stride * m + self.offset;
        let rf = BivSeries::rising_factorial(
            max_s,
            max_t,
            self.base.clone(),
            self.coeff_s.clone(),
            self.coeff_t.clone(),
            len,
        )?;
        let p = u32::from(self.power.unsigned_abs());
        if self.power > 0 {
            rf.pow(p)
        } else {
            rf.inv()?.pow(p)
        }
    }
}

/// Symbolic shifted generalized harmonic number
/// `H_{stride * m + offset}^{(order)}(base) = sum_{j = 0}^{stride * m + offset - 1} 1 / (base + j)^order`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HarmonicSymbol {
    pub base: BigRational,
    pub stride: usize,
    pub offset: usize,
    pub order: usize,
}

impl HarmonicSymbol {
    /// Evaluate `H_{stride * m + offset}^{(order)}(base)` exactly at integer `m >= 0`.
    pub fn eval_at(&self, m: usize) -> Result<BigRational, DeformSeriesError> {
        if !self.base.is_positive() || self.order == 0 || self.order > 8 {
            return Err(DeformSeriesError::HarmonicGoalMismatch(
                "invalid HarmonicSymbol parameters".into(),
            ));
        }
        let len = self.stride * m + self.offset;
        let mut sum = BigRational::zero();
        for j in 0..len {
            let term = (&self.base + rat_int(j as i64))
                .recip()
                .pow(self.order as i32);
            sum += term;
        }
        Ok(sum)
    }
}

/// One monomial `coeff * prod_i symbol_i^(exp_i)` in a [`HarmonicPoly`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HarmonicPolyTerm {
    pub factors: Vec<(HarmonicSymbol, usize)>,
    pub coeff: BigRational,
}

/// Exact polynomial in shifted generalized harmonic numbers over `Q`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HarmonicPoly {
    pub terms: Vec<HarmonicPolyTerm>,
}

type HarmonicMonomial = Vec<(HarmonicSymbol, usize)>;
type HarmonicPolyMap = BTreeMap<HarmonicMonomial, BigRational>;

fn canonical_monomial(factors: &[(HarmonicSymbol, usize)]) -> HarmonicMonomial {
    let mut map: BTreeMap<HarmonicSymbol, usize> = BTreeMap::new();
    for (sym, exp) in factors {
        if *exp > 0 {
            *map.entry(sym.clone()).or_insert(0) += *exp;
        }
    }
    map.into_iter().collect()
}

fn mul_monomials(a: &HarmonicMonomial, b: &HarmonicMonomial) -> HarmonicMonomial {
    let mut map: BTreeMap<HarmonicSymbol, usize> = BTreeMap::new();
    for (sym, exp) in a.iter().chain(b.iter()) {
        if *exp > 0 {
            *map.entry(sym.clone()).or_insert(0) += *exp;
        }
    }
    map.into_iter().collect()
}

fn poly_map_add(acc: &mut HarmonicPolyMap, rhs: &HarmonicPolyMap) {
    for (mon, c) in rhs {
        if c.is_zero() {
            continue;
        }
        let entry = acc.entry(mon.clone()).or_insert_with(BigRational::zero);
        *entry += c;
        if entry.is_zero() {
            acc.remove(mon);
        }
    }
}

fn poly_map_mul(lhs: &HarmonicPolyMap, rhs: &HarmonicPolyMap) -> HarmonicPolyMap {
    let mut out = HarmonicPolyMap::new();
    for (m1, c1) in lhs {
        if c1.is_zero() {
            continue;
        }
        for (m2, c2) in rhs {
            if c2.is_zero() {
                continue;
            }
            let mon = mul_monomials(m1, m2);
            let entry = out.entry(mon.clone()).or_insert_with(BigRational::zero);
            *entry += c1 * c2;
            if entry.is_zero() {
                out.remove(&mon);
            }
        }
    }
    out
}

fn poly_map_scale(map: &HarmonicPolyMap, factor: &BigRational) -> HarmonicPolyMap {
    if factor.is_zero() {
        return HarmonicPolyMap::new();
    }
    let mut out = HarmonicPolyMap::new();
    for (m, c) in map {
        let v = c * factor;
        if !v.is_zero() {
            out.insert(m.clone(), v);
        }
    }
    out
}

fn harmonic_poly_from_map(map: HarmonicPolyMap) -> HarmonicPoly {
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(factors, coeff)| HarmonicPolyTerm { factors, coeff })
        .collect();
    HarmonicPoly { terms }
}

impl HarmonicPoly {
    /// Return the canonical sorted form with merged monomials and zero terms removed.
    pub fn canonicalize(&self) -> Result<Self, DeformSeriesError> {
        let mut map = HarmonicPolyMap::new();
        for term in &self.terms {
            if !within_bits(&term.coeff, MAX_CERT_BITS) {
                return Err(DeformSeriesError::InvalidRational);
            }
            if term.coeff.is_zero() {
                continue;
            }
            let mon = canonical_monomial(&term.factors);
            let entry = map.entry(mon.clone()).or_insert_with(BigRational::zero);
            *entry += &term.coeff;
            if entry.is_zero() {
                map.remove(&mon);
            }
        }
        Ok(harmonic_poly_from_map(map))
    }

    /// Evaluate the symbolic harmonic polynomial at exact integer `m >= 0`.
    pub fn eval_at(&self, m: usize) -> Result<BigRational, DeformSeriesError> {
        let mut total = BigRational::zero();
        for term in &self.terms {
            let mut val = term.coeff.clone();
            for (sym, exp) in &term.factors {
                val *= sym.eval_at(m)?.pow(*exp as i32);
            }
            total += val;
        }
        Ok(total)
    }
}

/// Extract the exact symbolic harmonic polynomial at `[s^extract_s t^extract_t]` of the
/// normalized rising-factorial product:
///
/// `prod_i ((base_i + coeff_s_i * s + coeff_t_i * t)_{stride_i * m + offset_i} / (base_i)_{stride_i * m + offset_i})^{power_i}`.
///
/// Uses the exact formal identity
/// `log((a + u)_L / (a)_L) = sum_{q >= 1} ((-1)^(q - 1) / q) * u^q * H_L^(q)(a)`
/// followed by the finite truncated exponential `sum_{r = 0}^{max_s + max_t} L^r / r!`,
/// proving the extracted formula identically for every integer `m >= 0`.
pub fn extract_harmonic_poly(
    max_s: usize,
    max_t: usize,
    factors: &[RisingFactorSpec],
    extract_s: usize,
    extract_t: usize,
) -> Result<HarmonicPoly, DeformSeriesError> {
    BivSeries::check_bounds(max_s, max_t)?;
    if extract_s > max_s || extract_t > max_t {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "extraction order exceeds series truncation bounds".into(),
        ));
    }
    if factors.is_empty() || factors.len() > MAX_RISING_FACTORS {
        return Err(DeformSeriesError::HarmonicGoalMismatch(format!(
            "rising_factors count {} must be in 1..={MAX_RISING_FACTORS}",
            factors.len()
        )));
    }
    for f in factors {
        f.validate()?;
    }

    let max_total = max_s + max_t;
    // Formal logarithm grid `log_grid[a][b]` holds a HarmonicPolyMap for s^a * t^b.
    let mut log_grid: Vec<Vec<HarmonicPolyMap>> =
        vec![vec![HarmonicPolyMap::new(); max_t + 1]; max_s + 1];

    for f in factors {
        let p_rat = rat_int(i64::from(f.power));
        for q in 1..=max_total {
            let sign = if q % 2 == 1 {
                BigRational::one()
            } else {
                rat_int(-1)
            };
            let sym = HarmonicSymbol {
                base: f.base.clone(),
                stride: f.stride,
                offset: f.offset,
                order: q,
            };
            let base_coeff = &p_rat * sign / rat_int(q as i64);
            // Expand (coeff_s * s + coeff_t * t)^q = sum_{a=0..=q} C(q, a) coeff_s^a coeff_t^(q-a) s^a t^(q-a).
            for (a, log_row) in log_grid.iter_mut().enumerate().take(q + 1) {
                let b = q - a;
                if b > max_t {
                    continue;
                }
                let binom = BigRational::from_integer(binomial_usize(q, a));
                let c = &base_coeff * binom * f.coeff_s.pow(a as i32) * f.coeff_t.pow(b as i32);
                if c.is_zero() {
                    continue;
                }
                let mut term_map = HarmonicPolyMap::new();
                term_map.insert(vec![(sym.clone(), 1)], c);
                poly_map_add(&mut log_row[b], &term_map);
            }
        }
    }

    // Truncated exponential exp(L) = sum_{r = 0}^{max_total} L^r / r!.
    let mut exp_grid: Vec<Vec<HarmonicPolyMap>> =
        vec![vec![HarmonicPolyMap::new(); max_t + 1]; max_s + 1];
    exp_grid[0][0].insert(Vec::new(), BigRational::one());

    let mut pow_grid = exp_grid.clone();
    let mut fact = BigInt::one();
    for r in 1..=max_total {
        fact *= BigInt::from(r);
        let mut next_pow: Vec<Vec<HarmonicPolyMap>> =
            vec![vec![HarmonicPolyMap::new(); max_t + 1]; max_s + 1];
        for a in 0..=max_s {
            for b in 0..=max_t {
                for i in 0..=a {
                    for j in 0..=b {
                        if !pow_grid[i][j].is_empty() && !log_grid[a - i][b - j].is_empty() {
                            let prod = poly_map_mul(&pow_grid[i][j], &log_grid[a - i][b - j]);
                            poly_map_add(&mut next_pow[a][b], &prod);
                        }
                    }
                }
            }
        }
        let inv_fact = BigRational::new(BigInt::one(), fact.clone());
        for a in 0..=max_s {
            for b in 0..=max_t {
                if !next_pow[a][b].is_empty() {
                    let scaled = poly_map_scale(&next_pow[a][b], &inv_fact);
                    poly_map_add(&mut exp_grid[a][b], &scaled);
                }
            }
        }
        pow_grid = next_pow;
    }

    Ok(harmonic_poly_from_map(
        exp_grid[extract_s][extract_t].clone(),
    ))
}

/// How [`DeformedHarmonicGoal::boundary_series`] binds to its [`DeformedWzCert`].
///
/// Only [`Self::TelescopingNegativeInitialG`] certifies the value of an infinite sum
/// (under verified uniform decay and vanishing terminal boundary `lim_{k -> inf} G(n_start, k) = 0`).
/// [`Self::InitialSummandF`] and [`Self::InitialCertG`] certify formal initial values at
/// `(n_start, k_start)` only.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoundaryBinding {
    /// 1D telescoping along `TailAxis::K`: requires `goal.axis == TailAxis::K`,
    /// `p_n == 2 * q_n`, verified terminal decay `lim_{k -> inf} G(n_start, k; s, t) = 0`
    /// uniformly on the certified polydisc, and
    /// `boundary_series == -R(n_start, k_start) * U(n_start, k_start)`.
    /// Certifies the infinite sum `sum_{k >= k_start} U(n_start, k; s, t) == boundary_series`
    /// on the certified polydisc.
    TelescopingNegativeInitialG,
    /// Formal initial summand binding at `(n_start, k_start)`: verifies
    /// `boundary_series == U(n_start, k_start)` only (does not certify an infinite-sum value).
    InitialSummandF,
    /// Formal initial certificate binding at `(n_start, k_start)`: verifies
    /// `boundary_series == R(n_start, k_start) * U(n_start, k_start)` only (does not certify
    /// an infinite-sum value).
    InitialCertG,
}

/// Goal extracting an exact harmonic-weighted identity at `[s^extract_s t^extract_t]`
/// from a verified [`DeformedWzCert`] and a rising-factorial summand template.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeformedHarmonicGoal {
    pub extract_s: usize,
    pub extract_t: usize,
    pub axis: TailAxis,
    pub rising_factors: Vec<RisingFactorSpec>,
    /// Extra rational numerator factor in `(n, k)` over `BivSeries`.
    pub extra_num: NkBivPoly,
    /// Extra rational denominator factor in `(n, k)` over `BivSeries`.
    pub extra_den: NkBivPoly,
    /// Claimed symbolic harmonic polynomial at `[s^extract_s t^extract_t]` of the
    /// normalized rising-factorial product.
    pub expected_harmonic_poly: HarmonicPoly,
    /// How `boundary_series` is computed from the certificate at `(n_start, k_start)`.
    pub boundary_binding: BoundaryBinding,
    /// Exact deformed boundary series in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
    pub boundary_series: BivSeries,
    /// Claimed extracted rational value `[s^extract_s t^extract_t] boundary_series`.
    pub expected_boundary_coeff: BigRational,
}

/// Verify a [`DeformedHarmonicGoal`] against a [`DeformedWzCert`].
///
/// Replays [`verify_deformed_wz`], checks axis alignment (`goal.axis == tail_majorant.axis`),
/// enforces uniform non-zero constant-term sign and polydisc non-vanishing bounds on all
/// denominators (`cert_den`, `extra_den`, and negative-power rising-factorial factors),
/// proves that the rising-factorial template plus `extra_num / extra_den` obeys the exact
/// `(p_axis, q_axis)` shift ratio of `cert` for all integers `m >= m_start`, verifies the
/// exact symbolic harmonic polynomial at `[s^extract_s t^extract_t]` (with independent
/// rational cross-checks at `m = 0, 1, 2`), and checks `boundary_series` and
/// `expected_boundary_coeff`.
///
/// For [`BoundaryBinding::TelescopingNegativeInitialG`], restricts `goal.axis` to
/// [`TailAxis::K`] and certifies uniform vanishing of the terminal boundary
/// `lim_{k -> inf} G(n_start, k; s, t) = 0` on the polydisc `|s| <= s0, |t| <= t0`.
/// For [`BoundaryBinding::InitialSummandF`] and [`BoundaryBinding::InitialCertG`], checks
/// the formal initial value at `(n_start, k_start)` only.
pub fn verify_deformed_harmonic_goal(
    cert: &DeformedWzCert,
    goal: &DeformedHarmonicGoal,
) -> Result<(), DeformSeriesError> {
    verify_deformed_wz(cert)?;

    let Some(majorant) = &cert.tail_majorant else {
        return Err(DeformSeriesError::InvalidTailMajorant(
            "missing required uniform tail majorant".into(),
        ));
    };
    if goal.axis != majorant.axis() {
        return Err(DeformSeriesError::HarmonicGoalMismatch(format!(
            "goal axis {:?} does not match tail_majorant axis {:?}",
            goal.axis,
            majorant.axis()
        )));
    }
    let (s0, t0) = majorant.polydisc();

    if goal.extract_s > cert.max_s || goal.extract_t > cert.max_t {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "extraction order exceeds certificate series bounds".into(),
        ));
    }
    goal.extra_num.validate()?;
    goal.extra_den.validate()?;
    goal.boundary_series.validate()?;
    if goal.extra_num.max_s != cert.max_s
        || goal.extra_num.max_t != cert.max_t
        || goal.extra_den.max_s != cert.max_s
        || goal.extra_den.max_t != cert.max_t
        || goal.boundary_series.max_s != cert.max_s
        || goal.boundary_series.max_t != cert.max_t
    {
        return Err(DeformSeriesError::ShapeMismatch {
            lhs: (cert.max_s, cert.max_t),
            rhs: (goal.boundary_series.max_s, goal.boundary_series.max_t),
        });
    }
    if !within_bits(&goal.expected_boundary_coeff, MAX_CERT_BITS) {
        return Err(DeformSeriesError::InvalidRational);
    }

    // Require uniform non-zero constant-term sign and polydisc lower bound for extra_den and cert_den.
    let extra_den_sign =
        certify_uniform_const_sign(&goal.extra_den, cert.n_start, cert.k_start, "extra_den")?;
    let _ = lower_bound_poly(
        &goal.extra_den,
        cert.n_start,
        cert.k_start,
        s0,
        t0,
        extra_den_sign,
        "extra_den",
    )?;
    let cert_den_sign =
        certify_uniform_const_sign(&cert.cert_den, cert.n_start, cert.k_start, "cert_den")?;
    let cert_den_lo = lower_bound_poly(
        &cert.cert_den,
        cert.n_start,
        cert.k_start,
        s0,
        t0,
        cert_den_sign,
        "cert_den",
    )?;

    // Require every denominator rising-factorial factor to remain strictly non-vanishing on the polydisc.
    for f in &goal.rising_factors {
        f.validate()?;
        if f.power < 0 {
            let min_mag = &f.base - f.coeff_s.abs() * s0 - f.coeff_t.abs() * t0;
            if !min_mag.is_positive() {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "denominator rising-factorial factor may vanish on certified polydisc".into(),
                ));
            }
        }
    }

    // 1. Verify symbolic harmonic expansion of rising_factors at (extract_s, extract_t).
    let actual_poly = extract_harmonic_poly(
        cert.max_s,
        cert.max_t,
        &goal.rising_factors,
        goal.extract_s,
        goal.extract_t,
    )?;
    let expected_canon = goal.expected_harmonic_poly.canonicalize()?;
    if actual_poly != expected_canon {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "symbolic harmonic polynomial does not match rising-factorial extraction".into(),
        ));
    }

    // Cross-check symbolic harmonic polynomial against direct BivSeries rising factorials at m = 0, 1, 2.
    for m in 0..=2usize {
        let mut direct = BivSeries::one(cert.max_s, cert.max_t)?;
        for f in &goal.rising_factors {
            let factor_series = f.eval_normalized(cert.max_s, cert.max_t, m)?;
            direct = direct.mul(&factor_series)?;
        }
        let Some(direct_coeff) = direct.coeff(goal.extract_s, goal.extract_t) else {
            return Err(DeformSeriesError::HarmonicGoalMismatch(
                "failed to read direct coefficient".into(),
            ));
        };
        let sym_val = actual_poly.eval_at(m)?;
        if direct_coeff != &sym_val {
            return Err(DeformSeriesError::HarmonicGoalMismatch(format!(
                "direct rising-factorial cross-check disagreed at m = {m}"
            )));
        }
    }

    // 2. Prove shift-ratio match between template U(m) and cert's (p_axis, q_axis) identically in m.
    let mut rf_num_deg = 0usize;
    let mut rf_den_deg = 0usize;
    for f in &goal.rising_factors {
        let contribution = f.stride * usize::from(f.power.unsigned_abs());
        if f.power > 0 {
            rf_num_deg += contribution;
        } else {
            rf_den_deg += contribution;
        }
    }
    let (p_axis, q_axis, axis_deg_p, axis_deg_q, extra_deg_num, extra_deg_den, m_start) =
        match goal.axis {
            TailAxis::N => (
                &cert.p_n,
                &cert.q_n,
                cert.p_n.deg_n(),
                cert.q_n.deg_n(),
                goal.extra_num.deg_n(),
                goal.extra_den.deg_n(),
                cert.n_start,
            ),
            TailAxis::K => (
                &cert.p_k,
                &cert.q_k,
                cert.p_k.deg_k(),
                cert.q_k.deg_k(),
                goal.extra_num.deg_k(),
                goal.extra_den.deg_k(),
                cert.k_start,
            ),
        };
    let check_deg = (rf_num_deg + extra_deg_num + extra_deg_den + axis_deg_q)
        .max(rf_den_deg + extra_deg_num + extra_deg_den + axis_deg_p);
    if check_deg > MAX_GRID_DEGREE {
        return Err(DeformSeriesError::HarmonicGoalMismatch(format!(
            "template shift-ratio degree {check_deg} exceeds limit {MAX_GRID_DEGREE}"
        )));
    }

    let n0_i64 = i64::try_from(cert.n_start)
        .map_err(|_| DeformSeriesError::InvalidPoly("n_start overflows i64".into()))?;
    let k0_i64 = i64::try_from(cert.k_start)
        .map_err(|_| DeformSeriesError::InvalidPoly("k_start overflows i64".into()))?;

    for step in 0..=check_deg {
        let m = m_start + step;
        let (n_cur, k_cur, n_nxt, k_nxt) = match goal.axis {
            TailAxis::N => (m as i64, k0_i64, (m + 1) as i64, k0_i64),
            TailAxis::K => (n0_i64, m as i64, n0_i64, (m + 1) as i64),
        };
        let mut rf_num = BivSeries::one(cert.max_s, cert.max_t)?;
        let mut rf_den = BivSeries::one(cert.max_s, cert.max_t)?;
        for f in &goal.rising_factors {
            let mut step_prod = BivSeries::one(cert.max_s, cert.max_t)?;
            for j in 0..f.stride {
                let shift_val = &f.base + rat_int((f.stride * m + f.offset + j) as i64);
                let lin = BivSeries::shift_factor(
                    cert.max_s,
                    cert.max_t,
                    shift_val,
                    f.coeff_s.clone(),
                    f.coeff_t.clone(),
                )?;
                step_prod = step_prod.mul(&lin)?;
            }
            let p_pow = step_prod.pow(u32::from(f.power.unsigned_abs()))?;
            if f.power > 0 {
                rf_num = rf_num.mul(&p_pow)?;
            } else {
                rf_den = rf_den.mul(&p_pow)?;
            }
        }
        // Cleared shift identity:
        // rf_num * extra_num(m + 1) * extra_den(m) * q_axis(m)
        //   == rf_den * extra_num(m) * extra_den(m + 1) * p_axis(m).
        let lhs = rf_num
            .mul(&goal.extra_num.eval(n_nxt, k_nxt)?)?
            .mul(&goal.extra_den.eval(n_cur, k_cur)?)?
            .mul(&q_axis.eval(n_cur, k_cur)?)?;
        let rhs = rf_den
            .mul(&goal.extra_num.eval(n_cur, k_cur)?)?
            .mul(&goal.extra_den.eval(n_nxt, k_nxt)?)?
            .mul(&p_axis.eval(n_cur, k_cur)?)?;
        if lhs != rhs {
            return Err(DeformSeriesError::HarmonicGoalMismatch(format!(
                "rising-factorial shift ratio disagrees with certificate at m = {m}"
            )));
        }
    }

    // 3. Recompute U(n_start, k_start) and verify boundary_series binding.
    let mut u_init = goal
        .extra_num
        .eval(n0_i64, k0_i64)?
        .div(&goal.extra_den.eval(n0_i64, k0_i64)?)?;
    for f in &goal.rising_factors {
        let rf0 = f.eval_raw(cert.max_s, cert.max_t, m_start)?;
        u_init = u_init.mul(&rf0)?;
    }

    let expected_boundary = match goal.boundary_binding {
        BoundaryBinding::TelescopingNegativeInitialG => {
            // Restrict telescoping boundary evaluation to TailAxis::K where G(n, k + 1) - G(n, k) = F(n, k).
            if goal.axis != TailAxis::K {
                return Err(DeformSeriesError::HarmonicGoalMismatch(
                    "TelescopingNegativeInitialG is restricted to TailAxis::K".into(),
                ));
            }
            // Confirm 1D telescoping along k by checking P_n == 2 * Q_n identically.
            let dn_max = cert.p_n.deg_n().max(cert.q_n.deg_n());
            let dk_max = cert.p_n.deg_k().max(cert.q_n.deg_k());
            let two = rat_int(2);
            for dn in 0..=dn_max as i64 {
                for dk in 0..=dk_max as i64 {
                    let lhs = cert.p_n.eval(n0_i64 + dn, k0_i64 + dk)?;
                    let rhs = cert.q_n.eval(n0_i64 + dn, k0_i64 + dk)?.scale(&two)?;
                    if lhs != rhs {
                        return Err(DeformSeriesError::HarmonicGoalMismatch(
                            "TelescopingNegativeInitialG requires P_n == 2 * Q_n".into(),
                        ));
                    }
                }
            }
            // Certify uniform terminal boundary decay: lim_{k -> inf} G(n_start, k; s, t) = 0
            // on the closed polydisc |s| <= s0, |t| <= t0.
            // - For Geometric { ratio < 1 }: |cert_num / cert_den| grows at most polynomially
            //   while |F| <= C * ratio^k decays exponentially (cert_den_lo(0, k') >= c_0 > 0).
            // - For Raabe { alpha > 1 }: |F(n_start, k)| = O(k^(-alpha)), while at n = n_start
            //   (dn == 0), |cert_num| <= C_num * k^(d_num) and |cert_den| >= c_den * k^(d_den)
            //   uniformly on the polydisc, so |G(n_start, k)| = O(k^(d_num - d_den - alpha)).
            //   Requiring alpha + (d_den - d_num) > 0 certifies lim_{k -> inf} G(n_start, k) = 0.
            match majorant {
                TailMajorant::Geometric { .. } => {
                    // Exponential decay dominates polynomial cert_num / cert_den because
                    // cert_den_lo is strictly positive on the entire polydisc.
                }
                TailMajorant::Raabe { alpha, .. } => {
                    let cert_num_up =
                        upper_bound_poly(&cert.cert_num, cert.n_start, cert.k_start, s0, t0)?;
                    let num_deg_k = cert_num_up
                        .iter()
                        .filter(|&(&(dn, _), val)| dn == 0 && val.is_positive())
                        .map(|(&(_, dk), _)| dk)
                        .max();
                    if let Some(d_num) = num_deg_k {
                        let d_den = cert_den_lo
                            .iter()
                            .filter(|&(&(dn, _), val)| dn == 0 && val.is_positive())
                            .map(|(&(_, dk), _)| dk)
                            .max()
                            .unwrap_or(0);
                        let decay_exp = alpha + rat_int(d_den as i64 - d_num as i64);
                        if !decay_exp.is_positive() {
                            return Err(DeformSeriesError::InvalidTailMajorant(format!(
                                "terminal boundary G(n_start, k) does not decay: alpha + deg_k(cert_den) - deg_k(cert_num) = {decay_exp} <= 0"
                            )));
                        }
                    }
                }
            }
            let r_init = cert
                .cert_num
                .eval(n0_i64, k0_i64)?
                .div(&cert.cert_den.eval(n0_i64, k0_i64)?)?;
            r_init.mul(&u_init)?.neg()?
        }
        BoundaryBinding::InitialSummandF => u_init,
        BoundaryBinding::InitialCertG => {
            let r_init = cert
                .cert_num
                .eval(n0_i64, k0_i64)?
                .div(&cert.cert_den.eval(n0_i64, k0_i64)?)?;
            r_init.mul(&u_init)?
        }
    };

    if goal.boundary_series != expected_boundary {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "boundary_series does not match certificate boundary evaluation".into(),
        ));
    }

    let Some(actual_coeff) = goal.boundary_series.coeff(goal.extract_s, goal.extract_t) else {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "missing extracted boundary coefficient".into(),
        ));
    };
    if actual_coeff != &goal.expected_boundary_coeff {
        return Err(DeformSeriesError::HarmonicGoalMismatch(
            "expected_boundary_coeff disagrees with boundary_series".into(),
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn poly_const(max_s: usize, max_t: usize, c: i64) -> Result<NkBivPoly, DeformSeriesError> {
        NkBivPoly::from_series(BivSeries::constant(max_s, max_t, rat(c, 1))?)
    }

    fn poly_mul_nk(a: &NkBivPoly, b: &NkBivPoly) -> Result<NkBivPoly, DeformSeriesError> {
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        for ta in &a.terms {
            for tb in &b.terms {
                let key = (ta.deg_n + tb.deg_n, ta.deg_k + tb.deg_k);
                let prod = ta.coeff.mul(&tb.coeff)?;
                match map.get_mut(&key) {
                    Some(cur) => *cur = cur.add(&prod)?,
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

    fn linear_nk(
        max_s: usize,
        max_t: usize,
        cn: i64,
        ck: i64,
        base: i64,
        cs: i64,
        ct: i64,
    ) -> Result<NkBivPoly, DeformSeriesError> {
        let mut terms = Vec::new();
        if cn != 0 {
            terms.push(NkTerm {
                deg_n: 1,
                deg_k: 0,
                coeff: BivSeries::constant(max_s, max_t, rat(cn, 1))?,
            });
        }
        if ck != 0 {
            terms.push(NkTerm {
                deg_n: 0,
                deg_k: 1,
                coeff: BivSeries::constant(max_s, max_t, rat(ck, 1))?,
            });
        }
        let c_series = BivSeries::shift_factor(max_s, max_t, rat(base, 1), rat(cs, 1), rat(ct, 1))?;
        if !c_series.is_zero() {
            terms.push(NkTerm {
                deg_n: 0,
                deg_k: 0,
                coeff: c_series,
            });
        }
        Ok(NkBivPoly {
            max_s,
            max_t,
            terms,
        })
    }

    #[test]
    fn biv_series_ring_operations_and_zero_inverse_guard() -> Result<(), Box<dyn std::error::Error>>
    {
        // Test (1 + 2s - 3t) * (1 + 2s - 3t)^(-1) == 1 in Q[s, t] / (s^4, t^4).
        let f = BivSeries::shift_factor(3, 3, rat(1, 1), rat(2, 1), rat(-3, 1))?;
        let inv_f = f.inv()?;
        let prod = f.mul(&inv_f)?;
        assert_eq!(prod, BivSeries::one(3, 3)?);

        // Verify exact binomial expansion of 1 / (1 + s + t): [s^a t^b] = (-1)^(a+b) C(a+b, a).
        let g = BivSeries::shift_factor(2, 2, rat(1, 1), rat(1, 1), rat(1, 1))?;
        let inv_g = g.inv()?;
        assert_eq!(inv_g.coeff(0, 0), Some(&rat(1, 1)));
        assert_eq!(inv_g.coeff(1, 0), Some(&rat(-1, 1)));
        assert_eq!(inv_g.coeff(0, 1), Some(&rat(-1, 1)));
        assert_eq!(inv_g.coeff(1, 1), Some(&rat(2, 1)));
        assert_eq!(inv_g.coeff(2, 2), Some(&rat(6, 1)));

        // Zero constant term inverse MUST be rejected.
        let non_unit = BivSeries::shift_factor(2, 2, rat(0, 1), rat(1, 1), rat(1, 1))?;
        assert_eq!(
            non_unit.inv(),
            Err(DeformSeriesError::ZeroConstantTermInverse)
        );
        Ok(())
    }

    #[test]
    fn verifies_2d_deformed_gauss_wz_certificate() -> Result<(), Box<dyn std::error::Error>> {
        // Deformed 2D Gauss WZ pair:
        //   F(n, k; s, t) = (1 + s)_k (1 + t)_k (2 + s)_n (2 + t)_n / ((3 + s + t)_{n + k} n! k!),
        //   G(n, k; s, t) = (k / (n + 1)) * F(n, k; s, t).
        // Satisfies F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k) identically in (n, k, s, t),
        // with uniform Raabe decay (alpha = 11/10 > 1, shift = 4) on |s| <= 1/5, |t| <= 1/5.
        let (ms, mt) = (2, 2);
        let p_n = poly_mul_nk(
            &linear_nk(ms, mt, 1, 0, 2, 1, 0)?,
            &linear_nk(ms, mt, 1, 0, 2, 0, 1)?,
        )?;
        let q_n = poly_mul_nk(
            &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
            &linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
        )?;
        let p_k = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            &linear_nk(ms, mt, 0, 1, 1, 0, 1)?,
        )?;
        let q_k = poly_mul_nk(
            &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
            &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
        )?;
        let cert_num = linear_nk(ms, mt, 0, 1, 0, 0, 0)?;
        let cert_den = linear_nk(ms, mt, 1, 0, 1, 0, 0)?;

        let cert = DeformedWzCert {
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
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 5),
                t0: rat(1, 5),
                alpha: rat(11, 10),
                shift: 4,
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert)?;

        // Negative mutation: missing tail bound MUST fail.
        let mut missing_tail = cert.clone();
        missing_tail.tail_majorant = None;
        assert!(matches!(
            verify_deformed_wz(&missing_tail),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // Negative mutation: corrupt [s^1 t^1] coefficient in p_n MUST fail telescoping check.
        let mut bad_st = cert.clone();
        for term in &mut bad_st.p_n.terms {
            if term.deg_n == 0 && term.deg_k == 0 {
                term.coeff.coeffs[1][1] += rat(1, 1);
            }
        }
        assert!(matches!(
            verify_deformed_wz(&bad_st),
            Err(DeformSeriesError::CompatibilityIdentityFailed { .. })
                | Err(DeformSeriesError::TelescopingIdentityFailed { .. })
        ));
        Ok(())
    }

    #[test]
    fn verifies_1d_deformed_telescoping_and_harmonic_extraction()
    -> Result<(), Box<dyn std::error::Error>> {
        // Deformed 1D telescoping identity:
        //   sum_{k >= 0} (1 + s)_k / (k + 2)! = 1 / (1 - s) = 1 + s + s^2 + ...
        // Equivalently:
        //   [s^1]: sum_{k >= 0} H_k / ((k + 1)(k + 2)) = 1
        //   [s^2]: sum_{k >= 0} (H_k^2 - H_k^(2)) / (2 (k + 1)(k + 2)) = 1.
        // Also tests geometric-decay deformed telescoping on (s, t) with [s^1 t^1] mutation check.
        let (ms, mt) = (2, 1);
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 0, 0)?,
            cert_num: linear_nk(ms, mt, 0, -1, -2, 0, 0)?,
            cert_den: linear_nk(ms, mt, 0, 0, 1, -1, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 4),
                t0: rat(1, 4),
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert)?;

        let boundary = BivSeries::shift_factor(ms, mt, rat(1, 1), rat(-1, 1), rat(0, 1))?.inv()?;
        let extra_den = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
            &linear_nk(ms, mt, 0, 1, 2, 0, 0)?,
        )?;
        let h1_sym = HarmonicSymbol {
            base: rat(1, 1),
            stride: 1,
            offset: 0,
            order: 1,
        };
        let goal = DeformedHarmonicGoal {
            extract_s: 1,
            extract_t: 0,
            axis: TailAxis::K,
            rising_factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: -1,
                },
            ],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den,
            expected_harmonic_poly: HarmonicPoly {
                terms: vec![HarmonicPolyTerm {
                    factors: vec![(h1_sym, 1)],
                    coeff: rat(1, 1),
                }],
            },
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: boundary,
            expected_boundary_coeff: rat(1, 1),
        };
        verify_deformed_harmonic_goal(&cert, &goal)?;

        // Mutated [s^1 t^1] coefficient in boundary_series MUST be rejected.
        let mut bad_goal = goal.clone();
        bad_goal.boundary_series.coeffs[1][1] += rat(1, 1);
        assert!(matches!(
            verify_deformed_harmonic_goal(&cert, &bad_goal),
            Err(DeformSeriesError::HarmonicGoalMismatch(_))
        ));

        // Mutated expected_boundary_coeff MUST be rejected.
        let mut bad_val = goal;
        bad_val.expected_boundary_coeff = rat(2, 1);
        assert!(matches!(
            verify_deformed_harmonic_goal(&cert, &bad_val),
            Err(DeformSeriesError::HarmonicGoalMismatch(_))
        ));
        Ok(())
    }

    #[test]
    fn verifies_geometric_tail_majorant_and_bivariate_boundary_extraction()
    -> Result<(), Box<dyn std::error::Error>> {
        // Geometric-decay bivariate deformed telescoping:
        //   g(k; s, t) = 1 / (2^k * (k + 1 + s + t)),
        //   f(k; s, t) = g(k) - g(k + 1) = (k + 3 + s + t) / (2^(k + 1) * (k + 1 + s + t) * (k + 2 + s + t)).
        // Sum_{k >= 0} f(k; s, t) = g(0; s, t) = 1 / (1 + s + t), with [s^1 t^1] = 2.
        let (ms, mt) = (2, 2);
        let p_k = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 4, 1, 1)?,
            &linear_nk(ms, mt, 0, 1, 1, 1, 1)?,
        )?;
        let q_k = poly_mul_nk(
            &poly_const(ms, mt, 2)?,
            &poly_mul_nk(
                &linear_nk(ms, mt, 0, 1, 3, 1, 1)?,
                &linear_nk(ms, mt, 0, 1, 3, 1, 1)?,
            )?,
        )?;
        // R(k) = -g(k) / f(k) = -2 * (k + 2 + s + t) / (k + 3 + s + t).
        let cert_num = poly_mul_nk(&poly_const(ms, mt, -2)?, &linear_nk(ms, mt, 0, 1, 2, 1, 1)?)?;
        let cert_den = linear_nk(ms, mt, 0, 1, 3, 1, 1)?;

        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k,
            q_k,
            cert_num,
            cert_den,
            tail_majorant: Some(TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 4),
                t0: rat(1, 4),
                ratio: rat(3, 4),
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert)?;

        // Check geometric ratio violation (ratio = 1/4 is too small because asymptotic ratio is 1/2).
        let mut bad_ratio = cert;
        bad_ratio.tail_majorant = Some(TailMajorant::Geometric {
            axis: TailAxis::K,
            s0: rat(1, 4),
            t0: rat(1, 4),
            ratio: rat(1, 4),
            start_index: 0,
        });
        assert!(matches!(
            verify_deformed_wz(&bad_ratio),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }

    #[test]
    fn extracts_h_n_h2_n_h_2n_and_h_n_times_h2_n_identically()
    -> Result<(), Box<dyn std::error::Error>> {
        // 1. (1 + s)_m (1 - s)_m / (1)_m^2 => [s^2] == -H_m^(2).
        let h2_factors = vec![
            RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(1, 1),
                coeff_t: rat(0, 1),
                stride: 1,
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
        ];
        let poly_h2 = extract_harmonic_poly(2, 0, &h2_factors, 2, 0)?;
        let expected_h2 = HarmonicPoly {
            terms: vec![HarmonicPolyTerm {
                factors: vec![(
                    HarmonicSymbol {
                        base: rat(1, 1),
                        stride: 1,
                        offset: 0,
                        order: 2,
                    },
                    1,
                )],
                coeff: rat(-1, 1),
            }],
        };
        assert_eq!(poly_h2, expected_h2);

        // 2. (1 + s)_{2m} / (1)_{2m} => [s^1] == H_{2m}.
        let h2m_factors = vec![RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(1, 1),
            coeff_t: rat(0, 1),
            stride: 2,
            offset: 0,
            power: 1,
        }];
        let poly_h2m = extract_harmonic_poly(1, 0, &h2m_factors, 1, 0)?;
        assert_eq!(poly_h2m.eval_at(2)?, rat(25, 12)); // H_4 = 1 + 1/2 + 1/3 + 1/4 = 25/12.

        // 3. (1 + s)_m (1 + t)_m (1 - t)_m / (1)_m^3 => [s^1 t^2] == -H_m * H_m^(2).
        let prod_factors = vec![
            RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(1, 1),
                coeff_t: rat(0, 1),
                stride: 1,
                offset: 0,
                power: 1,
            },
            RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(1, 1),
                stride: 1,
                offset: 0,
                power: 1,
            },
            RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(-1, 1),
                stride: 1,
                offset: 0,
                power: 1,
            },
        ];
        let poly_prod = extract_harmonic_poly(1, 2, &prod_factors, 1, 2)?;
        // At m = 2: -H_2 * H_2^(2) = -(3/2) * (5/4) = -15/8.
        assert_eq!(poly_prod.eval_at(2)?, rat(-15, 8));
        Ok(())
    }

    #[test]
    fn verifies_euler_harmonic_zeta2_double_telescoping_cert()
    -> Result<(), Box<dyn std::error::Error>> {
        // 1. Deformed 1D telescoping kernel for sum_{k >= 0} 1 / ((k + 1 + s)(k + 2 + s)(1 + t))
        //    = 1 / ((1 + s)(1 + t)), whose shifted copies sum over m >= 0 to:
        //      sum_{n >= 1} H_n / (n * (n + 1)) = zeta(2) at (s, t) = (0, 0),
        //      -sum_{n >= 1} H_n^(2) / (n * (n + 1)) = -zeta(3) at [s^0 t^1],
        //      sum_{n >= 1} (2n + 1) H_n^(2) / (n^2 * (n + 1)^2) = zeta(4) at [s^1 t^1].
        let (ms, mt) = (2, 2);
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 1, 0)?,
            cert_num: linear_nk(ms, mt, 0, -1, -2, -1, 0)?,
            cert_den: poly_const(ms, mt, 1)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 5),
                t0: rat(1, 5),
                alpha: rat(11, 10),
                shift: 3,
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert)?;

        let extra_den = poly_mul_nk(
            &poly_mul_nk(
                &linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
                &linear_nk(ms, mt, 0, 1, 2, 1, 0)?,
            )?,
            &linear_nk(ms, mt, 0, 0, 1, 0, 1)?,
        )?;
        let expected_boundary = BivSeries::shift_factor(ms, mt, rat(1, 1), rat(1, 1), rat(0, 1))?
            .mul(&BivSeries::shift_factor(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                rat(1, 1),
            )?)?
            .inv()?;
        let goal = DeformedHarmonicGoal {
            extract_s: 1,
            extract_t: 1,
            axis: TailAxis::K,
            rising_factors: vec![RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(0, 1),
                stride: 0,
                offset: 1,
                power: 1,
            }],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den,
            expected_harmonic_poly: HarmonicPoly { terms: Vec::new() },
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: expected_boundary,
            expected_boundary_coeff: rat(1, 1),
        };
        verify_deformed_harmonic_goal(&cert, &goal)?;

        // 2. Negative domain positivity guard: denominator vanishing at k = 0 MUST be rejected.
        let mut bad_denom = cert;
        bad_denom.cert_den = linear_nk(ms, mt, 0, 1, 0, 0, 0)?; // vanishes at k = 0
        assert!(matches!(
            verify_deformed_wz(&bad_denom),
            Err(DeformSeriesError::DomainPositivityFailed(_))
        ));
        Ok(())
    }

    #[test]
    fn verifies_gauss_wz_bivariate_harmonic_goal_extraction()
    -> Result<(), Box<dyn std::error::Error>> {
        // Bind DeformedHarmonicGoal at [s^1 t^1] to the 2D Gauss WZ pair at n = 0:
        //   U(0, k; s, t) = (1 + s)_k (1 + t)_k / ((3 + s + t)_k * (1)_k).
        // Exact [s^1 t^1] of normalized rising-factorial product equals:
        //   H_k^2 - 2 * H_k * H_k(3) + H_k(3)^2 + H_k^(2)(3).
        let (ms, mt) = (2, 2);
        let p_n = poly_mul_nk(
            &linear_nk(ms, mt, 1, 0, 2, 1, 0)?,
            &linear_nk(ms, mt, 1, 0, 2, 0, 1)?,
        )?;
        let q_n = poly_mul_nk(
            &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
            &linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
        )?;
        let p_k = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            &linear_nk(ms, mt, 0, 1, 1, 0, 1)?,
        )?;
        let q_k = poly_mul_nk(
            &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
            &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
        )?;
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n,
            q_n,
            p_k,
            q_k,
            cert_num: linear_nk(ms, mt, 0, 1, 0, 0, 0)?,
            cert_den: linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 5),
                t0: rat(1, 5),
                alpha: rat(11, 10),
                shift: 4,
                start_index: 0,
            }),
        };

        let h1 = HarmonicSymbol {
            base: rat(1, 1),
            stride: 1,
            offset: 0,
            order: 1,
        };
        let h1_3 = HarmonicSymbol {
            base: rat(3, 1),
            stride: 1,
            offset: 0,
            order: 1,
        };
        let h2_3 = HarmonicSymbol {
            base: rat(3, 1),
            stride: 1,
            offset: 0,
            order: 2,
        };
        let expected_poly = HarmonicPoly {
            terms: vec![
                HarmonicPolyTerm {
                    factors: vec![(h1.clone(), 2)],
                    coeff: rat(1, 1),
                },
                HarmonicPolyTerm {
                    factors: vec![(h1, 1), (h1_3.clone(), 1)],
                    coeff: rat(-2, 1),
                },
                HarmonicPolyTerm {
                    factors: vec![(h1_3, 2)],
                    coeff: rat(1, 1),
                },
                HarmonicPolyTerm {
                    factors: vec![(h2_3, 1)],
                    coeff: rat(1, 1),
                },
            ],
        };

        let goal = DeformedHarmonicGoal {
            extract_s: 1,
            extract_t: 1,
            axis: TailAxis::K,
            rising_factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(3, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: -1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: -1,
                },
            ],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den: poly_const(ms, mt, 1)?,
            expected_harmonic_poly: expected_poly,
            boundary_binding: BoundaryBinding::InitialCertG,
            boundary_series: BivSeries::zero(ms, mt)?,
            expected_boundary_coeff: rat(0, 1),
        };
        verify_deformed_harmonic_goal(&cert, &goal)?;
        Ok(())
    }

    #[test]
    fn rejects_nonzero_terminal_boundary_telescoping() -> Result<(), Box<dyn std::error::Error>> {
        // Soundness counterexample (non-vanishing terminal boundary):
        //   F(n, k) = 2^n / ((k + 1)(k + 2)),  G(n, k) = 2^n * k / (k + 1).
        //   p_n = 2, q_n = 1, p_k = k + 1, q_k = k + 3, G / F = k * (k + 2).
        // Although sum_{k >= 0} F(0, k) = 1 converges with Raabe alpha = 2, shift = 3,
        // G(0, k) -> 1 != 0, so claiming sum_{k >= 0} F(0, k) == -G(0, 0) = 0 is FALSE
        // and MUST be rejected.
        let (ms, mt) = (1, 1);
        let cert_num = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 0, 0, 0)?,
            &linear_nk(ms, mt, 0, 1, 2, 0, 0)?,
        )?;
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 0, 0)?,
            cert_num: cert_num.clone(),
            cert_den: poly_const(ms, mt, 1)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 5),
                t0: rat(1, 5),
                alpha: rat(2, 1),
                shift: 3,
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert)?;

        let extra_den = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
            &linear_nk(ms, mt, 0, 1, 2, 0, 0)?,
        )?;
        let bogus_goal = DeformedHarmonicGoal {
            extract_s: 0,
            extract_t: 0,
            axis: TailAxis::K,
            rising_factors: vec![RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(0, 1),
                stride: 0,
                offset: 1,
                power: 1,
            }],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den,
            expected_harmonic_poly: HarmonicPoly {
                terms: vec![HarmonicPolyTerm {
                    factors: Vec::new(),
                    coeff: rat(1, 1),
                }],
            },
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: BivSeries::zero(ms, mt)?,
            expected_boundary_coeff: rat(0, 1),
        };
        assert!(matches!(
            verify_deformed_harmonic_goal(&cert, &bogus_goal),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // Degree-spoofing check: multiplying cert_num and cert_den by (1 + n * k)
        // does not increase degree in k at n = n_start = 0, so it MUST still be rejected.
        let spoof = NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms: vec![
                NkTerm {
                    deg_n: 0,
                    deg_k: 0,
                    coeff: BivSeries::one(ms, mt)?,
                },
                NkTerm {
                    deg_n: 1,
                    deg_k: 1,
                    coeff: BivSeries::one(ms, mt)?,
                },
            ],
        };
        let mut spoofed_cert = cert;
        spoofed_cert.cert_num = poly_mul_nk(&cert_num, &spoof)?;
        spoofed_cert.cert_den = spoof;
        verify_deformed_wz(&spoofed_cert)?;
        assert!(matches!(
            verify_deformed_harmonic_goal(&spoofed_cert, &bogus_goal),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }

    #[test]
    fn rejects_axis_mismatch_and_n_axis_telescoping() -> Result<(), Box<dyn std::error::Error>> {
        let (ms, mt) = (1, 1);
        let cert_k = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 0, 0)?,
            cert_num: linear_nk(ms, mt, 0, -1, -2, 0, 0)?,
            cert_den: linear_nk(ms, mt, 0, 0, 1, -1, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 4),
                t0: rat(1, 4),
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
            }),
        };
        let extra_den = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
            &linear_nk(ms, mt, 0, 1, 2, 0, 0)?,
        )?;
        let boundary = BivSeries::shift_factor(ms, mt, rat(1, 1), rat(-1, 1), rat(0, 1))?.inv()?;
        let mismatched_axis_goal = DeformedHarmonicGoal {
            extract_s: 0,
            extract_t: 0,
            axis: TailAxis::N,
            rising_factors: vec![RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(0, 1),
                stride: 0,
                offset: 1,
                power: 1,
            }],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den,
            expected_harmonic_poly: HarmonicPoly {
                terms: vec![HarmonicPolyTerm {
                    factors: Vec::new(),
                    coeff: rat(1, 1),
                }],
            },
            boundary_binding: BoundaryBinding::InitialSummandF,
            boundary_series: boundary,
            expected_boundary_coeff: rat(1, 1),
        };
        assert!(matches!(
            verify_deformed_harmonic_goal(&cert_k, &mismatched_axis_goal),
            Err(DeformSeriesError::HarmonicGoalMismatch(_))
        ));

        // TailAxis::N with TelescopingNegativeInitialG MUST be rejected even when axes match.
        let cert_n = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
            q_n: linear_nk(ms, mt, 1, 0, 3, 0, 0)?,
            p_k: poly_const(ms, mt, 2)?,
            q_k: poly_const(ms, mt, 1)?,
            cert_num: linear_nk(ms, mt, 0, 0, -2, 0, 0)?,
            cert_den: linear_nk(ms, mt, 1, 0, 3, 0, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::N,
                s0: rat(1, 4),
                t0: rat(1, 4),
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
            }),
        };
        verify_deformed_wz(&cert_n)?;
        let n_den = poly_mul_nk(
            &linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
            &linear_nk(ms, mt, 1, 0, 2, 0, 0)?,
        )?;
        let n_telescoping_goal = DeformedHarmonicGoal {
            extract_s: 0,
            extract_t: 0,
            axis: TailAxis::N,
            rising_factors: vec![RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: rat(0, 1),
                coeff_t: rat(0, 1),
                stride: 0,
                offset: 1,
                power: 1,
            }],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den: n_den,
            expected_harmonic_poly: HarmonicPoly {
                terms: vec![HarmonicPolyTerm {
                    factors: Vec::new(),
                    coeff: rat(1, 1),
                }],
            },
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: BivSeries::constant(ms, mt, rat(1, 3))?,
            expected_boundary_coeff: rat(1, 3),
        };
        assert!(matches!(
            verify_deformed_harmonic_goal(&cert_n, &n_telescoping_goal),
            Err(DeformSeriesError::HarmonicGoalMismatch(_))
        ));
        Ok(())
    }

    #[test]
    fn rejects_polydisc_denominator_poles() -> Result<(), Box<dyn std::error::Error>> {
        let (ms, mt) = (1, 1);
        // cert_den = 1 - 4s has positive constant term 1 at s = 0, but vanishes on |s| <= 1/4.
        let pole_cert_den = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 4, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 0, 0)?,
            cert_num: linear_nk(ms, mt, 0, -1, -2, 0, 0)?,
            cert_den: linear_nk(ms, mt, 0, 0, 1, -4, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 4),
                t0: rat(1, 4),
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
            }),
        };
        assert!(matches!(
            verify_deformed_wz(&pole_cert_den),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // Valid cert with s0 = 1/4, but goal has negative-power rising factor (1/4 + s)_k^(-1)
        // which vanishes at s = -1/4 on the certified polydisc.
        let valid_cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_const(ms, mt, 2)?,
            q_n: poly_const(ms, mt, 1)?,
            p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
            q_k: linear_nk(ms, mt, 0, 1, 3, 0, 0)?,
            cert_num: linear_nk(ms, mt, 0, -1, -2, 0, 0)?,
            cert_den: linear_nk(ms, mt, 0, 0, 1, -1, 0)?,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 4),
                t0: rat(1, 4),
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
            }),
        };
        let pole_rf_goal = DeformedHarmonicGoal {
            extract_s: 0,
            extract_t: 0,
            axis: TailAxis::K,
            rising_factors: vec![RisingFactorSpec {
                base: rat(1, 4),
                coeff_s: rat(1, 1),
                coeff_t: rat(0, 1),
                stride: 1,
                offset: 0,
                power: -1,
            }],
            extra_num: poly_const(ms, mt, 1)?,
            extra_den: poly_const(ms, mt, 1)?,
            expected_harmonic_poly: HarmonicPoly {
                terms: vec![HarmonicPolyTerm {
                    factors: Vec::new(),
                    coeff: rat(1, 1),
                }],
            },
            boundary_binding: BoundaryBinding::InitialSummandF,
            boundary_series: BivSeries::one(ms, mt)?,
            expected_boundary_coeff: rat(1, 1),
        };
        assert!(matches!(
            verify_deformed_harmonic_goal(&valid_cert, &pole_rf_goal),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }
}
