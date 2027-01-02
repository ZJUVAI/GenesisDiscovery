//! Exact truncated bivariate power-series ring `Q[s, t] / (s^(M + 1), t^(N + 1))`
//! and `(s, t)`-deformed hypergeometric telescoping (WZ) certificates.
//!
//! This module provides four layers in pure Rust (zero C dependencies):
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
//! 4. [`TwoIndexWzBoundaryCert`] and [`TwoIndexDeformedSumCert`]: certified 2D
//!    diagonal-boundary vanishing proving the unconditional infinite-sum equality
//!    `sum_{k >= k_start} F(n_start, k; s, t) = sum_{n >= n_start} G(n, k_start; s, t)`
//!    in `R[s, t] / (s^(M + 1), t^(N + 1))` (finite certificate arithmetic is in
//!    `Q[s, t] / (s^(M + 1), t^(N + 1))`; infinite sums of rational terms may have
//!    real irrational Taylor coefficients such as `zeta(3)` or `log(2)`).
//! 5. [`SaddleShiftDeformedWzCert`]: pure-`BigRational` diagonal-saddle / bell-curve
//!    boundary verifier for positive-step shift-deformed (`t = k + s`) WZ pairs such as
//!    `Dougall (4, 1, 1, 1)`, certifying `[s^a] sum_{k >= k_start} F(n_start, k + s) =
//!    [s^a] sum_{n >= n_start} G(n, k_start + s)` strictly for positive orders `1 <= a <= max_s`
//!    (never `a = 0`).

use crate::EvidenceLevel;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

/// Maximum truncation order `M` or `N` in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
pub const MAX_SERIES_ORDER: usize = 4;
/// Maximum number of `(n, k)` monomial terms in one [`NkBivPoly`].
pub const MAX_POLY_TERMS: usize = 160;
/// Maximum degree in `n` or `k` for one [`NkBivPoly`].
pub const MAX_NK_DEGREE: usize = 18;
/// Maximum grid degree allowed for cleared polynomial checks.
pub const MAX_GRID_DEGREE: usize = 56;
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
    #[error("2D WZ boundary vanishing check failed: {0}")]
    InvalidTwoIndexBoundary(String),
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

fn verify_deformed_wz_identity_and_signs(
    cert: &DeformedWzCert,
) -> Result<(i8, i8, i8), DeformSeriesError> {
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
        let n = n0_i64.checked_add(dn).ok_or_else(|| {
            DeformSeriesError::InvalidPoly("compatibility n index overflows i64".into())
        })?;
        let n_plus_1 = n.checked_add(1).ok_or_else(|| {
            DeformSeriesError::InvalidPoly("compatibility n + 1 index overflows i64".into())
        })?;
        for dk in 0..=compat_deg_k as i64 {
            let k = k0_i64.checked_add(dk).ok_or_else(|| {
                DeformSeriesError::InvalidPoly("compatibility k index overflows i64".into())
            })?;
            let k_plus_1 = k.checked_add(1).ok_or_else(|| {
                DeformSeriesError::InvalidPoly("compatibility k + 1 index overflows i64".into())
            })?;
            let lhs = cert
                .p_n
                .eval(n, k)?
                .mul(&cert.p_k.eval(n_plus_1, k)?)?
                .mul(&cert.q_k.eval(n, k)?)?
                .mul(&cert.q_n.eval(n, k_plus_1)?)?;
            let rhs = cert
                .p_k
                .eval(n, k)?
                .mul(&cert.p_n.eval(n, k_plus_1)?)?
                .mul(&cert.q_n.eval(n, k)?)?
                .mul(&cert.q_k.eval(n_plus_1, k)?)?;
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
        let n = n0_i64
            .checked_add(dn)
            .ok_or_else(|| DeformSeriesError::InvalidPoly("WZ n index overflows i64".into()))?;
        for dk in 0..=wz_deg_k as i64 {
            let k = k0_i64
                .checked_add(dk)
                .ok_or_else(|| DeformSeriesError::InvalidPoly("WZ k index overflows i64".into()))?;
            let k_plus_1 = k.checked_add(1).ok_or_else(|| {
                DeformSeriesError::InvalidPoly("WZ k + 1 index overflows i64".into())
            })?;
            let pn = cert.p_n.eval(n, k)?;
            let qn = cert.q_n.eval(n, k)?;
            let pk = cert.p_k.eval(n, k)?;
            let qk = cert.q_k.eval(n, k)?;
            let a_cur = cert.cert_num.eval(n, k)?;
            let a_nxt = cert.cert_num.eval(n, k_plus_1)?;
            let b_cur = cert.cert_den.eval(n, k)?;
            let b_nxt = cert.cert_den.eval(n, k_plus_1)?;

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

    Ok((q_n_sign, q_k_sign, cert_den_sign))
}

fn verify_tail_majorant(
    cert: &DeformedWzCert,
    majorant: &TailMajorant,
    q_n_sign: i8,
    q_k_sign: i8,
    cert_den_sign: i8,
) -> Result<(), DeformSeriesError> {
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
            let total_shift = start_index
                .checked_add(*shift)
                .and_then(|v| i64::try_from(v).ok())
                .ok_or_else(|| {
                    DeformSeriesError::InvalidTailMajorant(
                        "start_index + shift overflows i64".into(),
                    )
                })?;
            let base_shift = rat_int(total_shift);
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
    let (q_n_sign, q_k_sign, cert_den_sign) = verify_deformed_wz_identity_and_signs(cert)?;

    // 4. Required uniform geometric or Raabe tail majorant on |s| <= s0, |t| <= t0.
    let Some(majorant) = &cert.tail_majorant else {
        return Err(DeformSeriesError::InvalidTailMajorant(
            "missing required uniform tail majorant".into(),
        ));
    };
    verify_tail_majorant(cert, majorant, q_n_sign, q_k_sign, cert_den_sign)
}

/// Verified decay mode along [`TailAxis::K`] in a 2D deformed WZ boundary certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum VerifiedKDecay {
    /// Uniform geometric contraction `0 < ratio < 1` starting at `start_index`.
    Geometric {
        ratio: BigRational,
        start_index: usize,
    },
    /// Uniform Raabe decay `alpha > 1` with `shift >= 1` starting at `start_index`,
    /// together with the verified strictly positive horizontal decay margin `alpha - d_G > 0`
    /// (`None` when `cert_num` is identically zero).
    Raabe {
        alpha: BigRational,
        shift: usize,
        start_index: usize,
        horizontal_decay_margin: Option<BigRational>,
    },
}

/// Certified 2D diagonal-boundary vanishing witness for a genuine deformed WZ pair.
///
/// Declares the closed polydisc `|s| <= r_s, |t| <= r_t` together with:
/// - `n_majorant`: a [`TailMajorant::Geometric`] contraction (`0 < r_N < 1`) along
///   [`TailAxis::N`] starting at some `n_0 >= n_start`,
/// - `k_majorant`: a [`TailMajorant::Raabe`] (`alpha > 1`) or [`TailMajorant::Geometric`]
///   (`0 < r_K < 1`) decay along [`TailAxis::K`] starting at some `k_0 >= k_start`.
///
/// All denominator lower bounds, decay majorants, and the uniform `k`-growth exponent `d_G`
/// of `G(n, k; s, t) / F(n, k; s, t) = cert_num / cert_den` are verified directly from the
/// exact rational polynomials of the accompanying [`DeformedWzCert`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwoIndexWzBoundaryCert {
    pub r_s: BigRational,
    pub r_t: BigRational,
    pub n_majorant: TailMajorant,
    pub k_majorant: TailMajorant,
}

/// Complete certificate for the unconditional 2D deformed WZ infinite-sum equality
///
/// `sum_{k >= k_start} F(n_start, k; s, t) = sum_{n >= n_start} G(n, k_start; s, t)`
/// in `Q[s, t] / (s^(M + 1), t^(N + 1))`
///
/// (specializing to `sum_{k >= 0} F(0, k; s, t) = sum_{n >= 0} G(n, 0; s, t)` when
/// `wz_cert.n_start == 0` and `wz_cert.k_start == 0`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwoIndexDeformedSumCert {
    pub wz_cert: DeformedWzCert,
    pub boundary: TwoIndexWzBoundaryCert,
}

/// Structured summary returned by [`verify_two_index_deformed_sum`] when all 2D WZ
/// algebraic, polydisc, vertical-sum, and horizontal-sum boundary checks succeed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwoIndexDeformedSumVerdict {
    pub max_s: usize,
    pub max_t: usize,
    pub n_start: usize,
    pub k_start: usize,
    pub r_s: BigRational,
    pub r_t: BigRational,
    pub n_ratio: BigRational,
    pub n_contraction_start: usize,
    pub k_decay: VerifiedKDecay,
    /// Verified uniform `k`-growth exponent `d_G` of `|G(n, k; s, t) / F(n, k; s, t)|`
    /// over all `n >= n_start` on `|s| <= r_s, |t| <= r_t` (`None` if `cert_num == 0`).
    pub cert_k_growth: Option<i64>,
    /// Verified pure-`k` degree `d_0` of `cert_den_lo(0, dk)` at `n = n_start`.
    pub cert_den_k_deg_at_n_start: usize,
    /// Verified overall `k`-degree `d_all` of `cert_den_lo(dn, dk)` for `n >= n_start + 1`.
    pub cert_den_k_deg_all: usize,
}

/// Verify a [`TwoIndexWzBoundaryCert`] against a [`DeformedWzCert`] to prove the
/// unconditional 2D deformed WZ infinite-sum equality
///
/// `sum_{k >= k_start} F(n_start, k; s, t) = sum_{n >= n_start} G(n, k_start; s, t)`
/// in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
///
/// Verification steps:
/// 1. Replays all [`verify_deformed_wz`] checks on `wz_cert`.
/// 2. Validates `0 < r_s, r_t < 1/2` and verifies that `n_majorant` (geometric on
///    `TailAxis::N`, `0 < r_N < 1`) and `k_majorant` (Raabe `alpha > 1` or geometric
///    `0 < r_K < 1` on `TailAxis::K`) both hold on polydiscs covering `|s| <= r_s, |t| <= r_t`.
/// 3. Certifies strict polydisc non-vanishing on `|s| <= r_s, |t| <= r_t` for `q_n`, `q_k`,
///    and `cert_den` over all `n >= n_start, k >= k_start`. Together with the two majorants,
///    this yields a separable product majorant `|F(n, k; s, t)| <= C * r_N^n * phi_K(k)` on
///    the complex polydisc `|s| <= r_s, |t| <= r_t`, certifying uniform vertical sum vanishing
///    `lim_{N -> inf} sum_{k >= k_start} |F(N, k; s, t)| = 0`.
/// 4. Computes the exact uniform `k`-growth exponent `d_G` of `cert_num / cert_den` from
///    `upper_bound_poly(&cert_num)` and `lower_bound_poly(&cert_den)` (accounting separately
///    for `dn == 0` and `dn >= 1` to prevent 2D degree spoofing), and requires `alpha - d_G > 0`
///    for Raabe decay (or any finite polynomial `d_G` for geometric decay), certifying both
///    `lim_{K -> inf} G(n, K; s, t) = 0` and `lim_{K -> inf} sum_{n >= n_start} |G(n, K; s, t)| = 0`.
/// 5. By complex polydisc Cauchy estimates on `|s| = r_s, |t| = r_t`, every Taylor coefficient
///    `[s^a t^b]` (`0 <= a <= M, 0 <= b <= N`) inherits the same absolute convergence and
///    vanishing boundary sums, proving the equality in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
pub fn verify_two_index_wz_boundary(
    wz_cert: &DeformedWzCert,
    boundary: &TwoIndexWzBoundaryCert,
) -> Result<TwoIndexDeformedSumVerdict, DeformSeriesError> {
    let (q_n_sign, q_k_sign, cert_den_sign) = verify_deformed_wz_identity_and_signs(wz_cert)?;
    let Some(wz_majorant) = &wz_cert.tail_majorant else {
        return Err(DeformSeriesError::InvalidTailMajorant(
            "missing required uniform tail majorant".into(),
        ));
    };
    verify_tail_majorant(wz_cert, wz_majorant, q_n_sign, q_k_sign, cert_den_sign)?;

    validate_polydisc_radii(&boundary.r_s, &boundary.r_t)?;

    // Require n_majorant to be a uniform Geometric contraction along TailAxis::N covering (r_s, r_t).
    let (n_ratio, n_contraction_start) = match &boundary.n_majorant {
        TailMajorant::Geometric {
            axis,
            s0,
            t0,
            ratio,
            start_index,
        } => {
            if *axis != TailAxis::N {
                return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                    "n_majorant must target TailAxis::N, got {axis:?}"
                )));
            }
            if s0 < &boundary.r_s || t0 < &boundary.r_t {
                return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                    "n_majorant polydisc must cover declared (r_s, r_t)".into(),
                ));
            }
            (ratio.clone(), *start_index)
        }
        TailMajorant::Raabe { .. } => {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                "n_majorant must be a uniform Geometric contraction (0 < r_N < 1) along TailAxis::N"
                    .into(),
            ));
        }
    };
    verify_tail_majorant(
        wz_cert,
        &boundary.n_majorant,
        q_n_sign,
        q_k_sign,
        cert_den_sign,
    )?;

    // Require k_majorant to target TailAxis::K and cover (r_s, r_t).
    if boundary.k_majorant.axis() != TailAxis::K {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "k_majorant must target TailAxis::K, got {:?}",
            boundary.k_majorant.axis()
        )));
    }
    let (k_s0, k_t0) = boundary.k_majorant.polydisc();
    if k_s0 < &boundary.r_s || k_t0 < &boundary.r_t {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "k_majorant polydisc must cover declared (r_s, r_t)".into(),
        ));
    }
    verify_tail_majorant(
        wz_cert,
        &boundary.k_majorant,
        q_n_sign,
        q_k_sign,
        cert_den_sign,
    )?;

    // Certify strict polydisc non-vanishing for q_n, q_k, and cert_den on |s| <= r_s, |t| <= r_t
    // for all n >= n_start, k >= k_start.
    let _ = lower_bound_poly(
        &wz_cert.q_n,
        wz_cert.n_start,
        wz_cert.k_start,
        &boundary.r_s,
        &boundary.r_t,
        q_n_sign,
        "q_n",
    )?;
    let _ = lower_bound_poly(
        &wz_cert.q_k,
        wz_cert.n_start,
        wz_cert.k_start,
        &boundary.r_s,
        &boundary.r_t,
        q_k_sign,
        "q_k",
    )?;
    let cert_den_lo = lower_bound_poly(
        &wz_cert.cert_den,
        wz_cert.n_start,
        wz_cert.k_start,
        &boundary.r_s,
        &boundary.r_t,
        cert_den_sign,
        "cert_den",
    )?;
    let cert_num_up = upper_bound_poly(
        &wz_cert.cert_num,
        wz_cert.n_start,
        wz_cert.k_start,
        &boundary.r_s,
        &boundary.r_t,
    )?;

    // Compute the verified uniform k-growth exponent d_G of |cert_num / cert_den| across all
    // n >= n_start on |s| <= r_s, |t| <= r_t:
    // - At dn == 0 (n == n_start), only pure-k terms (0, q) of cert_den_lo survive, giving lower
    //   bound c_0 * (dk + 1)^(d_0).
    // - At dn >= 1 (n >= n_start + 1), every positive monomial (p, q) of cert_den_lo satisfies
    //   dn^p >= 1, giving lower bound c_1 * (dk + 1)^(d_all).
    // Taking the maximum of (j - d_0) for i == 0 and (j - d_all) for i >= 1 over all positive
    // terms a_{i, j} of cert_num_up bounds |G(n, K) / F(n, K)| <= C * (dn + 1)^deg_n * (dk + 1)^d_G
    // uniformly for all n >= n_start, K >= k_start, |s| <= r_s, |t| <= r_t.
    let cert_den_k_deg_at_n_start = cert_den_lo
        .iter()
        .filter(|&(&(dn, _), val)| dn == 0 && val.is_positive())
        .map(|(&(_, dk), _)| dk)
        .max()
        .unwrap_or(0);
    let cert_den_k_deg_all = cert_den_lo
        .iter()
        .filter(|&(_, val)| val.is_positive())
        .map(|(&(_, dk), _)| dk)
        .max()
        .unwrap_or(0);

    let cert_k_growth = cert_num_up
        .iter()
        .filter(|&(_, val)| val.is_positive())
        .map(|(&(dn, dk), _)| {
            let den_deg = if dn == 0 {
                cert_den_k_deg_at_n_start
            } else {
                cert_den_k_deg_all
            };
            dk as i64 - den_deg as i64
        })
        .max();

    let k_decay = match &boundary.k_majorant {
        TailMajorant::Geometric {
            ratio, start_index, ..
        } => {
            // Exponential contraction ratio^K dominates polynomial growth (dk + 1)^d_G for any
            // finite d_G, since cert_den_lo(dn, dk) >= b_{0, 0} > 0 on the entire polydisc.
            VerifiedKDecay::Geometric {
                ratio: ratio.clone(),
                start_index: *start_index,
            }
        }
        TailMajorant::Raabe {
            alpha,
            shift,
            start_index,
            ..
        } => {
            let horizontal_decay_margin = if let Some(d_g) = cert_k_growth {
                let margin = alpha - rat_int(d_g);
                if !margin.is_positive() {
                    return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                        "insufficient horizontal decay margin for sum_n |G(n, K)|: verified Raabe alpha ({alpha}) - cert_k_growth ({d_g}) = {margin} <= 0"
                    )));
                }
                Some(margin)
            } else {
                None
            };
            VerifiedKDecay::Raabe {
                alpha: alpha.clone(),
                shift: *shift,
                start_index: *start_index,
                horizontal_decay_margin,
            }
        }
    };

    Ok(TwoIndexDeformedSumVerdict {
        max_s: wz_cert.max_s,
        max_t: wz_cert.max_t,
        n_start: wz_cert.n_start,
        k_start: wz_cert.k_start,
        r_s: boundary.r_s.clone(),
        r_t: boundary.r_t.clone(),
        n_ratio,
        n_contraction_start,
        k_decay,
        cert_k_growth,
        cert_den_k_deg_at_n_start,
        cert_den_k_deg_all,
    })
}

/// Verify a [`TwoIndexDeformedSumCert`], certifying the unconditional 2D infinite-sum
/// equality
///
/// `sum_{k >= k_start} F(n_start, k; s, t) = sum_{n >= n_start} G(n, k_start; s, t)`
/// in `Q[s, t] / (s^(M + 1), t^(N + 1))`.
pub fn verify_two_index_deformed_sum(
    cert: &TwoIndexDeformedSumCert,
) -> Result<TwoIndexDeformedSumVerdict, DeformSeriesError> {
    verify_two_index_wz_boundary(&cert.wz_cert, &cert.boundary)
}

/// One monomial term `coeff * n^deg_n * t^deg_t` with exact rational coefficient.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NtScalarTerm {
    pub deg_n: usize,
    pub deg_t: usize,
    pub coeff: BigRational,
}

/// Bivariate polynomial in `(n, t)` over `Q`, used for shift-deformed WZ pairs
/// where `t = k + s`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NtScalarPoly {
    pub terms: Vec<NtScalarTerm>,
}

impl NtScalarPoly {
    /// Validate term count, degree limits, and coefficient bit bounds.
    pub fn validate(&self) -> Result<(), DeformSeriesError> {
        if self.terms.len() > MAX_POLY_TERMS {
            return Err(DeformSeriesError::InvalidPoly(format!(
                "term count {} exceeds limit {MAX_POLY_TERMS}",
                self.terms.len()
            )));
        }
        for term in &self.terms {
            if term.deg_n > MAX_NK_DEGREE || term.deg_t > MAX_NK_DEGREE {
                return Err(DeformSeriesError::InvalidPoly(format!(
                    "monomial degree ({}, {}) exceeds limit {MAX_NK_DEGREE}",
                    term.deg_n, term.deg_t
                )));
            }
            if !within_bits(&term.coeff, MAX_CERT_BITS) {
                return Err(DeformSeriesError::InvalidRational);
            }
        }
        Ok(())
    }

    /// Maximum degree in `n` among non-zero terms.
    pub fn deg_n(&self) -> usize {
        self.terms
            .iter()
            .filter(|t| !t.coeff.is_zero())
            .map(|t| t.deg_n)
            .max()
            .unwrap_or(0)
    }

    /// Maximum degree in `t` among non-zero terms.
    pub fn deg_t(&self) -> usize {
        self.terms
            .iter()
            .filter(|t| !t.coeff.is_zero())
            .map(|t| t.deg_t)
            .max()
            .unwrap_or(0)
    }

    /// Collect exact `(m, deg_t)` coefficients of `P(n0 + m, t)`.
    pub fn shifted_map(
        &self,
        n0: usize,
    ) -> Result<BTreeMap<(usize, usize), BigRational>, DeformSeriesError> {
        self.validate()?;
        let mut map: BTreeMap<(usize, usize), BigRational> = BTreeMap::new();
        let sn = BigInt::from(n0);
        for term in &self.terms {
            if term.coeff.is_zero() {
                continue;
            }
            for i in 0..=term.deg_n {
                let cn = binomial_usize(term.deg_n, i) * sn.pow((term.deg_n - i) as u32);
                if cn.is_zero() {
                    continue;
                }
                let contrib = &term.coeff * BigRational::from_integer(cn);
                let entry = map.entry((i, term.deg_t)).or_insert_with(BigRational::zero);
                *entry += contrib;
            }
        }
        map.retain(|_, v| !v.is_zero());
        Ok(map)
    }

    /// Expand `t = k + s` in `Q[s] / (s^(max_s + 1))` (with `max_t = 0`), producing an [`NkBivPoly`].
    pub fn to_nk_biv_poly(&self, max_s: usize) -> Result<NkBivPoly, DeformSeriesError> {
        self.validate()?;
        BivSeries::check_bounds(max_s, 0)?;
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        for term in &self.terms {
            if term.coeff.is_zero() {
                continue;
            }
            let a_max = term.deg_t.min(max_s);
            for a in 0..=a_max {
                let deg_k = term.deg_t - a;
                let contrib =
                    &term.coeff * BigRational::from_integer(binomial_usize(term.deg_t, a));
                if contrib.is_zero() {
                    continue;
                }
                let entry = match map.get_mut(&(term.deg_n, deg_k)) {
                    Some(existing) => existing,
                    None => {
                        map.insert((term.deg_n, deg_k), BivSeries::zero(max_s, 0)?);
                        map.get_mut(&(term.deg_n, deg_k)).ok_or_else(|| {
                            DeformSeriesError::InvalidPoly("missing map entry".into())
                        })?
                    }
                };
                entry.coeffs[a][0] += contrib;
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
        let poly = NkBivPoly {
            max_s,
            max_t: 0,
            terms,
        };
        poly.validate()?;
        Ok(poly)
    }

    fn eval_univariate_t_at_n(&self, n0: usize) -> Result<Vec<BigRational>, DeformSeriesError> {
        self.validate()?;
        let n_big = BigInt::from(n0);
        let mut coeffs = vec![BigRational::zero(); self.deg_t() + 1];
        for term in &self.terms {
            if term.coeff.is_zero() {
                continue;
            }
            let scale = BigRational::from_integer(n_big.pow(term.deg_n as u32));
            coeffs[term.deg_t] += &term.coeff * scale;
        }
        Ok(poly_t_trim(coeffs))
    }
}

/// Univariate polynomial in `t` over `Q`: `coeffs[j]` is the coefficient of `t^j`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TScalarPoly {
    pub coeffs: Vec<BigRational>,
}

impl TScalarPoly {
    /// Validate degree limit and coefficient bit bounds.
    pub fn validate(&self) -> Result<(), DeformSeriesError> {
        if self.coeffs.len() > MAX_NK_DEGREE + 1 {
            return Err(DeformSeriesError::InvalidPoly(format!(
                "univariate t-polynomial length {} exceeds limit {}",
                self.coeffs.len(),
                MAX_NK_DEGREE + 1
            )));
        }
        if self.coeffs.iter().any(|c| !within_bits(c, MAX_CERT_BITS)) {
            return Err(DeformSeriesError::InvalidRational);
        }
        Ok(())
    }

    /// Highest index with a non-zero coefficient, or `0` if identically zero.
    pub fn deg_t(&self) -> usize {
        self.coeffs
            .iter()
            .enumerate()
            .rev()
            .find(|(_, c)| !c.is_zero())
            .map(|(idx, _)| idx)
            .unwrap_or(0)
    }

    /// Return `true` when every coefficient equals zero.
    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(Zero::is_zero)
    }

    /// Evaluate `P(k + s)` in `Q[s] / (s^(max_s + 1))` (with `max_t = 0`).
    pub fn eval_series_at_k_plus_s(
        &self,
        k: usize,
        max_s: usize,
    ) -> Result<BivSeries, DeformSeriesError> {
        self.validate()?;
        BivSeries::check_bounds(max_s, 0)?;
        let k_big = BigInt::from(k);
        let mut out = BivSeries::zero(max_s, 0)?;
        for (j, c) in self.coeffs.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let a_max = j.min(max_s);
            for (a, row) in out.coeffs.iter_mut().enumerate().take(a_max + 1) {
                let scale =
                    BigRational::from_integer(binomial_usize(j, a) * k_big.pow((j - a) as u32));
                row[0] += c * scale;
            }
        }
        Ok(out)
    }

    /// Embed this univariate `t`-polynomial as an [`NtScalarPoly`] with `deg_n = 0`.
    pub fn to_nt_poly(&self) -> NtScalarPoly {
        let terms = self
            .coeffs
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(deg_t, c)| NtScalarTerm {
                deg_n: 0,
                deg_t,
                coeff: c.clone(),
            })
            .collect();
        NtScalarPoly { terms }
    }
}

fn poly_t_trim(mut coeffs: Vec<BigRational>) -> Vec<BigRational> {
    while coeffs.last().is_some_and(Zero::is_zero) {
        coeffs.pop();
    }
    coeffs
}

fn poly_t_shift_plus_one(coeffs: &[BigRational]) -> Vec<BigRational> {
    if coeffs.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigRational::zero(); coeffs.len()];
    for (j, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        for (r, slot) in out.iter_mut().enumerate().take(j + 1) {
            *slot += c * BigRational::from_integer(binomial_usize(j, r));
        }
    }
    poly_t_trim(out)
}

fn poly_t_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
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
    poly_t_trim(out)
}

fn poly_mul_scalar(a: &ScalarNkPoly, b: &ScalarNkPoly) -> ScalarNkPoly {
    let mut out = ScalarNkPoly::new();
    for (&(dn_a, dk_a), ca) in a {
        if ca.is_zero() {
            continue;
        }
        for (&(dn_b, dk_b), cb) in b {
            if cb.is_zero() {
                continue;
            }
            let entry = out
                .entry((dn_a + dn_b, dk_a + dk_b))
                .or_insert_with(BigRational::zero);
            *entry += ca * cb;
        }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

/// Compute an exact sector lower-bound polynomial `Q^lo(m, dk)` on the growing disc
/// `|s| <= eta * K` (`K = k1 + dk, dk >= 0`) such that
/// `|P(n0 + m, K + s)| >= Re(sign * P(n0 + m, K + s)) >= Q^lo(m, dk) > 0`.
fn sector_lower_poly(
    poly: &NtScalarPoly,
    n0: usize,
    k1: usize,
    eta: &BigRational,
    sign: i8,
    label: &str,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let shifted = poly.shifted_map(n0)?;
    let one_plus_eta = BigRational::one() + eta;
    let two = rat_int(2);
    let sign_rat = rat_int(i64::from(sign));
    let k1_big = BigInt::from(k1);
    let mut out = ScalarNkPoly::new();

    for ((m, j), c) in shifted {
        if c.is_zero() {
            continue;
        }
        let factor = &two - one_plus_eta.pow(j as i32);
        if !factor.is_positive() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: (1 + eta)^{j} >= 2 on growing disc"
            )));
        }
        let signed_c = &c * &sign_rat;
        if signed_c.is_negative() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: mixed sign at shifted monomial m^{m} t^{j}"
            )));
        }
        let scaled = signed_c * factor;
        for r in 0..=j {
            let ck = binomial_usize(j, r) * k1_big.pow((j - r) as u32);
            if ck.is_zero() {
                continue;
            }
            let entry = out.entry((m, r)).or_insert_with(BigRational::zero);
            *entry += &scaled * BigRational::from_integer(ck);
        }
    }
    out.retain(|_, v| !v.is_zero());
    if !out.get(&(0, 0)).is_some_and(Signed::is_positive) {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "{label}: growing-disc constant lower bound is not strictly positive"
        )));
    }
    Ok(out)
}

/// Compute an exact sector upper-bound polynomial `P^up(m, dk)` on the growing disc
/// `|s| <= eta * K` (`K = k1 + dk, dk >= 0`) such that
/// `|P(n0 + m, K + s)| <= P^up(m, dk)`.
fn sector_upper_poly(
    poly: &NtScalarPoly,
    n0: usize,
    k1: usize,
    eta: &BigRational,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let shifted = poly.shifted_map(n0)?;
    let one_plus_eta = BigRational::one() + eta;
    let k1_big = BigInt::from(k1);
    let mut out = ScalarNkPoly::new();

    for ((m, j), c) in shifted {
        if c.is_zero() {
            continue;
        }
        let scaled = c.abs() * one_plus_eta.pow(j as i32);
        for r in 0..=j {
            let ck = binomial_usize(j, r) * k1_big.pow((j - r) as u32);
            if ck.is_zero() {
                continue;
            }
            let entry = out.entry((m, r)).or_insert_with(BigRational::zero);
            *entry += &scaled * BigRational::from_integer(ck);
        }
    }
    out.retain(|_, v| !v.is_zero());
    Ok(out)
}

/// Exact untruncated `(m, dk) -> (a -> coeff)` expansion of `P(n0 + m, k0 + dk + s)`.
type ScalarNksMap = BTreeMap<(usize, usize), BTreeMap<usize, BigRational>>;

/// Expand `P(n0 + m, k0 + dk + s)` into exact `(m, dk) -> (a -> coeff)` coefficients
/// without any truncation in `s`.
fn nt_shifted_s_map(
    poly: &NtScalarPoly,
    n0: usize,
    k0: usize,
) -> Result<ScalarNksMap, DeformSeriesError> {
    let shifted = poly.shifted_map(n0)?;
    let k0_big = BigInt::from(k0);
    let mut out = ScalarNksMap::new();
    for ((m, j), c) in shifted {
        if c.is_zero() {
            continue;
        }
        for a in 0..=j {
            let c_ja = binomial_usize(j, a);
            let rem = j - a;
            for dk in 0..=rem {
                let scale_int = &c_ja * binomial_usize(rem, dk) * k0_big.pow((rem - dk) as u32);
                if scale_int.is_zero() {
                    continue;
                }
                let contrib = &c * BigRational::from_integer(scale_int);
                let s_map = out.entry((m, dk)).or_default();
                *s_map.entry(a).or_insert_with(BigRational::zero) += contrib;
            }
        }
    }
    for s_map in out.values_mut() {
        s_map.retain(|_, v| !v.is_zero());
    }
    out.retain(|_, s_map| !s_map.is_empty());
    Ok(out)
}

/// Certify that `poly(n0 + m, k0 + dk)` (at `s = 0`) has uniform non-zero sign (`+1` or `-1`)
/// for all integers `m >= 0, dk >= 0`.
fn certify_nt_uniform_const_sign(
    poly: &NtScalarPoly,
    n0: usize,
    k0: usize,
    label: &str,
) -> Result<i8, DeformSeriesError> {
    let map = nt_shifted_s_map(poly, n0, k0)?;
    let c0 = map
        .get(&(0, 0))
        .and_then(|s_map| s_map.get(&0))
        .cloned()
        .unwrap_or_else(BigRational::zero);
    if c0.is_zero() {
        return Err(DeformSeriesError::DomainPositivityFailed(format!(
            "{label} constant term vanishes at (n={n0}, k={k0})"
        )));
    }
    let sign: i8 = if c0.is_positive() { 1 } else { -1 };
    for ((dn, dk), s_map) in &map {
        if let Some(val) = s_map.get(&0)
            && ((sign > 0 && val.is_negative()) || (sign < 0 && val.is_positive()))
        {
            return Err(DeformSeriesError::DomainPositivityFailed(format!(
                "{label} constant term has mixed sign at monomial n^{dn} k^{dk}"
            )));
        }
    }
    Ok(sign)
}

/// Compute an exact untruncated fixed-disc upper-bound polynomial `P^up(m, dk)` such that
/// `|P(n0 + m, k0 + dk + s)| <= P^up(m, dk)` for all `m, dk >= 0` and `|s| <= r_s`.
fn nt_fixed_disc_upper_poly(
    poly: &NtScalarPoly,
    n0: usize,
    k0: usize,
    r_s: &BigRational,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let map = nt_shifted_s_map(poly, n0, k0)?;
    let mut out = ScalarNkPoly::new();
    for (key, s_map) in map {
        let mut bound = BigRational::zero();
        for (a, c) in s_map {
            if !c.is_zero() {
                bound += c.abs() * r_s.pow(a as i32);
            }
        }
        if !bound.is_zero() {
            out.insert(key, bound);
        }
    }
    Ok(out)
}

/// Compute an exact untruncated fixed-disc lower-bound polynomial `Q^lo(m, dk)` such that
/// `|Q(n0 + m, k0 + dk + s)| >= Q^lo(m, dk) > 0` for all `m, dk >= 0` and `|s| <= r_s`.
fn nt_fixed_disc_lower_poly(
    poly: &NtScalarPoly,
    n0: usize,
    k0: usize,
    r_s: &BigRational,
    sign: i8,
    label: &str,
) -> Result<ScalarNkPoly, DeformSeriesError> {
    let map = nt_shifted_s_map(poly, n0, k0)?;
    let sign_rat = rat_int(i64::from(sign));
    let mut out = ScalarNkPoly::new();
    for (key, s_map) in map {
        let base = s_map
            .get(&0)
            .map(|c| c * &sign_rat)
            .unwrap_or_else(BigRational::zero);
        let mut pert = BigRational::zero();
        for (a, c) in s_map {
            if a == 0 {
                continue;
            }
            if !c.is_zero() {
                pert += c.abs() * r_s.pow(a as i32);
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

/// Verify a [`TailMajorant`] directly from untruncated [`NtScalarPoly`] ratios on `|s| <= s0`.
#[allow(clippy::too_many_arguments)]
fn verify_nt_fixed_disc_majorant(
    p_axis: &NtScalarPoly,
    q_axis: &NtScalarPoly,
    cert_den: &NtScalarPoly,
    n_start: usize,
    k_start: usize,
    q_sign: i8,
    cert_den_sign: i8,
    majorant: &TailMajorant,
    q_label: &str,
) -> Result<(), DeformSeriesError> {
    let (maj_s0, maj_t0) = majorant.polydisc();
    validate_polydisc_radii(maj_s0, maj_t0)?;
    let _ = nt_fixed_disc_lower_poly(
        cert_den,
        n_start,
        k_start,
        maj_s0,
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
            let (tail_n0, tail_k0) = match axis {
                TailAxis::N => {
                    if *start_index < n_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= n_start".into(),
                        ));
                    }
                    (*start_index, k_start)
                }
                TailAxis::K => {
                    if *start_index < k_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= k_start".into(),
                        ));
                    }
                    (n_start, *start_index)
                }
            };
            let _ = nt_fixed_disc_lower_poly(q_axis, n_start, k_start, s0, q_sign, q_label)?;
            let q_lo = nt_fixed_disc_lower_poly(q_axis, tail_n0, tail_k0, s0, q_sign, q_label)?;
            let p_up = nt_fixed_disc_upper_poly(p_axis, tail_n0, tail_k0, s0)?;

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
            let (tail_n0, tail_k0) = match axis {
                TailAxis::N => {
                    if *start_index < n_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= n_start".into(),
                        ));
                    }
                    (*start_index, k_start)
                }
                TailAxis::K => {
                    if *start_index < k_start {
                        return Err(DeformSeriesError::InvalidTailMajorant(
                            "start_index must be >= k_start".into(),
                        ));
                    }
                    (n_start, *start_index)
                }
            };
            let total_shift = start_index
                .checked_add(*shift)
                .and_then(|v| i64::try_from(v).ok())
                .ok_or_else(|| {
                    DeformSeriesError::InvalidTailMajorant(
                        "start_index + shift overflows i64".into(),
                    )
                })?;
            let base_shift = rat_int(total_shift);
            let shifted_minus_alpha = &base_shift - alpha;
            if shifted_minus_alpha.is_negative() {
                return Err(DeformSeriesError::InvalidTailMajorant(
                    "start_index + shift must be >= alpha for Raabe bound".into(),
                ));
            }

            let _ = nt_fixed_disc_lower_poly(q_axis, n_start, k_start, s0, q_sign, q_label)?;
            let q_lo = nt_fixed_disc_lower_poly(q_axis, tail_n0, tail_k0, s0, q_sign, q_label)?;
            let p_up = nt_fixed_disc_upper_poly(p_axis, tail_n0, tail_k0, s0)?;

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

/// Complete certificate for a shift-deformed (`t = k + s`) 2D WZ infinite-sum equality
///
/// `[s^a] sum_{k >= k_start} F(n_start, k + s) = [s^a] sum_{n >= n_start} G(n, k_start + s)`
/// for all `1 <= a <= max_s`,
///
/// where the `s^0` horizontal limit `lim_{K -> inf} sum_{n >= n_start} G(n, K; 0)` may be
/// non-zero (and independent of `s`), while all positive Taylor orders `1 <= a <= max_s`
/// vanish at the horizontal boundary via Cauchy estimates on the growing disc `|s| <= eta * K`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShiftDeformedTwoIndexSumCert {
    pub max_s: usize,
    pub n_start: usize,
    pub k_start: usize,
    pub p_n0: NtScalarPoly,
    pub q_n0: NtScalarPoly,
    pub p_k0: NtScalarPoly,
    pub q_k0: NtScalarPoly,
    pub cert_num0: NtScalarPoly,
    pub cert_den0: NtScalarPoly,
    pub base_f_num: TScalarPoly,
    pub base_f_den: TScalarPoly,
    pub r_s: BigRational,
    pub n_majorant: TailMajorant,
    pub k_majorant: TailMajorant,
    pub growing_disc_eta: BigRational,
    pub growing_disc_k_start: usize,
    pub growing_disc_n_start: usize,
    pub growing_disc_n_ratio: BigRational,
}

/// Structured summary returned by [`verify_shift_deformed_two_index_sum`] when all algebraic,
/// base-ratio, polydisc, and growing-disc Cauchy boundary checks succeed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShiftDeformedTwoIndexSumVerdict {
    pub max_s: usize,
    pub n_start: usize,
    pub k_start: usize,
    pub r_s: BigRational,
    pub growing_disc_eta: BigRational,
    pub growing_disc_k_start: usize,
    pub growing_disc_n_start: usize,
    pub growing_disc_n_ratio: BigRational,
    pub k_decay: VerifiedKDecay,
    pub g_k_growth: Option<i64>,
}

/// Verify a [`ShiftDeformedTwoIndexSumCert`], certifying the unconditional shift-deformed
/// (`t = k + s`) 2D infinite-sum equality
///
/// `[s^a] sum_{k >= k_start} F(n_start, k + s) = [s^a] sum_{n >= n_start} G(n, k_start + s)`
/// for all `1 <= a <= cert.max_s`.
pub fn verify_shift_deformed_two_index_sum(
    cert: &ShiftDeformedTwoIndexSumCert,
) -> Result<ShiftDeformedTwoIndexSumVerdict, DeformSeriesError> {
    // (a) Validate inputs & build DeformedWzCert (max_t = 0) by substituting t = k + s.
    if cert.max_s == 0 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "shift-deformed 2D WZ certificate requires max_s >= 1".into(),
        ));
    }
    BivSeries::check_bounds(cert.max_s, 0)?;

    cert.p_n0.validate()?;
    cert.q_n0.validate()?;
    cert.p_k0.validate()?;
    cert.q_k0.validate()?;
    cert.cert_num0.validate()?;
    cert.cert_den0.validate()?;
    cert.base_f_num.validate()?;
    cert.base_f_den.validate()?;

    let wz_cert = DeformedWzCert {
        max_s: cert.max_s,
        max_t: 0,
        n_start: cert.n_start,
        k_start: cert.k_start,
        p_n: cert.p_n0.to_nk_biv_poly(cert.max_s)?,
        q_n: cert.q_n0.to_nk_biv_poly(cert.max_s)?,
        p_k: cert.p_k0.to_nk_biv_poly(cert.max_s)?,
        q_k: cert.q_k0.to_nk_biv_poly(cert.max_s)?,
        cert_num: cert.cert_num0.to_nk_biv_poly(cert.max_s)?,
        cert_den: cert.cert_den0.to_nk_biv_poly(cert.max_s)?,
        tail_majorant: Some(cert.n_majorant.clone()),
    };
    let (q_n_sign, q_k_sign, cert_den_sign) = verify_deformed_wz_identity_and_signs(&wz_cert)?;

    let quarter = BigRational::new(BigInt::one(), BigInt::from(4));
    validate_polydisc_radii(&cert.r_s, &quarter)?;

    // Require n_majorant to be Geometric along TailAxis::N covering |s| <= r_s.
    let n_maj_start = match &cert.n_majorant {
        TailMajorant::Geometric {
            axis,
            s0,
            start_index,
            ..
        } => {
            if *axis != TailAxis::N {
                return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                    "n_majorant must target TailAxis::N, got {axis:?}"
                )));
            }
            if s0 < &cert.r_s {
                return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                    "n_majorant polydisc must cover declared r_s".into(),
                ));
            }
            *start_index
        }
        TailMajorant::Raabe { .. } => {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                "n_majorant must be a uniform Geometric contraction along TailAxis::N".into(),
            ));
        }
    };
    if n_maj_start < cert.n_start || n_maj_start - cert.n_start > 8 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "n_majorant start_index must satisfy n_start <= n_maj_start <= n_start + 8".into(),
        ));
    }
    verify_nt_fixed_disc_majorant(
        &cert.p_n0,
        &cert.q_n0,
        &cert.cert_den0,
        cert.n_start,
        cert.k_start,
        q_n_sign,
        cert_den_sign,
        &cert.n_majorant,
        "q_n",
    )?;

    // For any vertical transition steps j in n_start..n_maj_start, ensure
    // |p_n0(j, k + s) / q_n0(j, k + s)| = O(1) uniformly in k >= k_start on |s| <= r_s
    // using untruncated fixed-disc bounds.
    for j in cert.n_start..n_maj_start {
        let p_j_up = nt_fixed_disc_upper_poly(&cert.p_n0, j, cert.k_start, &cert.r_s)?;
        let q_j_lo =
            nt_fixed_disc_lower_poly(&cert.q_n0, j, cert.k_start, &cert.r_s, q_n_sign, "q_n(j)")?;
        let p_dk = p_j_up
            .iter()
            .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
            .map(|(&(_, dk), _)| dk)
            .max()
            .unwrap_or(0);
        let q_dk = q_j_lo
            .iter()
            .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
            .map(|(&(_, dk), _)| dk)
            .max()
            .unwrap_or(0);
        if p_dk > q_dk {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "polydisc vertical transition step j={j} has dk degree {p_dk} > {q_dk}"
            )));
        }
    }

    // Require k_majorant to target TailAxis::K and cover |s| <= r_s on the base row n = n_start.
    if cert.k_majorant.axis() != TailAxis::K {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "k_majorant must target TailAxis::K, got {:?}",
            cert.k_majorant.axis()
        )));
    }
    let (k_s0, _) = cert.k_majorant.polydisc();
    if k_s0 < &cert.r_s {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "k_majorant polydisc must cover declared r_s".into(),
        ));
    }
    let q_k0_n0 = cert.q_k0.eval_univariate_t_at_n(cert.n_start)?;
    let p_k0_n0 = cert.p_k0.eval_univariate_t_at_n(cert.n_start)?;
    let p_k_base_nt = TScalarPoly {
        coeffs: p_k0_n0.clone(),
    }
    .to_nt_poly();
    let q_k_base_nt = TScalarPoly {
        coeffs: q_k0_n0.clone(),
    }
    .to_nt_poly();
    let q_k_base_sign =
        certify_nt_uniform_const_sign(&q_k_base_nt, 0, cert.k_start, "q_k(n_start)")?;
    verify_nt_fixed_disc_majorant(
        &p_k_base_nt,
        &q_k_base_nt,
        &cert.cert_den0,
        cert.n_start,
        cert.k_start,
        q_k_base_sign,
        cert_den_sign,
        &cert.k_majorant,
        "q_k(n_start)",
    )?;

    // Certify strict untruncated polydisc non-vanishing on |s| <= r_s for q_n0, q_k0, cert_den0,
    // and base_f_den.
    let _ = nt_fixed_disc_lower_poly(
        &cert.q_n0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        q_n_sign,
        "q_n",
    )?;
    let _ = nt_fixed_disc_lower_poly(
        &cert.q_k0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        q_k_sign,
        "q_k",
    )?;
    let _ = nt_fixed_disc_lower_poly(
        &cert.cert_den0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        cert_den_sign,
        "cert_den",
    )?;
    let bf_den_nt = cert.base_f_den.to_nt_poly();
    let bf_den_sign = certify_nt_uniform_const_sign(&bf_den_nt, 0, cert.k_start, "base_f_den")?;
    let _ = nt_fixed_disc_lower_poly(
        &bf_den_nt,
        0,
        cert.k_start,
        &cert.r_s,
        bf_den_sign,
        "base_f_den",
    )?;

    // (b) Base-F horizontal ratio binding in Q[t]:
    // base_f_num(t + 1) * base_f_den(t) * q_k0(n_start, t)
    //   == base_f_num(t) * base_f_den(t + 1) * p_k0(n_start, t).
    if cert.base_f_den.is_zero() {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "base_f_den must be non-zero".into(),
        ));
    }
    let bf_num_t = poly_t_trim(cert.base_f_num.coeffs.clone());
    let bf_den_t = poly_t_trim(cert.base_f_den.coeffs.clone());
    let bf_num_t1 = poly_t_shift_plus_one(&bf_num_t);
    let bf_den_t1 = poly_t_shift_plus_one(&bf_den_t);
    let lhs_t = poly_t_mul(&poly_t_mul(&bf_num_t1, &bf_den_t), &q_k0_n0);
    let rhs_t = poly_t_mul(&poly_t_mul(&bf_num_t, &bf_den_t1), &p_k0_n0);
    if lhs_t != rhs_t {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "base_f horizontal ratio binding failed in Q[t]".into(),
        ));
    }

    // (c) Growing-disc sector bounds on |s| <= eta * K (K = K1 + dk, dk >= 0).
    let half = BigRational::new(BigInt::one(), BigInt::from(2));
    if !within_bits(&cert.growing_disc_eta, MAX_CERT_BITS)
        || !within_bits(&cert.growing_disc_n_ratio, MAX_CERT_BITS)
    {
        return Err(DeformSeriesError::InvalidRational);
    }
    if !cert.growing_disc_eta.is_positive() || cert.growing_disc_eta >= half {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "growing_disc_eta must satisfy 0 < eta < 1/2".into(),
        ));
    }
    let k1 = cert.growing_disc_k_start;
    if k1 < cert.k_start.max(1) {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "growing_disc_k_start must be >= max(k_start, 1)".into(),
        ));
    }
    let n1 = cert.growing_disc_n_start;
    if n1 < cert.n_start || n1 - cert.n_start > 8 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "growing_disc_n_start must satisfy n_start <= n1 <= n_start + 8".into(),
        ));
    }
    if !cert.growing_disc_n_ratio.is_positive() || cert.growing_disc_n_ratio >= BigRational::one() {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "growing_disc_n_ratio must satisfy 0 < r_N < 1".into(),
        ));
    }

    let bf_den_lo = sector_lower_poly(
        &bf_den_nt,
        0,
        k1,
        &cert.growing_disc_eta,
        bf_den_sign,
        "base_f_den",
    )?;
    let _ = sector_lower_poly(
        &cert.q_n0,
        cert.n_start,
        k1,
        &cert.growing_disc_eta,
        q_n_sign,
        "q_n0",
    )?;
    let cert_den_lo = sector_lower_poly(
        &cert.cert_den0,
        cert.n_start,
        k1,
        &cert.growing_disc_eta,
        cert_den_sign,
        "cert_den0",
    )?;

    // Uniform vertical contraction for n >= n1 on |s| <= eta * K.
    let q_n1_lo = sector_lower_poly(
        &cert.q_n0,
        n1,
        k1,
        &cert.growing_disc_eta,
        q_n_sign,
        "q_n0(n1)",
    )?;
    let p_n1_up = sector_upper_poly(&cert.p_n0, n1, k1, &cert.growing_disc_eta)?;
    let mut margin = ScalarNkPoly::new();
    scalar_add_scaled(&mut margin, &q_n1_lo, &cert.growing_disc_n_ratio);
    scalar_add_scaled(&mut margin, &p_n1_up, &rat_int(-1));
    for ((dn, dk), val) in &margin {
        if val.is_negative() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "growing-disc vertical contraction fails at monomial dn^{dn} dk^{dk}"
            )));
        }
    }

    // Transition indices j in n_start..n1: ensure |p_n0(j, K+s) / q_n0(j, K+s)| = O(1) in K.
    for j in cert.n_start..n1 {
        let p_j_up = sector_upper_poly(&cert.p_n0, j, k1, &cert.growing_disc_eta)?;
        let q_j_lo = sector_lower_poly(
            &cert.q_n0,
            j,
            k1,
            &cert.growing_disc_eta,
            q_n_sign,
            "q_n0(j)",
        )?;
        let p_dk = p_j_up
            .iter()
            .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
            .map(|(&(_, dk), _)| dk)
            .max()
            .unwrap_or(0);
        let q_dk = q_j_lo
            .iter()
            .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
            .map(|(&(_, dk), _)| dk)
            .max()
            .unwrap_or(0);
        if p_dk > q_dk {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "growing-disc transition step j={j} has dk degree {p_dk} > {q_dk}"
            )));
        }
    }

    // Uniform dk-growth of (base_f_num * cert_num0) / (base_f_den * cert_den0) <= 0 on |s| <= eta * K.
    let bf_num_up =
        sector_upper_poly(&cert.base_f_num.to_nt_poly(), 0, k1, &cert.growing_disc_eta)?;
    let cert_num_up = sector_upper_poly(&cert.cert_num0, cert.n_start, k1, &cert.growing_disc_eta)?;
    let num_up = poly_mul_scalar(&bf_num_up, &cert_num_up);
    let den_lo = poly_mul_scalar(&bf_den_lo, &cert_den_lo);
    let den_k_deg_at_n0 = den_lo
        .iter()
        .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
        .map(|(&(_, dk), _)| dk)
        .max()
        .unwrap_or(0);
    let den_k_deg_all = den_lo
        .iter()
        .filter(|&(_, v)| v.is_positive())
        .map(|(&(_, dk), _)| dk)
        .max()
        .unwrap_or(0);
    let g_k_growth = num_up
        .iter()
        .filter(|&(_, v)| v.is_positive())
        .map(|(&(dn, dk), _)| {
            let den_deg = if dn == 0 {
                den_k_deg_at_n0
            } else {
                den_k_deg_all
            };
            dk as i64 - den_deg as i64
        })
        .max();
    if g_k_growth.unwrap_or(0) > 0 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "growing-disc G(n, K; s) has positive dk-growth {:?} > 0",
            g_k_growth
        )));
    }

    let k_decay = match &cert.k_majorant {
        TailMajorant::Geometric {
            ratio, start_index, ..
        } => VerifiedKDecay::Geometric {
            ratio: ratio.clone(),
            start_index: *start_index,
        },
        TailMajorant::Raabe {
            alpha,
            shift,
            start_index,
            ..
        } => VerifiedKDecay::Raabe {
            alpha: alpha.clone(),
            shift: *shift,
            start_index: *start_index,
            horizontal_decay_margin: None,
        },
    };

    Ok(ShiftDeformedTwoIndexSumVerdict {
        max_s: cert.max_s,
        n_start: cert.n_start,
        k_start: cert.k_start,
        r_s: cert.r_s.clone(),
        growing_disc_eta: cert.growing_disc_eta.clone(),
        growing_disc_k_start: cert.growing_disc_k_start,
        growing_disc_n_start: cert.growing_disc_n_start,
        growing_disc_n_ratio: cert.growing_disc_n_ratio.clone(),
        k_decay,
        g_k_growth,
    })
}

/// Maximum number of linear factors permitted in one [`FactoredNtPoly`].
pub const MAX_LINEAR_FACTORS: usize = 32;
/// Maximum cutoff `N_0` permitted in a [`SaddleShiftDeformedWzCert`].
pub const MAX_SADDLE_N0: usize = 64;
const MAX_SADDLE_BOXES: usize = 1024;
const MAX_SADDLE_DEPTH: usize = 14;

/// Exact linear factor `(alpha * n + beta * t + gamma)^power` in `Q[n, t]`,
/// with `alpha >= 0`, `beta >= 0`, `power >= 1`, and strict positivity on
/// `n >= n_start, t >= k_start`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinearNtFactor {
    pub alpha: BigRational,
    pub beta: BigRational,
    pub gamma: BigRational,
    pub power: usize,
}

/// Exact positive linear factorization `coeff * prod_i (alpha_i * n + beta_i * t + gamma_i)^(power_i)`
/// witnessing exact polynomial equality in `Q[n, t]` (or `Q[t]` when every `alpha_i == 0`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FactoredNtPoly {
    pub coeff: BigRational,
    pub factors: Vec<LinearNtFactor>,
}

/// Certificate for a diagonal-saddle / bell-curve shift-deformed (`t = k + s`) 2D WZ
/// infinite-sum equality for **positive Taylor orders `1 <= a <= max_s` ONLY** (never `a = 0`):
///
/// `[s^a] sum_{k >= k_start} F(n_start, k + s) = [s^a] sum_{n >= n_start} G(n, k_start + s)`.
///
/// Unlike [`ShiftDeformedTwoIndexSumCert`], this verifier does not require uniform contraction
/// along `n -> inf` for all `k`; instead it certifies:
/// 1. Exact cleared WZ identity, base-row horizontal ratio binding, base-row `k_majorant`
///    convergence, untruncated fixed-disc denominator non-vanishing on `|s| <= r_s < 1/2`,
///    and fixed-`n` horizontal boundary vanishing `lim_{K -> inf} G(n, K + s) = 0`.
/// 2. Fixed-column vertical geometric contraction at `k = k_start` (`n >= n_col_maj`) on
///    `|s| <= r_s`, guaranteeing uniform analytic convergence of `sum_{n >= n_start} G(n, k_start + s)`,
///    analyticity of `S_inf(s) = lim_{N -> inf} S_N(s)` on `|s| < r_s`, and uniform boundedness
///    `|S_N(0)| <= B < inf`.
/// 3. Exact positive linear factorizations of `p_n0, q_n0, base_f_num, base_f_den`, constant
///    sign of `F(N, t)` on `N >= n_start, t >= k_start`, and pure-`BigRational` bell-curve
///    unimodality + curvature bounds proving `|S_N(s) - S_N(0)| <= 2 * sup_{t >= k_start} |F(N, t)|
///    = O(N^(-1/2)) -> 0` for all real `s in [0, r_s]`, closing `S_inf(s) == S_inf(0)` on `|s| < r_s`
///    by the analytic Identity Theorem.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SaddleShiftDeformedWzCert {
    pub max_s: usize,
    pub n_start: usize,
    pub k_start: usize,
    pub p_n0: NtScalarPoly,
    pub q_n0: NtScalarPoly,
    pub p_k0: NtScalarPoly,
    pub q_k0: NtScalarPoly,
    pub cert_num0: NtScalarPoly,
    pub cert_den0: NtScalarPoly,
    pub base_f_num: TScalarPoly,
    pub base_f_den: TScalarPoly,
    pub r_s: BigRational,
    pub k_majorant: TailMajorant,
    pub n_col_maj: usize,
    pub col_n_ratio: BigRational,
    pub p_n0_factors: FactoredNtPoly,
    pub q_n0_factors: FactoredNtPoly,
    pub base_f_num_factors: FactoredNtPoly,
    pub base_f_den_factors: FactoredNtPoly,
    pub lambda_1: BigRational,
    pub lambda_2: BigRational,
    pub lambda_split: BigRational,
    pub n0: usize,
    pub c_curv: BigRational,
}

/// Verified verdict returned by [`verify_saddle_shift_deformed_two_index_sum`].
///
/// Carries [`EvidenceLevel::Proved`] strictly for positive Taylor orders `1 <= a <= max_s`
/// (never `a = 0`, because `S_inf(0)` may be a non-zero constant such as `1` for `Dougall (4, 1, 1, 1)`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SaddleShiftDeformedWzVerdict {
    pub evidence: EvidenceLevel,
    pub max_s: usize,
    pub n_start: usize,
    pub k_start: usize,
    pub r_s: BigRational,
    pub n_col_maj: usize,
    pub col_n_ratio: BigRational,
    pub lambda_1: BigRational,
    pub lambda_2: BigRational,
    pub lambda_split: BigRational,
    pub n0: usize,
    pub c_curv: BigRational,
    pub f_sign: i8,
    pub k_decay: VerifiedKDecay,
}

#[derive(Clone, Debug)]
struct MonicTFactor {
    ah: BigRational,
    gh: BigRational,
    weight: BigRational,
    weight_i64: i64,
}

fn nt_poly_canonical_map(poly: &NtScalarPoly) -> Result<ScalarNkPoly, DeformSeriesError> {
    poly.validate()?;
    let mut map = ScalarNkPoly::new();
    for term in &poly.terms {
        if !term.coeff.is_zero() {
            *map.entry((term.deg_n, term.deg_t))
                .or_insert_with(BigRational::zero) += &term.coeff;
        }
    }
    map.retain(|_, v| !v.is_zero());
    Ok(map)
}

fn verify_and_extract_linear_factors(
    factored: &FactoredNtPoly,
    target: &NtScalarPoly,
    n_start: usize,
    k_start: usize,
    require_pure_t: bool,
    label: &str,
) -> Result<(i8, usize, Vec<MonicTFactor>), DeformSeriesError> {
    if !within_bits(&factored.coeff, MAX_CERT_BITS) {
        return Err(DeformSeriesError::InvalidRational);
    }
    if factored.coeff.is_zero() {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "{label}: scalar factor coeff must be non-zero"
        )));
    }
    if factored.factors.len() > MAX_LINEAR_FACTORS {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "{label}: factor count {} exceeds limit {MAX_LINEAR_FACTORS}",
            factored.factors.len()
        )));
    }

    let n_start_rat =
        rat_int(i64::try_from(n_start).map_err(|_| {
            DeformSeriesError::InvalidTwoIndexBoundary("n_start overflows i64".into())
        })?);
    let k_start_rat =
        rat_int(i64::try_from(k_start).map_err(|_| {
            DeformSeriesError::InvalidTwoIndexBoundary("k_start overflows i64".into())
        })?);

    let mut total_deg_n: usize = 0;
    let mut total_deg_t: usize = 0;
    let mut expanded = ScalarNkPoly::new();
    expanded.insert((0, 0), factored.coeff.clone());
    let mut monic_t_factors = Vec::new();

    for (idx, fac) in factored.factors.iter().enumerate() {
        if !within_bits(&fac.alpha, MAX_CERT_BITS)
            || !within_bits(&fac.beta, MAX_CERT_BITS)
            || !within_bits(&fac.gamma, MAX_CERT_BITS)
        {
            return Err(DeformSeriesError::InvalidRational);
        }
        if fac.power == 0 || fac.power > MAX_NK_DEGREE {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: factor {idx} power {} must be in 1..={MAX_NK_DEGREE}",
                fac.power
            )));
        }
        if fac.alpha.is_negative() || fac.beta.is_negative() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: factor {idx} must have alpha >= 0 and beta >= 0"
            )));
        }
        if require_pure_t && !fac.alpha.is_zero() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: factor {idx} must have alpha == 0 for pure-t polynomial"
            )));
        }
        let val_start = &fac.alpha * &n_start_rat + &fac.beta * &k_start_rat + &fac.gamma;
        if !val_start.is_positive() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: factor {idx} is not strictly positive at (n_start={n_start}, k_start={k_start})"
            )));
        }

        if !fac.alpha.is_zero() {
            total_deg_n = total_deg_n.saturating_add(fac.power);
        }
        if !fac.beta.is_zero() {
            total_deg_t = total_deg_t.saturating_add(fac.power);
            let ah = &fac.alpha / &fac.beta;
            let gh = (&fac.alpha * &n_start_rat + &fac.gamma) / &fac.beta;
            let weight_i64 = i64::try_from(fac.power).map_err(|_| {
                DeformSeriesError::InvalidTwoIndexBoundary("factor power overflows i64".into())
            })?;
            monic_t_factors.push(MonicTFactor {
                ah,
                gh,
                weight: rat_int(weight_i64),
                weight_i64,
            });
        }
        if total_deg_n > MAX_NK_DEGREE || total_deg_t > MAX_NK_DEGREE {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: expanded degree ({total_deg_n}, {total_deg_t}) exceeds limit {MAX_NK_DEGREE}"
            )));
        }

        let mut lin = ScalarNkPoly::new();
        if !fac.alpha.is_zero() {
            lin.insert((1, 0), fac.alpha.clone());
        }
        if !fac.beta.is_zero() {
            lin.insert((0, 1), fac.beta.clone());
        }
        if !fac.gamma.is_zero() {
            lin.insert((0, 0), fac.gamma.clone());
        }
        for _ in 0..fac.power {
            expanded = poly_mul_scalar(&expanded, &lin);
        }
    }

    let target_map = nt_poly_canonical_map(target)?;
    if expanded != target_map {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "{label}: linear factorization does not match exact polynomial in Q[n, t]"
        )));
    }
    let sign = if factored.coeff.is_positive() { 1 } else { -1 };
    Ok((sign, total_deg_t, monic_t_factors))
}

/// Verify fixed-column vertical geometric contraction `|p_n0(n_col + m, k_start + s)| <= rho_0 * |q_n0(n_col + m, k_start + s)|`
/// for all integers `m >= 0` and complex `|s| <= r_s` using exact untruncated fixed-disc bounds.
fn verify_fixed_column_contraction(
    p_n0: &NtScalarPoly,
    q_n0: &NtScalarPoly,
    n_col_maj: usize,
    k_start: usize,
    r_s: &BigRational,
    q_n_sign: i8,
    col_n_ratio: &BigRational,
) -> Result<(), DeformSeriesError> {
    let p_map = nt_shifted_s_map(p_n0, n_col_maj, k_start)?;
    let q_map = nt_shifted_s_map(q_n0, n_col_maj, k_start)?;
    let sign_rat = rat_int(i64::from(q_n_sign));

    let mut p_col_up: BTreeMap<usize, BigRational> = BTreeMap::new();
    for ((dn, dk), s_map) in p_map {
        if dk != 0 {
            continue;
        }
        let mut bound = BigRational::zero();
        for (a, c) in s_map {
            if !c.is_zero() {
                bound += c.abs() * r_s.pow(a as i32);
            }
        }
        if !bound.is_zero() {
            *p_col_up.entry(dn).or_insert_with(BigRational::zero) += bound;
        }
    }

    let mut q_col_lo: BTreeMap<usize, BigRational> = BTreeMap::new();
    for ((dn, dk), s_map) in q_map {
        if dk != 0 {
            continue;
        }
        let base = s_map
            .get(&0)
            .map(|c| c * &sign_rat)
            .unwrap_or_else(BigRational::zero);
        let mut pert = BigRational::zero();
        for (a, c) in s_map {
            if a == 0 {
                continue;
            }
            if !c.is_zero() {
                pert += c.abs() * r_s.pow(a as i32);
            }
        }
        let lo = base - pert;
        if lo.is_negative() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "fixed-column q_n0 lower bound becomes negative at n^{dn} along k={k_start}"
            )));
        }
        if !lo.is_zero() {
            q_col_lo.insert(dn, lo);
        }
    }

    if !q_col_lo.get(&0).is_some_and(Signed::is_positive) {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "fixed-column q_n0 constant lower bound is not strictly positive at k={k_start}"
        )));
    }

    let max_dn = p_col_up
        .keys()
        .chain(q_col_lo.keys())
        .copied()
        .max()
        .unwrap_or(0);
    for dn in 0..=max_dn {
        let p_val = p_col_up.get(&dn).cloned().unwrap_or_else(BigRational::zero);
        let q_val = q_col_lo.get(&dn).cloned().unwrap_or_else(BigRational::zero);
        if col_n_ratio * &q_val < p_val {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "fixed-column vertical contraction fails at monomial n^{dn} along k={k_start}"
            )));
        }
    }
    Ok(())
}

/// Non-uniform dyadic mesh on `[0, 1]` refined near `0` for exact convexity-guaranteed
/// midpoint (lower) and trapezoid (upper) quadrature of `1 / (slope * tau + c)`.
fn saddle_tau_grid() -> Vec<BigRational> {
    const NODES: &[(i64, i64)] = &[
        (0, 1),
        (1, 128),
        (1, 64),
        (3, 128),
        (1, 32),
        (3, 64),
        (1, 16),
        (3, 32),
        (1, 8),
        (3, 16),
        (1, 4),
        (5, 16),
        (3, 8),
        (7, 16),
        (1, 2),
        (5, 8),
        (3, 4),
        (7, 8),
        (1, 1),
    ];
    NODES
        .iter()
        .map(|&(n, d)| BigRational::new(BigInt::from(n), BigInt::from(d)))
        .collect()
}

/// Exact `BigRational` lower and upper bounds on `int_0^1 1 / (slope * tau + c) dtau`
/// for `c in [c_lo, c_hi]` (`c_lo > 0`, `slope >= 0`), using midpoint (lower) and trapezoid
/// (upper) rules on `grid` (exact because `tau -> 1 / (slope * tau + c)` is strictly convex).
fn int_inv_linear_bounds(
    grid: &[BigRational],
    slope: &BigRational,
    c_lo: &BigRational,
    c_hi: &BigRational,
) -> (BigRational, BigRational) {
    let two = rat_int(2);
    let one = BigRational::one();
    let mut lo = BigRational::zero();
    let mut hi = BigRational::zero();
    for win in grid.windows(2) {
        let a = &win[0];
        let b = &win[1];
        let h = b - a;
        let mid = (a + b) / &two;
        lo += &h / (slope * mid + c_hi);
        let fa = &one / (slope * a + c_lo);
        let fb = &one / (slope * b + c_lo);
        hi += &h * (fa + fb) / &two;
    }
    (lo, hi)
}

fn signed_prod_bounds(
    val: &BigRational,
    lo: &BigRational,
    hi: &BigRational,
) -> (BigRational, BigRational) {
    if val.is_negative() {
        (val * hi, val * lo)
    } else {
        (val * lo, val * hi)
    }
}

fn adaptive_certify_1d<F>(
    lo_x: BigRational,
    hi_x: BigRational,
    check: F,
    label: &str,
) -> Result<(), DeformSeriesError>
where
    F: Fn(&BigRational, &BigRational) -> bool,
{
    let two = rat_int(2);
    let mut stack = vec![(lo_x, hi_x, 0usize)];
    let mut visited = 0usize;
    while let Some((a, b, depth)) = stack.pop() {
        visited += 1;
        if visited > MAX_SADDLE_BOXES {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: exceeded adaptive box budget ({MAX_SADDLE_BOXES})"
            )));
        }
        if check(&a, &b) {
            continue;
        }
        if depth >= MAX_SADDLE_DEPTH {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: failed to certify interval [{a}, {b}] within depth {MAX_SADDLE_DEPTH}"
            )));
        }
        let mid = (&a + &b) / &two;
        stack.push((mid.clone(), b, depth + 1));
        stack.push((a, mid, depth + 1));
    }
    Ok(())
}

fn adaptive_certify_2d<S, F>(
    x0: BigRational,
    x1: BigRational,
    y0: BigRational,
    y1: BigRational,
    skip: S,
    check: F,
    label: &str,
) -> Result<(), DeformSeriesError>
where
    S: Fn(&BigRational, &BigRational, &BigRational, &BigRational) -> bool,
    F: Fn(&BigRational, &BigRational, &BigRational, &BigRational) -> bool,
{
    let two = rat_int(2);
    let mut stack = vec![(x0, x1, y0, y1, 0usize)];
    let mut visited = 0usize;
    while let Some((xa, xb, ya, yb, depth)) = stack.pop() {
        if skip(&xa, &xb, &ya, &yb) {
            continue;
        }
        visited += 1;
        if visited > MAX_SADDLE_BOXES {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: exceeded adaptive box budget ({MAX_SADDLE_BOXES})"
            )));
        }
        if check(&xa, &xb, &ya, &yb) {
            continue;
        }
        if depth >= MAX_SADDLE_DEPTH {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "{label}: failed to certify box [{xa}, {xb}] x [{ya}, {yb}] within depth {MAX_SADDLE_DEPTH}"
            )));
        }
        if depth.is_multiple_of(2) {
            let xm = (&xa + &xb) / &two;
            stack.push((xm.clone(), xb, ya.clone(), yb.clone(), depth + 1));
            stack.push((xa, xm, ya, yb, depth + 1));
        } else {
            let ym = (&ya + &yb) / &two;
            stack.push((xa.clone(), xb.clone(), ym.clone(), yb, depth + 1));
            stack.push((xa, xb, ya, ym, depth + 1));
        }
    }
    Ok(())
}

/// Exact `(lo, hi)` bounds on `g_N'(u * N)` valid for all `N` with `1 / N in [el, er]`.
/// Returns `None` if any denominator lower bound is non-positive.
#[allow(clippy::too_many_arguments)]
fn saddle_d1_bounds_at_u(
    u: &BigRational,
    el: &BigRational,
    er: &BigRational,
    n_start_rat: &BigRational,
    grid: &[BigRational],
    bf_num: &[MonicTFactor],
    bf_den: &[MonicTFactor],
    pn: &[MonicTFactor],
    qn: &[MonicTFactor],
) -> Option<(BigRational, BigRational)> {
    let one = BigRational::one();
    let two = rat_int(2);
    let four = rat_int(4);
    let m_lo = &one - n_start_rat * er;
    let m_hi = &one - n_start_rat * el;
    if !m_lo.is_positive() {
        return None;
    }
    let eps_m_lo = el / &m_hi;
    let eps_m_hi = er / &m_lo;

    let mut lo = BigRational::zero();
    let mut hi = BigRational::zero();

    for fac in bf_num {
        let (g_lo, g_hi) = signed_prod_bounds(&fac.gh, el, er);
        let d_lo = u + g_lo;
        let d_hi = u + g_hi;
        if !d_lo.is_positive() {
            return None;
        }
        lo += &fac.weight * (el / &d_hi);
        hi += &fac.weight * (er / &d_lo);
    }
    for fac in bf_den {
        let (g_lo, g_hi) = signed_prod_bounds(&fac.gh, el, er);
        let d_lo = u + g_lo;
        let d_hi = u + g_hi;
        if !d_lo.is_positive() {
            return None;
        }
        lo -= &fac.weight * (er / &d_lo);
        hi -= &fac.weight * (el / &d_hi);
    }

    for (sign, facs) in [(1i8, pn), (-1i8, qn)] {
        for fac in facs {
            let (g_lo, g_hi) = signed_prod_bounds(&fac.gh, el, er);
            let num_lo = u + g_lo;
            let num_hi = u + g_hi;
            if !num_lo.is_positive() {
                return None;
            }
            let (s_lo, s_hi) = if fac.ah.is_zero() {
                (&m_lo / &num_hi, &m_hi / &num_lo)
            } else {
                let c_lo = &num_lo / &m_hi;
                let c_hi = &num_hi / &m_lo;
                if !c_lo.is_positive() {
                    return None;
                }
                let (int_lo, int_hi) = int_inv_linear_bounds(grid, &fac.ah, &c_lo, &c_hi);
                let em1_lo = &fac.ah * &eps_m_lo / (&two * &c_hi * (&fac.ah + &c_hi));
                let em1_hi = &fac.ah * &eps_m_hi / (&two * &c_lo * (&fac.ah + &c_lo));
                let em2_hi = &fac.ah * &eps_m_hi * &eps_m_hi / (&four * &c_lo * &c_lo);
                (int_lo + em1_lo, int_hi + em1_hi + em2_hi)
            };
            if sign > 0 {
                lo += &fac.weight * s_lo;
                hi += &fac.weight * s_hi;
            } else {
                lo -= &fac.weight * s_hi;
                hi -= &fac.weight * s_lo;
            }
        }
    }
    Some((lo, hi))
}

/// Verify a [`SaddleShiftDeformedWzCert`], certifying the unconditional shift-deformed
/// (`t = k + s`) 2D infinite-sum equality strictly for positive Taylor orders `1 <= a <= max_s`:
///
/// `[s^a] sum_{k >= k_start} F(n_start, k + s) = [s^a] sum_{n >= n_start} G(n, k_start + s)`.
///
/// Returns [`EvidenceLevel::Proved`] on success. Never certifies `a = 0`, because
/// `S_inf(0) = lim_{N -> inf} sum_{k >= k_start} F(N, k)` may be a non-zero constant
/// (for example `1` for positive-step `Dougall (4, 1, 1, 1)`).
pub fn verify_saddle_shift_deformed_two_index_sum(
    cert: &SaddleShiftDeformedWzCert,
) -> Result<SaddleShiftDeformedWzVerdict, DeformSeriesError> {
    // 1. Input validation, cleared WZ algebraic identity, signs, base-row convergence,
    //    untruncated fixed-disc non-vanishing, and base_f horizontal ratio binding.
    if cert.max_s == 0 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "saddle shift-deformed WZ certificate proves positive orders 1 <= a <= max_s only (max_s must be >= 1)".into(),
        ));
    }
    BivSeries::check_bounds(cert.max_s, 0)?;

    cert.p_n0.validate()?;
    cert.q_n0.validate()?;
    cert.p_k0.validate()?;
    cert.q_k0.validate()?;
    cert.cert_num0.validate()?;
    cert.cert_den0.validate()?;
    cert.base_f_num.validate()?;
    cert.base_f_den.validate()?;

    let wz_cert = DeformedWzCert {
        max_s: cert.max_s,
        max_t: 0,
        n_start: cert.n_start,
        k_start: cert.k_start,
        p_n: cert.p_n0.to_nk_biv_poly(cert.max_s)?,
        q_n: cert.q_n0.to_nk_biv_poly(cert.max_s)?,
        p_k: cert.p_k0.to_nk_biv_poly(cert.max_s)?,
        q_k: cert.q_k0.to_nk_biv_poly(cert.max_s)?,
        cert_num: cert.cert_num0.to_nk_biv_poly(cert.max_s)?,
        cert_den: cert.cert_den0.to_nk_biv_poly(cert.max_s)?,
        tail_majorant: Some(cert.k_majorant.clone()),
    };
    let (q_n_sign, q_k_sign, cert_den_sign) = verify_deformed_wz_identity_and_signs(&wz_cert)?;

    let quarter = BigRational::new(BigInt::one(), BigInt::from(4));
    validate_polydisc_radii(&cert.r_s, &quarter)?;

    if cert.k_majorant.axis() != TailAxis::K {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "k_majorant must target TailAxis::K, got {:?}",
            cert.k_majorant.axis()
        )));
    }
    let (k_s0, _) = cert.k_majorant.polydisc();
    if k_s0 < &cert.r_s {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "k_majorant polydisc must cover declared r_s".into(),
        ));
    }

    let q_k0_n0 = cert.q_k0.eval_univariate_t_at_n(cert.n_start)?;
    let p_k0_n0 = cert.p_k0.eval_univariate_t_at_n(cert.n_start)?;
    let p_k_base_nt = TScalarPoly {
        coeffs: p_k0_n0.clone(),
    }
    .to_nt_poly();
    let q_k_base_nt = TScalarPoly {
        coeffs: q_k0_n0.clone(),
    }
    .to_nt_poly();
    let q_k_base_sign =
        certify_nt_uniform_const_sign(&q_k_base_nt, 0, cert.k_start, "q_k(n_start)")?;
    verify_nt_fixed_disc_majorant(
        &p_k_base_nt,
        &q_k_base_nt,
        &cert.cert_den0,
        cert.n_start,
        cert.k_start,
        q_k_base_sign,
        cert_den_sign,
        &cert.k_majorant,
        "q_k(n_start)",
    )?;

    // Untruncated fixed-disc non-vanishing on |s| <= r_s for all n >= n_start, k >= k_start.
    let _ = nt_fixed_disc_lower_poly(
        &cert.q_n0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        q_n_sign,
        "q_n",
    )?;
    let _ = nt_fixed_disc_lower_poly(
        &cert.q_k0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        q_k_sign,
        "q_k",
    )?;
    let cert_den_lo = nt_fixed_disc_lower_poly(
        &cert.cert_den0,
        cert.n_start,
        cert.k_start,
        &cert.r_s,
        cert_den_sign,
        "cert_den",
    )?;
    let bf_den_nt = cert.base_f_den.to_nt_poly();
    let bf_den_sign = certify_nt_uniform_const_sign(&bf_den_nt, 0, cert.k_start, "base_f_den")?;
    let _ = nt_fixed_disc_lower_poly(
        &bf_den_nt,
        0,
        cert.k_start,
        &cert.r_s,
        bf_den_sign,
        "base_f_den",
    )?;

    // Base-F horizontal ratio binding in Q[t].
    if cert.base_f_num.is_zero() || cert.base_f_den.is_zero() {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "base_f_num and base_f_den must be non-zero".into(),
        ));
    }
    let bf_num_t = poly_t_trim(cert.base_f_num.coeffs.clone());
    let bf_den_t = poly_t_trim(cert.base_f_den.coeffs.clone());
    let bf_num_t1 = poly_t_shift_plus_one(&bf_num_t);
    let bf_den_t1 = poly_t_shift_plus_one(&bf_den_t);
    let lhs_t = poly_t_mul(&poly_t_mul(&bf_num_t1, &bf_den_t), &q_k0_n0);
    let rhs_t = poly_t_mul(&poly_t_mul(&bf_num_t, &bf_den_t1), &p_k0_n0);
    if lhs_t != rhs_t {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "base_f horizontal ratio binding failed in Q[t]".into(),
        ));
    }

    // 2. Fixed-column vertical geometric contraction at k = k_start on |s| <= r_s.
    if cert.n_col_maj < cert.n_start || cert.n_col_maj - cert.n_start > 8 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "n_col_maj must satisfy n_start <= n_col_maj <= n_start + 8".into(),
        ));
    }
    if !within_bits(&cert.col_n_ratio, MAX_CERT_BITS)
        || !cert.col_n_ratio.is_positive()
        || cert.col_n_ratio >= BigRational::one()
    {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "col_n_ratio must satisfy 0 < rho_0 < 1".into(),
        ));
    }
    verify_fixed_column_contraction(
        &cert.p_n0,
        &cert.q_n0,
        cert.n_col_maj,
        cert.k_start,
        &cert.r_s,
        q_n_sign,
        &cert.col_n_ratio,
    )?;

    // 3. Exact positive linear factorizations & constant sign of F(N, t) on N >= n_start, t >= k_start.
    let (pn_sign, pn_deg_t, pn_facs) = verify_and_extract_linear_factors(
        &cert.p_n0_factors,
        &cert.p_n0,
        cert.n_start,
        cert.k_start,
        false,
        "p_n0",
    )?;
    let (qn_sign, qn_deg_t, qn_facs) = verify_and_extract_linear_factors(
        &cert.q_n0_factors,
        &cert.q_n0,
        cert.n_start,
        cert.k_start,
        false,
        "q_n0",
    )?;
    let (bfn_sign, bfn_deg_t, bf_num_facs) = verify_and_extract_linear_factors(
        &cert.base_f_num_factors,
        &cert.base_f_num.to_nt_poly(),
        cert.n_start,
        cert.k_start,
        true,
        "base_f_num",
    )?;
    let (bfd_sign, bfd_deg_t, bf_den_facs) = verify_and_extract_linear_factors(
        &cert.base_f_den_factors,
        &bf_den_nt,
        cert.n_start,
        cert.k_start,
        true,
        "base_f_den",
    )?;

    if pn_sign != qn_sign {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "p_n0 / q_n0 must have strictly positive sign on n >= n_start, t >= k_start so F(N, t) keeps constant sign".into(),
        ));
    }
    let f_sign = bfn_sign * bfd_sign;

    // Row-to-row telescoping soundness: for every fixed n >= n_start,
    // deg_t(p_n0) <= deg_t(q_n0) ensures uniform k-summability of F(n, k + s), and
    // for Raabe k_majorant, deg_t(base_f_num) + deg_t(cert_num0) < deg_t(base_f_den) + deg_t_lo(cert_den0)
    // ensures lim_{K -> inf} G(n, K + s) = 0 uniformly on |s| <= r_s.
    if pn_deg_t > qn_deg_t {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "row-to-row summability requires deg_t(p_n0)={pn_deg_t} <= deg_t(q_n0)={qn_deg_t}"
        )));
    }
    if matches!(cert.k_majorant, TailMajorant::Raabe { .. }) {
        let cnum_deg_t = cert.cert_num0.deg_t();
        let cden_deg_t_lo = cert_den_lo
            .iter()
            .filter(|&(&(dn, _), v)| dn == 0 && v.is_positive())
            .map(|(&(_, dk), _)| dk)
            .max()
            .unwrap_or(0);
        if bfn_deg_t + cnum_deg_t >= bfd_deg_t + cden_deg_t_lo {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
                "horizontal boundary G(n, K + s) -> 0 failed: deg_t(base_f_num)+deg_t(cert_num0)={} >= deg_t(base_f_den)+deg_t_lo(cert_den0)={}",
                bfn_deg_t + cnum_deg_t,
                bfd_deg_t + cden_deg_t_lo
            )));
        }
    }

    // 4. Validate saddle window 0 < lambda_1 < lambda_2 <= lambda_split, N_0, and C_curv.
    if !within_bits(&cert.lambda_1, MAX_CERT_BITS)
        || !within_bits(&cert.lambda_2, MAX_CERT_BITS)
        || !within_bits(&cert.lambda_split, MAX_CERT_BITS)
        || !within_bits(&cert.c_curv, MAX_CERT_BITS)
    {
        return Err(DeformSeriesError::InvalidRational);
    }
    if !cert.lambda_1.is_positive()
        || cert.lambda_1 >= cert.lambda_2
        || cert.lambda_2 > cert.lambda_split
    {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "saddle window must satisfy 0 < lambda_1 < lambda_2 <= lambda_split".into(),
        ));
    }
    if !cert.c_curv.is_positive() {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "c_curv must be strictly positive".into(),
        ));
    }
    let min_n0 = cert.n_start.checked_add(1).ok_or_else(|| {
        DeformSeriesError::InvalidTwoIndexBoundary("n_start + 1 overflows usize".into())
    })?;
    if cert.n0 < min_n0 || cert.n0 > MAX_SADDLE_N0 {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "n0 = {} must be in {min_n0}..={MAX_SADDLE_N0}",
            cert.n0
        )));
    }
    let n0_rat = rat_int(cert.n0 as i64);
    let n_start_rat =
        rat_int(i64::try_from(cert.n_start).map_err(|_| {
            DeformSeriesError::InvalidTwoIndexBoundary("n_start overflows i64".into())
        })?);
    let k_start_rat =
        rat_int(i64::try_from(cert.k_start).map_err(|_| {
            DeformSeriesError::InvalidTwoIndexBoundary("k_start overflows i64".into())
        })?);
    if &cert.lambda_1 * &n0_rat <= k_start_rat {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(
            "saddle window requires lambda_1 * n0 > k_start".into(),
        ));
    }

    let eps_max = BigRational::new(BigInt::one(), BigInt::from(cert.n0));
    let zero = BigRational::zero();
    let one = BigRational::one();
    let two = rat_int(2);
    let four = rat_int(4);
    let grid = saddle_tau_grid();

    // 5a. Certify g_N'(lambda_1 * N) > 0 for all N >= n0.
    adaptive_certify_1d(
        zero.clone(),
        eps_max.clone(),
        |el, er| {
            saddle_d1_bounds_at_u(
                &cert.lambda_1,
                el,
                er,
                &n_start_rat,
                &grid,
                &bf_num_facs,
                &bf_den_facs,
                &pn_facs,
                &qn_facs,
            )
            .is_some_and(|(lo, _)| lo.is_positive())
        },
        "d1(lambda_1 * N) > 0",
    )?;

    // 5b. Certify g_N'(lambda_2 * N) < 0 for all N >= n0.
    adaptive_certify_1d(
        zero.clone(),
        eps_max.clone(),
        |el, er| {
            saddle_d1_bounds_at_u(
                &cert.lambda_2,
                el,
                er,
                &n_start_rat,
                &grid,
                &bf_num_facs,
                &bf_den_facs,
                &pn_facs,
                &qn_facs,
            )
            .is_some_and(|(_, hi)| hi.is_negative())
        },
        "d1(lambda_2 * N) < 0",
    )?;

    // 5c. Certify (t / N) * g_N'(t) < 0 for all t >= lambda_split * N and all N >= n0,
    //     parametrized on the compact box (v = N / t, eps = 1 / N) in [0, 1 / lambda_split] x [0, 1 / n0].
    let v_max = cert.lambda_split.recip();
    adaptive_certify_2d(
        zero.clone(),
        v_max,
        zero.clone(),
        eps_max.clone(),
        |_, _, _, _| false,
        |vl, vr, el, er| {
            let m_lo = &one - &n_start_rat * er;
            let m_hi = &one - &n_start_rat * el;
            if !m_lo.is_positive() {
                return false;
            }
            let it_lo = vl * el;
            let it_hi = vr * er;
            let mut hi = BigRational::zero();

            for fac in &bf_num_facs {
                let (g_lo, _) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let den_lo = &one + g_lo;
                if !den_lo.is_positive() {
                    return false;
                }
                hi += &fac.weight * (er / den_lo);
            }
            for fac in &bf_den_facs {
                let (_, g_hi) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let den_hi = &one + g_hi;
                if !den_hi.is_positive() {
                    return false;
                }
                hi -= &fac.weight * (el / den_hi);
            }
            for fac in &pn_facs {
                let (g_lo, _) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let c_lo = &one + g_lo;
                if !c_lo.is_positive() {
                    return false;
                }
                if fac.ah.is_zero() {
                    hi += &fac.weight * (&m_hi / &c_lo);
                } else {
                    let sl_lo = &fac.ah * &m_lo * vl;
                    let sl_hi = &fac.ah * &m_hi * vr;
                    let (_, int_hi) = int_inv_linear_bounds(&grid, &sl_lo, &c_lo, &c_lo);
                    let em1_hi = &sl_hi * er / (&two * &c_lo * (&c_lo + &sl_lo));
                    let em2_hi = &fac.ah * vr * er * er / (&four * &c_lo * &c_lo);
                    hi += &fac.weight * (&m_hi * int_hi + em1_hi + em2_hi);
                }
            }
            for fac in &qn_facs {
                let (_, g_hi) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let c_hi = &one + g_hi;
                if !c_hi.is_positive() {
                    return false;
                }
                if fac.ah.is_zero() {
                    hi -= &fac.weight * (&m_lo / &c_hi);
                } else {
                    let sl_lo = &fac.ah * &m_lo * vl;
                    let sl_hi = &fac.ah * &m_hi * vr;
                    let (int_lo, _) = int_inv_linear_bounds(&grid, &sl_hi, &c_hi, &c_hi);
                    let em1_lo = &sl_lo * el / (&two * &c_hi * (&c_hi + &sl_hi));
                    hi -= &fac.weight * (&m_lo * int_lo + em1_lo);
                }
            }
            hi.is_negative()
        },
        "tail d1(t) < 0 on t >= lambda_split * N",
    )?;

    // 5d. Certify g_N''(t) < 0 for all t in [k_start, lambda_split * N] and all N >= n0.
    //     Split at t_cut = lambda_split * n0 (satisfying k_start < t_cut <= lambda_split * N for all N >= n0):
    //     - Small-t region [k_start, t_cut]: exact shift cancellation on base_f + first m_ex rows.
    //     - Mid-t region [t_cut, lambda_split * N]: bound t * g_N''(t) < 0 on (w = t / N, eps = 1 / N).
    let t_cut = &cert.lambda_split * &n0_rat;
    let inv_t_cut = t_cut.recip();
    let m_ex = (cert.n0 - cert.n_start).saturating_sub(1).min(6);
    let m_ex_rat = rat_int(m_ex as i64);
    let m_ex_half_rat = &m_ex_rat + BigRational::new(BigInt::one(), BigInt::from(2));
    let m0_rat = rat_int((cert.n0 - cert.n_start) as i64);

    let mut shift_weights: BTreeMap<BigRational, i64> = BTreeMap::new();
    for fac in &bf_den_facs {
        *shift_weights.entry(fac.gh.clone()).or_insert(0) += fac.weight_i64;
    }
    for fac in &bf_num_facs {
        *shift_weights.entry(fac.gh.clone()).or_insert(0) -= fac.weight_i64;
    }
    for j in 0..m_ex {
        let j_rat = rat_int(j as i64);
        for fac in &pn_facs {
            if !fac.ah.is_zero() {
                let s = &fac.ah * &j_rat + &fac.gh;
                *shift_weights.entry(s).or_insert(0) -= fac.weight_i64;
            }
        }
        for fac in &qn_facs {
            if !fac.ah.is_zero() {
                let s = &fac.ah * &j_rat + &fac.gh;
                *shift_weights.entry(s).or_insert(0) += fac.weight_i64;
            }
        }
    }
    let active_shifts: Vec<(BigRational, BigRational, bool)> = shift_weights
        .into_iter()
        .filter(|&(_, sw)| sw != 0)
        .map(|(s, sw)| (s, rat_int(sw), sw > 0))
        .collect();

    adaptive_certify_2d(
        k_start_rat.clone(),
        t_cut.clone(),
        zero.clone(),
        eps_max.clone(),
        |_, _, _, _| false,
        |ta, tb, el, er| {
            let m_lo = &one - &n_start_rat * er;
            let m_hi = &one - &n_start_rat * el;
            if !m_lo.is_positive() {
                return false;
            }
            let mut hi = BigRational::zero();
            for (s, sw, is_pos) in &active_shifts {
                let d = if *is_pos { ta + s } else { tb + s };
                if !d.is_positive() {
                    return false;
                }
                hi += sw / (&d * &d);
            }
            for fac in &pn_facs {
                if fac.ah.is_zero() {
                    let d = tb + &fac.gh;
                    if !d.is_positive() {
                        return false;
                    }
                    hi -= &fac.weight * &m0_rat / (&d * &d);
                } else {
                    let b0 = &fac.ah * &m_ex_rat + tb + &fac.gh;
                    let bm_den = &fac.ah * &m_lo + (tb + &fac.gh) * er;
                    if !b0.is_positive() || !bm_den.is_positive() {
                        return false;
                    }
                    let inv_bm_hi = er / bm_den;
                    let inv_b0 = b0.recip();
                    let int_lo = (&inv_b0 - &inv_bm_hi) / &fac.ah;
                    let diff_sq = (&inv_b0 * &inv_b0 - &inv_bm_hi * &inv_bm_hi) / &two;
                    let corr_lo = if diff_sq.is_positive() {
                        diff_sq
                    } else {
                        BigRational::zero()
                    };
                    hi -= &fac.weight * (int_lo + corr_lo);
                }
            }
            for fac in &qn_facs {
                if fac.ah.is_zero() {
                    // Pure-t factor in q_n0 grows as M -> inf when el == 0; reject.
                    if el.is_zero() {
                        return false;
                    }
                    let d = ta + &fac.gh;
                    if !d.is_positive() {
                        return false;
                    }
                    let m_max = &m_hi / el;
                    hi += &fac.weight * m_max / (&d * &d);
                } else {
                    let b0 = &fac.ah * &m_ex_rat + ta + &fac.gh;
                    let b_half = &fac.ah * &m_ex_half_rat + ta + &fac.gh;
                    let bm_den = &fac.ah * &m_hi + (ta + &fac.gh) * el;
                    if !b0.is_positive() || !b_half.is_positive() || !bm_den.is_positive() {
                        return false;
                    }
                    let inv_bm_lo = el / bm_den;
                    let inv_b0 = b0.recip();
                    let inv_b0_sq = &inv_b0 * &inv_b0;
                    let inv_bh = b_half.recip();
                    let int_hi = (&inv_b0 - &inv_bm_lo) / &fac.ah;
                    let em1_hi = (&inv_b0_sq - &inv_bm_lo * &inv_bm_lo) / &two;
                    let em2_hi = (&inv_b0_sq - &inv_bh * &inv_bh) / &two;
                    hi += &fac.weight * (int_hi + em1_hi + em2_hi);
                }
            }
            hi.is_negative()
        },
        "small-t d2(t) < 0 on [k_start, t_cut]",
    )?;

    adaptive_certify_2d(
        zero.clone(),
        cert.lambda_split.clone(),
        zero.clone(),
        eps_max.clone(),
        |_, wb, el, _| *wb < &t_cut * el,
        |wa, wb, el, er| {
            let m_lo = &one - &n_start_rat * er;
            let m_hi = &one - &n_start_rat * el;
            if !m_lo.is_positive() || !wb.is_positive() {
                return false;
            }
            let eps_m_lo = el / &m_hi;
            let eps_m_hi = er / &m_lo;
            let it_lo = el / wb;
            let it_hi = if wa.is_zero() {
                inv_t_cut.clone()
            } else {
                let ratio = er / wa;
                if ratio < inv_t_cut {
                    ratio
                } else {
                    inv_t_cut.clone()
                }
            };
            let mut hi = BigRational::zero();

            for fac in &bf_den_facs {
                let (g_lo, _) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let d_lo = &one + g_lo;
                if !d_lo.is_positive() {
                    return false;
                }
                hi += &fac.weight * (&it_hi / (&d_lo * &d_lo));
            }
            for fac in &bf_num_facs {
                let (_, g_hi) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let d_hi = &one + g_hi;
                if !d_hi.is_positive() {
                    return false;
                }
                hi -= &fac.weight * (&it_lo / (&d_hi * &d_hi));
            }
            for fac in &pn_facs {
                let (_, g_it_hi) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let d1_hi = &one + g_it_hi;
                if !d1_hi.is_positive() {
                    return false;
                }
                if fac.ah.is_zero() {
                    hi -= &fac.weight * (&m_lo / wb) / (&d1_hi * &d1_hi);
                } else {
                    let (_, g_eps_hi) = signed_prod_bounds(&fac.gh, el, er);
                    let d2_hi = &fac.ah + (wb + g_eps_hi) / &m_lo;
                    if !d2_hi.is_positive() {
                        return false;
                    }
                    let int_lo = &one / (&d1_hi * &d2_hi);
                    let corr_lo = (&fac.ah / (&two * &d1_hi * &d2_hi))
                        * (&it_lo / &d1_hi + &eps_m_lo / &d2_hi);
                    hi -= &fac.weight * (int_lo + corr_lo);
                }
            }
            for fac in &qn_facs {
                let (g_it_lo, _) = signed_prod_bounds(&fac.gh, &it_lo, &it_hi);
                let d1_lo = &one + g_it_lo;
                if !d1_lo.is_positive() {
                    return false;
                }
                if fac.ah.is_zero() {
                    if wa.is_zero() {
                        return false;
                    }
                    hi += &fac.weight * (&m_hi / wa) / (&d1_lo * &d1_lo);
                } else {
                    let (g_eps_lo, _) = signed_prod_bounds(&fac.gh, el, er);
                    let d2_lo = &fac.ah + (wa + g_eps_lo) / &m_hi;
                    if !d2_lo.is_positive() {
                        return false;
                    }
                    let int_hi = &one / (&d1_lo * &d2_lo);
                    let em1_hi = (&fac.ah / (&two * &d1_lo * &d2_lo))
                        * (&it_hi / &d1_lo + &eps_m_hi / &d2_lo);
                    let d1_lo_cubed = &d1_lo * &d1_lo * &d1_lo;
                    let em2_hi = (&fac.ah / &two) * (&it_hi * &it_hi) / d1_lo_cubed;
                    hi += &fac.weight * (int_hi + em1_hi + em2_hi);
                }
            }
            hi.is_negative()
        },
        "mid-t t*d2(t) < 0 on [t_cut, lambda_split * N]",
    )?;

    // 5e. Certify N * g_N''(t) >= -c_curv on [lambda_1 * N, lambda_2 * N] for all N >= n0.
    //     Drop positive terms from base_f_den and q_n0, and upper-bound the negative magnitude.
    let m_lo_global = &one - &n_start_rat * &eps_max;
    let mut neg_curv_upper = BigRational::zero();
    for fac in &bf_num_facs {
        let g_lo = if fac.gh.is_negative() {
            &fac.gh * &eps_max
        } else {
            BigRational::zero()
        };
        let c_lo = &cert.lambda_1 + g_lo;
        if !c_lo.is_positive() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                "curvature bound denominator non-positive in base_f_num".into(),
            ));
        }
        neg_curv_upper += &fac.weight * &eps_max / (&c_lo * &c_lo);
    }
    for fac in &pn_facs {
        let g_lo = if fac.gh.is_negative() {
            &fac.gh * &eps_max
        } else {
            BigRational::zero()
        };
        let c_lo = &cert.lambda_1 + g_lo;
        if !c_lo.is_positive() {
            return Err(DeformSeriesError::InvalidTwoIndexBoundary(
                "curvature bound denominator non-positive in p_n0".into(),
            ));
        }
        if fac.ah.is_zero() {
            neg_curv_upper += &fac.weight / (&c_lo * &c_lo);
        } else {
            let bdry = &eps_max / (&c_lo * &c_lo);
            let integral = &one / (&c_lo * (&fac.ah * &m_lo_global + &c_lo));
            neg_curv_upper += &fac.weight * (bdry + integral);
        }
    }
    if neg_curv_upper > cert.c_curv {
        return Err(DeformSeriesError::InvalidTwoIndexBoundary(format!(
            "curvature lower bound failed: exact upper magnitude {neg_curv_upper} exceeds c_curv {}",
            cert.c_curv
        )));
    }

    let k_decay = match &cert.k_majorant {
        TailMajorant::Geometric {
            ratio, start_index, ..
        } => VerifiedKDecay::Geometric {
            ratio: ratio.clone(),
            start_index: *start_index,
        },
        TailMajorant::Raabe {
            alpha,
            shift,
            start_index,
            ..
        } => VerifiedKDecay::Raabe {
            alpha: alpha.clone(),
            shift: *shift,
            start_index: *start_index,
            horizontal_decay_margin: None,
        },
    };

    Ok(SaddleShiftDeformedWzVerdict {
        evidence: EvidenceLevel::Proved,
        max_s: cert.max_s,
        n_start: cert.n_start,
        k_start: cert.k_start,
        r_s: cert.r_s.clone(),
        n_col_maj: cert.n_col_maj,
        col_n_ratio: cert.col_n_ratio.clone(),
        lambda_1: cert.lambda_1.clone(),
        lambda_2: cert.lambda_2.clone(),
        lambda_split: cert.lambda_split.clone(),
        n0: cert.n0,
        c_curv: cert.c_curv.clone(),
        f_sign,
        k_decay,
    })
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

    fn poly_add_nk(a: &NkBivPoly, b: &NkBivPoly) -> Result<NkBivPoly, DeformSeriesError> {
        let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        for t in a.terms.iter().chain(b.terms.iter()) {
            let key = (t.deg_n, t.deg_k);
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&t.coeff)?,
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

    fn poly_sub_nk(a: &NkBivPoly, b: &NkBivPoly) -> Result<NkBivPoly, DeformSeriesError> {
        let neg_b = poly_mul_nk(&poly_const(b.max_s, b.max_t, -1)?, b)?;
        poly_add_nk(a, &neg_b)
    }

    #[test]
    fn verifies_two_index_deformed_sum_geometric_and_raabe_k()
    -> Result<(), Box<dyn std::error::Error>> {
        // Deformed 2D WZ pair:
        //   F(n, k; s, t) = ((1 + t) / 2)^n / ((k + 1 + s)(k + 2 + s)),
        //   G(n, k; s, t) = ((1 - t) / 2) * ((1 + t) / 2)^n / (k + 1 + s).
        // Exact infinite-sum equality in Q[s, t] / (s^3, t^3):
        //   sum_{k >= 0} F(0, k; s, t) = 1 / (1 + s) = sum_{n >= 0} G(n, 0; s, t).
        let (ms, mt) = (2, 2);
        let p_n = linear_nk(ms, mt, 0, 0, 1, 0, 1)?;
        let q_n = poly_const(ms, mt, 2)?;
        let p_k = linear_nk(ms, mt, 0, 1, 1, 1, 0)?;
        let q_k = linear_nk(ms, mt, 0, 1, 3, 1, 0)?;
        let cert_num = poly_mul_nk(
            &linear_nk(ms, mt, 0, 0, 1, 0, -1)?,
            &linear_nk(ms, mt, 0, 1, 2, 1, 0)?,
        )?;
        let cert_den = poly_const(ms, mt, 2)?;

        let n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        let k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };

        let sum_cert = TwoIndexDeformedSumCert {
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
                tail_majorant: Some(k_majorant.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant,
                k_majorant,
            },
        };

        let verdict = verify_two_index_deformed_sum(&sum_cert)?;
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.k_start, 0);
        assert_eq!(verdict.n_ratio, rat(2, 3));
        assert_eq!(verdict.n_contraction_start, 0);
        assert_eq!(verdict.cert_k_growth, Some(1));
        assert_eq!(verdict.cert_den_k_deg_at_n_start, 0);
        assert_eq!(verdict.cert_den_k_deg_all, 0);
        assert_eq!(
            verdict.k_decay,
            VerifiedKDecay::Raabe {
                alpha: rat(3, 2),
                shift: 3,
                start_index: 0,
                horizontal_decay_margin: Some(rat(1, 2)),
            }
        );
        Ok(())
    }

    #[test]
    fn verifies_two_index_deformed_sum_koecher_apery_genuine_2d_wz()
    -> Result<(), Box<dyn std::error::Error>> {
        // Genuine non-separable alternating 2D deformed Koecher-Apery WZ pair (a0 = 1):
        //   sum_{k >= 0} F(0, k; s, t) = sum_{n >= 0} G(n, 0; s, t) in Q[s, t] / (s^3, t^3),
        // specializing at (s, t) = (0, 0) to Apery's zeta(3) identity:
        //   sum_{k >= 0} 1 / (k + 1)^3 = (5 / 2) * sum_{n >= 0} (-1)^n / ((n + 1)^3 * C(2n + 2, n + 1)).
        let (ms, mt) = (2, 2);
        let p_n = poly_mul_nk(
            &poly_const(ms, mt, -1)?,
            &poly_mul_nk(
                &poly_mul_nk(
                    &linear_nk(ms, mt, 1, 0, 1, -1, 0)?,
                    &linear_nk(ms, mt, 1, 0, 1, 1, 0)?,
                )?,
                &poly_mul_nk(
                    &linear_nk(ms, mt, 1, 1, 1, -1, 1)?,
                    &linear_nk(ms, mt, 1, 1, 1, 1, 1)?,
                )?,
            )?,
        )?;
        let q_n = poly_mul_nk(
            &poly_mul_nk(
                &linear_nk(ms, mt, 2, 1, 2, 0, 1)?,
                &linear_nk(ms, mt, 2, 1, 3, 0, 1)?,
            )?,
            &poly_mul_nk(
                &linear_nk(ms, mt, 1, 1, 2, -1, 1)?,
                &linear_nk(ms, mt, 1, 1, 2, 1, 1)?,
            )?,
        )?;
        let p_k = poly_mul_nk(
            &linear_nk(ms, mt, 0, 1, 1, 0, 1)?,
            &poly_mul_nk(
                &linear_nk(ms, mt, 1, 1, 1, -1, 1)?,
                &linear_nk(ms, mt, 1, 1, 1, 1, 1)?,
            )?,
        )?;
        let q_k = poly_mul_nk(
            &linear_nk(ms, mt, 2, 1, 2, 0, 1)?,
            &poly_mul_nk(
                &linear_nk(ms, mt, 1, 1, 2, -1, 1)?,
                &linear_nk(ms, mt, 1, 1, 2, 1, 1)?,
            )?,
        )?;
        // u = k + 1 + t; cert_num = u^2 + 4*n*u + 2*u + 5*n^2 + 6*n - s^2 + 2
        let u = linear_nk(ms, mt, 0, 1, 1, 0, 1)?;
        let n_poly = linear_nk(ms, mt, 1, 0, 0, 0, 0)?;
        let s_poly = linear_nk(ms, mt, 0, 0, 0, 1, 0)?;
        let u2 = poly_mul_nk(&u, &u)?;
        let four_nu = poly_mul_nk(&poly_const(ms, mt, 4)?, &poly_mul_nk(&n_poly, &u)?)?;
        let two_u = poly_mul_nk(&poly_const(ms, mt, 2)?, &u)?;
        let five_n2 = poly_mul_nk(&poly_const(ms, mt, 5)?, &poly_mul_nk(&n_poly, &n_poly)?)?;
        let six_n = poly_mul_nk(&poly_const(ms, mt, 6)?, &n_poly)?;
        let s2 = poly_mul_nk(&s_poly, &s_poly)?;
        let cert_num = poly_add_nk(
            &poly_sub_nk(
                &poly_add_nk(
                    &poly_add_nk(&u2, &four_nu)?,
                    &poly_add_nk(&two_u, &poly_add_nk(&five_n2, &six_n)?)?,
                )?,
                &s2,
            )?,
            &poly_const(ms, mt, 2)?,
        )?;
        // cert_den = (2n + 2) * (2n + u + 1) = (2n + 2) * (2n + k + 2 + t)
        let cert_den = poly_mul_nk(
            &linear_nk(ms, mt, 2, 0, 2, 0, 0)?,
            &linear_nk(ms, mt, 2, 1, 2, 0, 1)?,
        )?;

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

        let sum_cert = TwoIndexDeformedSumCert {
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
        };

        let verdict = verify_two_index_deformed_sum(&sum_cert)?;
        assert_eq!(verdict.cert_k_growth, Some(1));
        assert_eq!(verdict.cert_den_k_deg_at_n_start, 1);
        assert_eq!(verdict.cert_den_k_deg_all, 1);
        assert_eq!(
            verdict.k_decay,
            VerifiedKDecay::Raabe {
                alpha: rat(2, 1),
                shift: 4,
                start_index: 0,
                horizontal_decay_margin: Some(rat(1, 1)),
            }
        );
        Ok(())
    }

    #[test]
    fn verifies_two_index_deformed_sum_both_axes_geometric()
    -> Result<(), Box<dyn std::error::Error>> {
        // Deformed 2D WZ pair with geometric contraction along BOTH N and K (and non-zero
        // contraction start indices n_0 = 1, k_0 = 2):
        //   a = (1 + s) / 2, b = (1 + t) / 5,
        //   P(k; s, t) = 5 * (k + 1 + s)^2 - (1 + t) * (k + 2 + s)^2,
        //   F(n, k) = a^n * b^k * P(k) / (5 * (1 - a)),
        //   G(n, k) = a^n * b^k * (k + 1 + s)^2.
        let (ms, mt) = (2, 2);
        let k_plus_1_s = linear_nk(ms, mt, 0, 1, 1, 1, 0)?;
        let k_plus_2_s = linear_nk(ms, mt, 0, 1, 2, 1, 0)?;
        let k_plus_3_s = linear_nk(ms, mt, 0, 1, 3, 1, 0)?;
        let one_plus_t = linear_nk(ms, mt, 0, 0, 1, 0, 1)?;

        let p_cur = poly_sub_nk(
            &poly_mul_nk(
                &poly_const(ms, mt, 5)?,
                &poly_mul_nk(&k_plus_1_s, &k_plus_1_s)?,
            )?,
            &poly_mul_nk(&one_plus_t, &poly_mul_nk(&k_plus_2_s, &k_plus_2_s)?)?,
        )?;
        let p_nxt = poly_sub_nk(
            &poly_mul_nk(
                &poly_const(ms, mt, 5)?,
                &poly_mul_nk(&k_plus_2_s, &k_plus_2_s)?,
            )?,
            &poly_mul_nk(&one_plus_t, &poly_mul_nk(&k_plus_3_s, &k_plus_3_s)?)?,
        )?;

        let p_n = linear_nk(ms, mt, 0, 0, 1, 1, 0)?;
        let q_n = poly_const(ms, mt, 2)?;
        let p_k = poly_mul_nk(&one_plus_t, &p_nxt)?;
        let q_k = poly_mul_nk(&poly_const(ms, mt, 5)?, &p_cur)?;
        let cert_num = poly_mul_nk(
            &poly_mul_nk(&poly_const(ms, mt, 5)?, &linear_nk(ms, mt, 0, 0, 1, -1, 0)?)?,
            &poly_mul_nk(&k_plus_1_s, &k_plus_1_s)?,
        )?;
        let cert_den = poly_mul_nk(&poly_const(ms, mt, 2)?, &p_cur)?;

        let n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 20),
            t0: rat(1, 20),
            ratio: rat(3, 4),
            start_index: 1,
        };
        let k_majorant = TailMajorant::Geometric {
            axis: TailAxis::K,
            s0: rat(1, 20),
            t0: rat(1, 20),
            ratio: rat(1, 2),
            start_index: 2,
        };

        let sum_cert = TwoIndexDeformedSumCert {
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
                tail_majorant: Some(k_majorant.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 20),
                r_t: rat(1, 20),
                n_majorant,
                k_majorant,
            },
        };

        let verdict = verify_two_index_deformed_sum(&sum_cert)?;
        assert_eq!(verdict.n_ratio, rat(3, 4));
        assert_eq!(verdict.n_contraction_start, 1);
        assert_eq!(verdict.cert_k_growth, Some(0));
        assert_eq!(
            verdict.k_decay,
            VerifiedKDecay::Geometric {
                ratio: rat(1, 2),
                start_index: 2,
            }
        );
        Ok(())
    }

    #[test]
    fn rejects_constant_row_sum_nonvanishing_vertical_boundary()
    -> Result<(), Box<dyn std::error::Error>> {
        // Soundness counterexample 1 (non-vanishing vertical tail lim_{N->inf} sum_k F(N, k) = 1/(1 + s)):
        //   F(n, k; s, t) = ((n + 2 + t) / (n + 1 + t)) / ((k + 1 + s)(k + 2 + s)),
        //   G(n, k; s, t) = 1 / ((n + 1 + t)(n + 2 + t)(k + 1 + s)).
        // Exact 2D WZ identity holds, K satisfies uniform Raabe decay (alpha = 3/2), and
        // G(n, K) / F(n, K) = (k + 2 + s) / (n + 2 + t)^2 has d_G = 1 < alpha, YET:
        //   sum_{k >= 0} F(0, k) = (2 + t) / ((1 + t)(1 + s)),
        //   sum_{n >= 0} G(n, 0) = 1 / ((1 + t)(1 + s)),
        // which differ by lim_{N -> inf} sum_{k >= 0} F(N, k) = 1 / (1 + s) != 0.
        let (ms, mt) = (2, 2);
        let p_n = poly_mul_nk(
            &linear_nk(ms, mt, 1, 0, 3, 0, 1)?,
            &linear_nk(ms, mt, 1, 0, 1, 0, 1)?,
        )?;
        let n_plus_2_t = linear_nk(ms, mt, 1, 0, 2, 0, 1)?;
        let q_n = poly_mul_nk(&n_plus_2_t, &n_plus_2_t)?;
        let p_k = linear_nk(ms, mt, 0, 1, 1, 1, 0)?;
        let q_k = linear_nk(ms, mt, 0, 1, 3, 1, 0)?;
        let cert_num = linear_nk(ms, mt, 0, 1, 2, 1, 0)?;
        let cert_den = q_n.clone();

        let k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };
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
            tail_majorant: Some(k_majorant.clone()),
        };
        // The underlying WZ identity and K-axis Raabe bound are valid.
        verify_deformed_wz(&wz_cert)?;

        // Claiming geometric contraction along N MUST be rejected.
        let bad_geom = TwoIndexDeformedSumCert {
            wz_cert: wz_cert.clone(),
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
                k_majorant: k_majorant.clone(),
            },
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&bad_geom),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // Attempting to pass a Raabe majorant on TailAxis::N MUST also be rejected.
        let bad_raabe_n = TwoIndexDeformedSumCert {
            wz_cert,
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant: TailMajorant::Raabe {
                    axis: TailAxis::N,
                    s0: rat(1, 5),
                    t0: rat(1, 5),
                    alpha: rat(3, 2),
                    shift: 4,
                    start_index: 0,
                },
                k_majorant,
            },
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&bad_raabe_n),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Soundness counterexample 2: 2D deformed Gauss WZ pair has constant row sum
        // (sum_k F(N, k; 0, 0) = 2 for all N, while G(n, 0) = 0), so it MUST fail.
        let gauss_k_maj = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(11, 10),
            shift: 4,
            start_index: 0,
        };
        let gauss_wz = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: poly_mul_nk(
                &linear_nk(ms, mt, 1, 0, 2, 1, 0)?,
                &linear_nk(ms, mt, 1, 0, 2, 0, 1)?,
            )?,
            q_n: poly_mul_nk(
                &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
                &linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
            )?,
            p_k: poly_mul_nk(
                &linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
                &linear_nk(ms, mt, 0, 1, 1, 0, 1)?,
            )?,
            q_k: poly_mul_nk(
                &linear_nk(ms, mt, 1, 1, 3, 1, 1)?,
                &linear_nk(ms, mt, 0, 1, 1, 0, 0)?,
            )?,
            cert_num: linear_nk(ms, mt, 0, 1, 0, 0, 0)?,
            cert_den: linear_nk(ms, mt, 1, 0, 1, 0, 0)?,
            tail_majorant: Some(gauss_k_maj.clone()),
        };
        verify_deformed_wz(&gauss_wz)?;
        let gauss_sum = TwoIndexDeformedSumCert {
            wz_cert: gauss_wz,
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
                k_majorant: gauss_k_maj,
            },
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&gauss_sum),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }

    #[test]
    fn rejects_horizontal_certificate_degree_too_large_for_raabe_alpha()
    -> Result<(), Box<dyn std::error::Error>> {
        // Soundness counterexample: add a k-independent shift ((1 - t)/2) * ((1 + t)/2)^n to G:
        //   F(n, k; s, t) = ((1 + t) / 2)^n / ((k + 1 + s)(k + 2 + s)),
        //   G_bad(n, k; s, t) = ((1 - t) / 2) * ((1 + t) / 2)^n * (1 / (k + 1 + s) + 1),
        //   G_bad / F = (1 - t) * (k + 2 + s)^2 / 2  (d_G = 2).
        // Exact 2D WZ identity holds, N decays geometrically (r_N = 2/3), and K satisfies Raabe
        // (alpha = 3/2), YET sum_k F(0, k) = 1/(1 + s) != (2 + s)/(1 + s) = sum_n G_bad(n, 0)
        // because lim_{K -> inf} sum_n G_bad(n, K) = 1 != 0.
        let (ms, mt) = (2, 2);
        let k_plus_2_s = linear_nk(ms, mt, 0, 1, 2, 1, 0)?;
        let cert_num_bad = poly_mul_nk(
            &linear_nk(ms, mt, 0, 0, 1, 0, -1)?,
            &poly_mul_nk(&k_plus_2_s, &k_plus_2_s)?,
        )?;
        let n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        let k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };
        let bad_sum = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n: linear_nk(ms, mt, 0, 0, 1, 0, 1)?,
                q_n: poly_const(ms, mt, 2)?,
                p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
                q_k: linear_nk(ms, mt, 0, 1, 3, 1, 0)?,
                cert_num: cert_num_bad,
                cert_den: poly_const(ms, mt, 2)?,
                tail_majorant: Some(k_majorant.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant,
                k_majorant,
            },
        };
        verify_deformed_wz(&bad_sum.wz_cert)?;
        assert!(matches!(
            verify_two_index_deformed_sum(&bad_sum),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Sharp boundary d_G == alpha == 2 (alpha - d_G == 0, not strictly positive) MUST fail:
        //   F(n, k) = 2^(-n) / ((k + 1)(k + 2)), G_bad(n, k) = 2^(-n - 1) * (k + 2) / (k + 1).
        let (ms1, mt1) = (1, 1);
        let k_plus_2 = linear_nk(ms1, mt1, 0, 1, 2, 0, 0)?;
        let sharp_num = poly_mul_nk(&k_plus_2, &k_plus_2)?;
        let sharp_n_maj = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 4),
            t0: rat(1, 4),
            ratio: rat(1, 2),
            start_index: 0,
        };
        let sharp_k_maj = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 4),
            t0: rat(1, 4),
            alpha: rat(2, 1),
            shift: 3,
            start_index: 0,
        };
        let sharp_bad = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms1,
                max_t: mt1,
                n_start: 0,
                k_start: 0,
                p_n: poly_const(ms1, mt1, 1)?,
                q_n: poly_const(ms1, mt1, 2)?,
                p_k: linear_nk(ms1, mt1, 0, 1, 1, 0, 0)?,
                q_k: linear_nk(ms1, mt1, 0, 1, 3, 0, 0)?,
                cert_num: sharp_num.clone(),
                cert_den: poly_const(ms1, mt1, 2)?,
                tail_majorant: Some(sharp_k_maj.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 4),
                r_t: rat(1, 4),
                n_majorant: sharp_n_maj.clone(),
                k_majorant: sharp_k_maj.clone(),
            },
        };
        verify_deformed_wz(&sharp_bad.wz_cert)?;
        assert!(matches!(
            verify_two_index_deformed_sum(&sharp_bad),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 2D degree-spoofing attack: multiply cert_num and cert_den by (1 + n * k^2) so
        // cert_den has raw deg_k == 2 while at n = 0 it has deg_k == 0. MUST STILL BE REJECTED.
        let spoof_nk2 = NkBivPoly {
            max_s: ms1,
            max_t: mt1,
            terms: vec![
                NkTerm {
                    deg_n: 0,
                    deg_k: 0,
                    coeff: BivSeries::one(ms1, mt1)?,
                },
                NkTerm {
                    deg_n: 1,
                    deg_k: 2,
                    coeff: BivSeries::one(ms1, mt1)?,
                },
            ],
        };
        let mut spoofed = sharp_bad.clone();
        spoofed.wz_cert.cert_num = poly_mul_nk(&sharp_num, &spoof_nk2)?;
        spoofed.wz_cert.cert_den = poly_mul_nk(&poly_const(ms1, mt1, 2)?, &spoof_nk2)?;
        verify_deformed_wz(&spoofed.wz_cert)?;
        assert!(matches!(
            verify_two_index_deformed_sum(&spoofed),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Polydisc leading-coefficient cancellation attack: multiply cert_num and cert_den by
        // (1 + (1 - 4s) * k^2). On |s| <= 1/4, the lower bound of (1 - 4s) is 0, so cert_den_lo
        // does not gain degree in k and the non-vanishing boundary MUST STILL BE REJECTED.
        let vanish_lead = NkBivPoly {
            max_s: ms1,
            max_t: mt1,
            terms: vec![
                NkTerm {
                    deg_n: 0,
                    deg_k: 0,
                    coeff: BivSeries::one(ms1, mt1)?,
                },
                NkTerm {
                    deg_n: 0,
                    deg_k: 2,
                    coeff: BivSeries::shift_factor(ms1, mt1, rat(1, 1), rat(-4, 1), rat(0, 1))?,
                },
            ],
        };
        let mut vanish_spoof = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms1,
                max_t: mt1,
                n_start: 0,
                k_start: 0,
                p_n: poly_const(ms1, mt1, 1)?,
                q_n: poly_const(ms1, mt1, 2)?,
                p_k: linear_nk(ms1, mt1, 0, 1, 1, 0, 0)?,
                q_k: linear_nk(ms1, mt1, 0, 1, 3, 0, 0)?,
                cert_num: poly_mul_nk(&sharp_num, &vanish_lead)?,
                cert_den: poly_mul_nk(&poly_const(ms1, mt1, 2)?, &vanish_lead)?,
                tail_majorant: Some(sharp_k_maj.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 4),
                r_t: rat(1, 4),
                n_majorant: sharp_n_maj,
                k_majorant: sharp_k_maj,
            },
        };
        verify_deformed_wz(&vanish_spoof.wz_cert)?;
        assert!(matches!(
            verify_two_index_deformed_sum(&vanish_spoof),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Even with alpha = 2, keeping cert_den_lo strictly positive at k^2 requires r_s < 1/4,
        // and even then d_G = 4 - 2 = 2 == alpha still fails.
        vanish_spoof.boundary.r_s = rat(1, 5);
        assert!(matches!(
            verify_two_index_deformed_sum(&vanish_spoof),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));
        Ok(())
    }

    #[test]
    fn rejects_two_index_boundary_axis_polydisc_and_fake_exponent_mutations()
    -> Result<(), Box<dyn std::error::Error>> {
        let (ms, mt) = (2, 2);
        let n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        let k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };
        let valid = TwoIndexDeformedSumCert {
            wz_cert: DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n: linear_nk(ms, mt, 0, 0, 1, 0, 1)?,
                q_n: poly_const(ms, mt, 2)?,
                p_k: linear_nk(ms, mt, 0, 1, 1, 1, 0)?,
                q_k: linear_nk(ms, mt, 0, 1, 3, 1, 0)?,
                cert_num: poly_mul_nk(
                    &linear_nk(ms, mt, 0, 0, 1, 0, -1)?,
                    &linear_nk(ms, mt, 0, 1, 2, 1, 0)?,
                )?,
                cert_den: poly_const(ms, mt, 2)?,
                tail_majorant: Some(k_majorant.clone()),
            },
            boundary: TwoIndexWzBoundaryCert {
                r_s: rat(1, 5),
                r_t: rat(1, 5),
                n_majorant,
                k_majorant,
            },
        };
        verify_two_index_deformed_sum(&valid)?;

        // 1. Wrong axis on n_majorant.
        let mut wrong_n_axis = valid.clone();
        wrong_n_axis.boundary.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&wrong_n_axis),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 2. Wrong axis on k_majorant.
        let mut wrong_k_axis = valid.clone();
        wrong_k_axis.boundary.k_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&wrong_k_axis),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 3. Polydisc coverage violation: n_majorant only certified on s0 = 1/10 < r_s = 1/5.
        let mut small_n_disc = valid.clone();
        small_n_disc.boundary.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 10),
            t0: rat(1, 5),
            ratio: rat(2, 3),
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&small_n_disc),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 4. Polydisc coverage violation: k_majorant only certified on t0 = 1/10 < r_t = 1/5.
        let mut small_k_disc = valid.clone();
        small_k_disc.boundary.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 10),
            alpha: rat(3, 2),
            shift: 3,
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&small_k_disc),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 5. Fake too-small geometric ratio r_N = 1/3 (true bound is (1 + 1/5)/2 = 3/5).
        let mut fake_rn = valid.clone();
        fake_rn.boundary.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 5),
            t0: rat(1, 5),
            ratio: rat(1, 3),
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&fake_rn),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // 6. Fake inflated Raabe exponent alpha = 5/2 (true asymptotic Raabe exponent is 2).
        let mut fake_alpha = valid.clone();
        fake_alpha.boundary.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 5),
            t0: rat(1, 5),
            alpha: rat(5, 2),
            shift: 3,
            start_index: 0,
        };
        assert!(matches!(
            verify_two_index_deformed_sum(&fake_alpha),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // 7. Corrupted [s^1 t^1] entry in p_n MUST fail algebraic WZ verification.
        let mut bad_st = valid.clone();
        for term in &mut bad_st.wz_cert.p_n.terms {
            if term.deg_n == 0 && term.deg_k == 0 {
                term.coeff.coeffs[1][1] += rat(1, 1);
            }
        }
        assert!(matches!(
            verify_two_index_deformed_sum(&bad_st),
            Err(DeformSeriesError::CompatibilityIdentityFailed { .. })
                | Err(DeformSeriesError::TelescopingIdentityFailed { .. })
        ));

        // 8. Polydisc pole in cert_den on |s| <= r_s (factor 1 - 5s vanishes at s = 1/5).
        let pole_factor = linear_nk(ms, mt, 0, 0, 1, -5, 0)?;
        let mut pole_cert = valid;
        pole_cert.wz_cert.cert_num = poly_mul_nk(&pole_cert.wz_cert.cert_num, &pole_factor)?;
        pole_cert.wz_cert.cert_den = poly_mul_nk(&pole_cert.wz_cert.cert_den, &pole_factor)?;
        assert!(matches!(
            verify_two_index_deformed_sum(&pole_cert),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }

    fn nt_poly(terms: &[(usize, usize, i64)]) -> NtScalarPoly {
        NtScalarPoly {
            terms: terms
                .iter()
                .map(|&(deg_n, deg_t, c)| NtScalarTerm {
                    deg_n,
                    deg_t,
                    coeff: rat(c, 1),
                })
                .collect(),
        }
    }

    fn t_poly(coeffs: &[i64]) -> TScalarPoly {
        TScalarPoly {
            coeffs: coeffs.iter().map(|&c| rat(c, 1)).collect(),
        }
    }

    fn row138_shift_deformed_cert() -> ShiftDeformedTwoIndexSumCert {
        // Row 138 mixed-slope shift-deformed WZ pair (t = k + s):
        //   F(n, t) = -(1/2) / (2t + 2n + 1)^2 * (1)_n * (t + 1)_n / ((2t + n + 1)_n * (1/2)_n)
        //   F(0, t) = -1 / (2 * (2t + 1)^2)   =>  [s^1] F(0, k + s) = 2 / (2k + 1)^3
        //   G(n, t) = F(n, t) * (-2 * t * (2t + 3n + 2)) / ((n + 1) * (2n + 1))
        //   [s^1] G(m, s) = (m!)^2 / ((2m + 1)!!)^2 * (1/(m + 1) + 1/(2m + 1))
        //                 = 2, 5/54, 32/3375, ... for m = 0, 1, 2, ...
        //
        //   p_n0      = (n + 1) * (2t + n + 1) * (2t + 2n + 1)
        //   q_n0      = (2n + 1) * (2t + 2n + 3)^2
        //   p_k0      = (2t + 2n + 1) * (2t + n + 1) * (2t + n + 2)
        //   q_k0      = 2 * (t + 1) * (2t + 2n + 3)^2
        //   cert_num0 = -2 * t * (2t + 3n + 2)
        //   cert_den0 = (n + 1) * (2n + 1)
        ShiftDeformedTwoIndexSumCert {
            max_s: 4,
            n_start: 0,
            k_start: 0,
            p_n0: nt_poly(&[
                (3, 0, 2),
                (2, 1, 6),
                (2, 0, 5),
                (1, 2, 4),
                (1, 1, 10),
                (1, 0, 4),
                (0, 2, 4),
                (0, 1, 4),
                (0, 0, 1),
            ]),
            q_n0: nt_poly(&[
                (3, 0, 8),
                (2, 1, 16),
                (2, 0, 28),
                (1, 2, 8),
                (1, 1, 32),
                (1, 0, 30),
                (0, 2, 4),
                (0, 1, 12),
                (0, 0, 9),
            ]),
            p_k0: nt_poly(&[
                (3, 0, 2),
                (2, 1, 10),
                (2, 0, 7),
                (1, 2, 16),
                (1, 1, 22),
                (1, 0, 7),
                (0, 3, 8),
                (0, 2, 16),
                (0, 1, 10),
                (0, 0, 2),
            ]),
            q_k0: nt_poly(&[
                (2, 1, 8),
                (2, 0, 8),
                (1, 2, 16),
                (1, 1, 40),
                (1, 0, 24),
                (0, 3, 8),
                (0, 2, 32),
                (0, 1, 42),
                (0, 0, 18),
            ]),
            cert_num0: nt_poly(&[(1, 1, -6), (0, 2, -4), (0, 1, -4)]),
            cert_den0: nt_poly(&[(2, 0, 2), (1, 0, 3), (0, 0, 1)]),
            base_f_num: t_poly(&[-1]),
            base_f_den: t_poly(&[2, 8, 8]),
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

    #[test]
    fn verifies_shift_deformed_two_index_sum_row138() -> Result<(), Box<dyn std::error::Error>> {
        let cert = row138_shift_deformed_cert();
        let verdict = verify_shift_deformed_two_index_sum(&cert)?;
        assert_eq!(verdict.max_s, 4);
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.k_start, 0);
        assert_eq!(verdict.r_s, rat(1, 16));
        assert_eq!(verdict.growing_disc_eta, rat(1, 64));
        assert_eq!(verdict.growing_disc_k_start, 1);
        assert_eq!(verdict.growing_disc_n_start, 1);
        assert_eq!(verdict.growing_disc_n_ratio, rat(3, 4));
        assert_eq!(verdict.g_k_growth, Some(0));

        // Verify [s^1] F(0, k + s) == 2 / (2k + 1)^3 for k = 0..=4.
        for k in 0usize..=4 {
            let num = cert.base_f_num.eval_series_at_k_plus_s(k, cert.max_s)?;
            let den = cert.base_f_den.eval_series_at_k_plus_s(k, cert.max_s)?;
            let f0k = num.div(&den)?;
            let odd = (2 * k + 1) as i64;
            assert_eq!(f0k.coeff(1, 0), Some(&rat(2, odd * odd * odd)));
        }

        // Verify [s^1] G(m, s) for m = 0, 1, 2 gives 2, 5/54, 32/3375.
        let p_n_nk = cert.p_n0.to_nk_biv_poly(cert.max_s)?;
        let q_n_nk = cert.q_n0.to_nk_biv_poly(cert.max_s)?;
        let cert_num_nk = cert.cert_num0.to_nk_biv_poly(cert.max_s)?;
        let cert_den_nk = cert.cert_den0.to_nk_biv_poly(cert.max_s)?;
        let mut f_m_s = cert
            .base_f_num
            .eval_series_at_k_plus_s(0, cert.max_s)?
            .div(&cert.base_f_den.eval_series_at_k_plus_s(0, cert.max_s)?)?;
        let expected_g_s1 = [rat(2, 1), rat(5, 54), rat(32, 3375)];
        for (m, expected) in expected_g_s1.iter().enumerate() {
            let r_m_s = cert_num_nk
                .eval(m as i64, 0)?
                .div(&cert_den_nk.eval(m as i64, 0)?)?;
            let g_m_s = f_m_s.mul(&r_m_s)?;
            assert_eq!(g_m_s.coeff(0, 0), Some(&rat(0, 1)));
            assert_eq!(g_m_s.coeff(1, 0), Some(expected));
            let step = p_n_nk.eval(m as i64, 0)?.div(&q_n_nk.eval(m as i64, 0)?)?;
            f_m_s = f_m_s.mul(&step)?;
        }
        Ok(())
    }

    #[test]
    fn rejects_shift_deformed_two_index_sum_mutations() -> Result<(), Box<dyn std::error::Error>> {
        let valid = row138_shift_deformed_cert();
        verify_shift_deformed_two_index_sum(&valid)?;

        // 1. Wrong base_f_num fails base-F horizontal ratio binding in Q[t].
        let mut wrong_base_f = valid.clone();
        wrong_base_f.base_f_num = t_poly(&[-1, 1]);
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&wrong_base_f),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 2. Mutated p_n0 fails compatibility or WZ telescoping identity.
        let mut bad_pn0 = valid.clone();
        bad_pn0.p_n0.terms[0].coeff += rat(1, 1);
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&bad_pn0),
            Err(DeformSeriesError::CompatibilityIdentityFailed { .. })
                | Err(DeformSeriesError::TelescopingIdentityFailed { .. })
        ));

        // 3. Mutated cert_num0 with g_k_growth = +1 > 0 must reject.
        let mut growing_cert_num = valid.clone();
        growing_cert_num.cert_num0.terms.push(NtScalarTerm {
            deg_n: 0,
            deg_t: 3,
            coeff: rat(1, 1),
        });
        assert!(verify_shift_deformed_two_index_sum(&growing_cert_num).is_err());

        // 4. growing_disc_n_ratio = 1 (not strictly < 1) must reject.
        let mut bad_rn = valid.clone();
        bad_rn.growing_disc_n_ratio = rat(1, 1);
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&bad_rn),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 5. growing_disc_eta too large so (1 + eta)^deg >= 2 must reject.
        // Here q_n0 has deg_t = 2, and (1 + 9/20)^2 = 841/400 > 2 while 9/20 < 1/2.
        let mut large_eta = valid.clone();
        large_eta.growing_disc_eta = rat(9, 20);
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&large_eta),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 6. max_s = 0 must reject.
        let mut zero_max_s = valid.clone();
        zero_max_s.max_s = 0;
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&zero_max_s),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 7. Non-covering n_majorant (s0 = 1/32 < r_s = 1/16) must reject.
        let mut small_n_maj = valid.clone();
        small_n_maj.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 32),
            t0: rat(1, 4),
            ratio: rat(3, 4),
            start_index: 1,
        };
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&small_n_maj),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 8. Non-covering k_majorant (s0 = 1/32 < r_s = 1/16) must reject.
        let mut small_k_maj = valid.clone();
        small_k_maj.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 32),
            t0: rat(1, 4),
            alpha: rat(3, 2),
            shift: 4,
            start_index: 0,
        };
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&small_k_maj),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // 9. Unbounded vertical transition loop (n_maj_start = 10 > n_start + 8) must reject.
        let mut large_n_maj_start = valid;
        large_n_maj_start.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 16),
            t0: rat(1, 4),
            ratio: rat(3, 4),
            start_index: 10,
        };
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&large_n_maj_start),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));
        Ok(())
    }

    #[test]
    fn rejects_shift_deformed_untruncated_fixed_disc_violation()
    -> Result<(), Box<dyn std::error::Error>> {
        // Direct untruncated fixed-disc check: base_f_den(t) = 1 + 8*t + 32*t^2 has deg_t = 2 > max_s = 1.
        // Expanding t = dk + s gives (1 + 8*s + 32*s^2) + (8 + 64*s)*dk + 32*dk^2.
        // On |s| <= 1/10 at k_start = 0, truncating at max_s = 1 drops 32*s^2 and yields
        // constant lower bound 1 - 8/10 = 1/5 > 0 (and dk^1 bound 8 - 64/10 = 8/5 > 0),
        // while the exact untruncated lower bound is 1 - 8/10 - 32/100 = -3/25 < 0 (must reject).
        let quad_den = t_poly(&[1, 8, 32]).to_nt_poly();
        let quad_den_trunc = quad_den.to_nk_biv_poly(1)?;
        assert!(
            lower_bound_poly(
                &quad_den_trunc,
                0,
                0,
                &rat(1, 10),
                &rat(1, 4),
                1,
                "base_f_den"
            )
            .is_ok()
        );
        assert!(matches!(
            nt_fixed_disc_lower_poly(&quad_den, 0, 0, &rat(1, 10), 1, "base_f_den"),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));

        // End-to-end ShiftDeformedTwoIndexSumCert check: Row 138 with max_s = 1 and r_s = 9/40.
        // base_f_den(t) = 2 + 8*t + 8*t^2 has constant-in-k part 2 + 8*s + 8*s^2.
        // Truncated at max_s = 1: 2 - 8*(9/40) = 1/5 > 0 (would pass if truncated).
        // Untruncated: 2 - 8*(9/40) - 8*(81/1600) = -41/200 < 0 (must reject).
        let mut trunc_bypass = row138_shift_deformed_cert();
        trunc_bypass.max_s = 1;
        trunc_bypass.r_s = rat(9, 40);
        trunc_bypass.n_majorant = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(9, 40),
            t0: rat(1, 4),
            ratio: rat(9, 10),
            start_index: 1,
        };
        trunc_bypass.k_majorant = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(9, 40),
            t0: rat(1, 4),
            alpha: rat(3, 2),
            shift: 8,
            start_index: 0,
        };
        let bf_den_trunc = trunc_bypass.base_f_den.to_nt_poly().to_nk_biv_poly(1)?;
        assert!(
            lower_bound_poly(
                &bf_den_trunc,
                0,
                0,
                &rat(9, 40),
                &rat(1, 4),
                1,
                "base_f_den"
            )
            .is_ok()
        );
        assert!(matches!(
            verify_shift_deformed_two_index_sum(&trunc_bypass),
            Err(DeformSeriesError::InvalidTailMajorant(_))
        ));
        Ok(())
    }

    #[test]
    fn enforces_stage12_resource_caps_exactly() -> Result<(), Box<dyn std::error::Error>> {
        // 1. NkBivPoly accepts deg = 18 and 160 terms; rejects deg = 19 and 161 terms.
        let one = BivSeries::constant(1, 1, rat(1, 1))?;
        let ok_deg = NkBivPoly {
            max_s: 1,
            max_t: 1,
            terms: vec![NkTerm {
                deg_n: MAX_NK_DEGREE,
                deg_k: MAX_NK_DEGREE,
                coeff: one.clone(),
            }],
        };
        ok_deg.validate()?;

        let bad_deg = NkBivPoly {
            max_s: 1,
            max_t: 1,
            terms: vec![NkTerm {
                deg_n: MAX_NK_DEGREE + 1,
                deg_k: 0,
                coeff: one.clone(),
            }],
        };
        assert!(matches!(
            bad_deg.validate(),
            Err(DeformSeriesError::InvalidPoly(_))
        ));

        let mut terms_ok = Vec::with_capacity(MAX_POLY_TERMS);
        for idx in 0..MAX_POLY_TERMS {
            terms_ok.push(NkTerm {
                deg_n: idx / (MAX_NK_DEGREE + 1),
                deg_k: idx % (MAX_NK_DEGREE + 1),
                coeff: one.clone(),
            });
        }
        let ok_count = NkBivPoly {
            max_s: 1,
            max_t: 1,
            terms: terms_ok.clone(),
        };
        ok_count.validate()?;

        let mut terms_bad = terms_ok;
        terms_bad.push(NkTerm {
            deg_n: MAX_POLY_TERMS / (MAX_NK_DEGREE + 1),
            deg_k: MAX_POLY_TERMS % (MAX_NK_DEGREE + 1),
            coeff: one,
        });
        let bad_count = NkBivPoly {
            max_s: 1,
            max_t: 1,
            terms: terms_bad,
        };
        assert!(matches!(
            bad_count.validate(),
            Err(DeformSeriesError::InvalidPoly(_))
        ));

        // 2. NtScalarPoly and TScalarPoly enforce the same MAX_NK_DEGREE = 18 / MAX_POLY_TERMS = 160 caps.
        let mut nt_terms = Vec::with_capacity(MAX_POLY_TERMS);
        for idx in 0..MAX_POLY_TERMS {
            nt_terms.push(NtScalarTerm {
                deg_n: idx / (MAX_NK_DEGREE + 1),
                deg_t: idx % (MAX_NK_DEGREE + 1),
                coeff: rat(1, 1),
            });
        }
        NtScalarPoly {
            terms: nt_terms.clone(),
        }
        .validate()?;
        nt_terms.push(NtScalarTerm {
            deg_n: MAX_NK_DEGREE + 1,
            deg_t: 0,
            coeff: rat(1, 1),
        });
        assert!(matches!(
            NtScalarPoly { terms: nt_terms }.validate(),
            Err(DeformSeriesError::InvalidPoly(_))
        ));

        let t_ok = TScalarPoly {
            coeffs: vec![rat(1, 1); MAX_NK_DEGREE + 1],
        };
        t_ok.validate()?;
        let t_bad = TScalarPoly {
            coeffs: vec![rat(1, 1); MAX_NK_DEGREE + 2],
        };
        assert!(matches!(
            t_bad.validate(),
            Err(DeformSeriesError::InvalidPoly(_))
        ));
        Ok(())
    }

    fn nt_map_mul_lin(
        poly: &BTreeMap<(usize, usize), BigRational>,
        alpha: &BigRational,
        beta: &BigRational,
        gamma: &BigRational,
    ) -> BTreeMap<(usize, usize), BigRational> {
        let mut out = BTreeMap::new();
        for (&(dn, dt), c) in poly {
            if c.is_zero() {
                continue;
            }
            if !alpha.is_zero() {
                *out.entry((dn + 1, dt)).or_insert_with(BigRational::zero) += c * alpha;
            }
            if !beta.is_zero() {
                *out.entry((dn, dt + 1)).or_insert_with(BigRational::zero) += c * beta;
            }
            if !gamma.is_zero() {
                *out.entry((dn, dt)).or_insert_with(BigRational::zero) += c * gamma;
            }
        }
        out.retain(|_, v| !v.is_zero());
        out
    }

    fn nt_map_to_poly_test(map: &BTreeMap<(usize, usize), BigRational>) -> NtScalarPoly {
        let terms = map
            .iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|(&(deg_n, deg_t), c)| NtScalarTerm {
                deg_n,
                deg_t,
                coeff: c.clone(),
            })
            .collect();
        NtScalarPoly { terms }
    }

    fn uni_trim_test(mut v: Vec<BigRational>) -> Vec<BigRational> {
        while v.last().is_some_and(Zero::is_zero) {
            v.pop();
        }
        v
    }

    fn uni_sub_test(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
        let len = a.len().max(b.len());
        let mut out = vec![BigRational::zero(); len];
        for (i, c) in a.iter().enumerate() {
            out[i] += c;
        }
        for (i, c) in b.iter().enumerate() {
            out[i] -= c;
        }
        uni_trim_test(out)
    }

    fn uni_add_test(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
        let len = a.len().max(b.len());
        let mut out = vec![BigRational::zero(); len];
        for (i, c) in a.iter().enumerate() {
            out[i] += c;
        }
        for (i, c) in b.iter().enumerate() {
            out[i] += c;
        }
        uni_trim_test(out)
    }

    fn solve_linear_rat_test(
        mut mat: Vec<Vec<BigRational>>,
        mut rhs: Vec<BigRational>,
        cols: usize,
    ) -> Result<Vec<BigRational>, Box<dyn std::error::Error>> {
        let rows = mat.len();
        let mut pivot_cols = Vec::new();
        let mut row_idx = 0usize;
        for c in 0..cols {
            let Some(piv) = (row_idx..rows).find(|&r| !mat[r][c].is_zero()) else {
                continue;
            };
            mat.swap(row_idx, piv);
            rhs.swap(row_idx, piv);
            let inv = mat[row_idx][c].recip();
            for cell in &mut mat[row_idx][c..cols] {
                *cell *= &inv;
            }
            rhs[row_idx] *= &inv;
            for r in 0..rows {
                if r == row_idx || mat[r][c].is_zero() {
                    continue;
                }
                let f = mat[r][c].clone();
                for col in c..cols {
                    let sub = &f * &mat[row_idx][col];
                    mat[r][col] -= sub;
                }
                let sub_r = &f * &rhs[row_idx];
                rhs[r] -= sub_r;
            }
            pivot_cols.push((row_idx, c));
            row_idx += 1;
            if row_idx == rows {
                break;
            }
        }
        for val in rhs.iter().take(rows).skip(row_idx) {
            if !val.is_zero() {
                return Err("inconsistent linear system".into());
            }
        }
        let mut sol = vec![BigRational::zero(); cols];
        for (r, c) in pivot_cols {
            sol[c] = rhs[r].clone();
        }
        Ok(sol)
    }

    fn lagrange_interpolate_test(vals: &[BigRational]) -> Vec<BigRational> {
        let n = vals.len();
        let mut poly = Vec::new();
        for (i, yi) in vals.iter().enumerate() {
            if yi.is_zero() {
                continue;
            }
            let mut basis = vec![BigRational::one()];
            let mut denom = BigRational::one();
            for j in 0..n {
                if i == j {
                    continue;
                }
                let lin = vec![-rat(j as i64, 1), BigRational::one()];
                basis = poly_t_mul(&basis, &lin);
                denom *= rat(i as i64 - j as i64, 1);
            }
            let scale = yi / denom;
            let scaled: Vec<BigRational> = basis.into_iter().map(|c| c * &scale).collect();
            poly = uni_add_test(&poly, &scaled);
        }
        uni_trim_test(poly)
    }

    fn build_dougall_4111_saddle_cert()
    -> Result<SaddleShiftDeformedWzCert, Box<dyn std::error::Error>> {
        // Positive-step Dougall (4, 1, 1, 1) at (a0, b0, c0, d0) = (1, 1/2, 1/2, 1/2):
        //   F(0, t) = 1 / (2*t + 1)^2, sum_{k >= 0} F(N, k) = 1 for all N >= 0.
        //   p_n0 / q_n0 has (n + 1/2)^3 cancelled out cleanly so:
        //   p_n0 = 64 * (4n + 2t + 5) * prod_{j=1}^4 (4n + t + j) * (n + t + 1/2)^3 * (n + 1)^3
        //   q_n0 = (4n + 2t + 1) * (n + 1/2) * ((3n + t + 3/2)(3n + t + 5/2)(3n + t + 7/2))^3
        let one = rat(1, 1);
        let zero = rat(0, 1);
        let half = rat(1, 2);

        let p_n0_factors = FactoredNtPoly {
            coeff: rat(64, 1),
            factors: vec![
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: rat(2, 1),
                    gamma: rat(5, 1),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: one.clone(),
                    gamma: rat(1, 1),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: one.clone(),
                    gamma: rat(2, 1),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: one.clone(),
                    gamma: rat(3, 1),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: one.clone(),
                    gamma: rat(4, 1),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: one.clone(),
                    beta: one.clone(),
                    gamma: half.clone(),
                    power: 3,
                },
                LinearNtFactor {
                    alpha: one.clone(),
                    beta: zero.clone(),
                    gamma: one.clone(),
                    power: 3,
                },
            ],
        };

        let q_n0_factors = FactoredNtPoly {
            coeff: one.clone(),
            factors: vec![
                LinearNtFactor {
                    alpha: rat(4, 1),
                    beta: rat(2, 1),
                    gamma: one.clone(),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: one.clone(),
                    beta: zero.clone(),
                    gamma: half.clone(),
                    power: 1,
                },
                LinearNtFactor {
                    alpha: rat(3, 1),
                    beta: one.clone(),
                    gamma: rat(3, 2),
                    power: 3,
                },
                LinearNtFactor {
                    alpha: rat(3, 1),
                    beta: one.clone(),
                    gamma: rat(5, 2),
                    power: 3,
                },
                LinearNtFactor {
                    alpha: rat(3, 1),
                    beta: one.clone(),
                    gamma: rat(7, 2),
                    power: 3,
                },
            ],
        };

        let expand_factored = |f: &FactoredNtPoly| -> BTreeMap<(usize, usize), BigRational> {
            let mut acc = BTreeMap::new();
            acc.insert((0usize, 0usize), f.coeff.clone());
            for fac in &f.factors {
                for _ in 0..fac.power {
                    acc = nt_map_mul_lin(&acc, &fac.alpha, &fac.beta, &fac.gamma);
                }
            }
            acc
        };

        let pn = expand_factored(&p_n0_factors);
        let qn = expand_factored(&q_n0_factors);

        let mut unit = BTreeMap::new();
        unit.insert((0usize, 0usize), one.clone());

        let mut pk = nt_map_mul_lin(&unit, &rat(4, 1), &rat(2, 1), &rat(3, 1));
        pk = nt_map_mul_lin(&pk, &rat(4, 1), &one, &one);
        for _ in 0..3 {
            pk = nt_map_mul_lin(&pk, &one, &one, &half);
        }

        let mut qk = nt_map_mul_lin(&unit, &rat(4, 1), &rat(2, 1), &one);
        qk = nt_map_mul_lin(&qk, &zero, &one, &one);
        for _ in 0..3 {
            qk = nt_map_mul_lin(&qk, &rat(3, 1), &one, &rat(3, 2));
        }

        let mut cden = nt_map_mul_lin(&unit, &one, &zero, &half);
        cden = nt_map_mul_lin(&cden, &rat(4, 1), &rat(2, 1), &one);
        for _ in 0..3 {
            cden = nt_map_mul_lin(&cden, &rat(3, 1), &one, &rat(3, 2));
            cden = nt_map_mul_lin(&cden, &rat(3, 1), &one, &rat(5, 2));
        }

        let eval_at_n =
            |map: &BTreeMap<(usize, usize), BigRational>, nv: usize| -> Vec<BigRational> {
                let max_t = map.keys().map(|&(_, dt)| dt).max().unwrap_or(0);
                let mut out = vec![BigRational::zero(); max_t + 1];
                let nb = BigInt::from(nv);
                for (&(dn, dt), v) in map {
                    out[dt] += v * BigRational::from_integer(nb.pow(dn as u32));
                }
                uni_trim_test(out)
            };

        let deg_t_target = 8usize;
        let deg_n_target = 10usize;
        let num_n_pts = deg_n_target + 1;
        let mut per_t_samples: Vec<Vec<BigRational>> =
            vec![Vec::with_capacity(num_n_pts); deg_t_target + 1];

        for nv in 0..num_n_pts {
            let pnv = eval_at_n(&pn, nv);
            let qnv = eval_at_n(&qn, nv);
            let pkv = eval_at_n(&pk, nv);
            let qkv = eval_at_n(&qk, nv);
            let dnv = eval_at_n(&cden, nv);
            let dnv1 = poly_t_shift_plus_one(&dnv);

            let rhs_poly = poly_t_mul(
                &poly_t_mul(&uni_sub_test(&pnv, &qnv), &qkv),
                &poly_t_mul(&dnv, &dnv1),
            );
            let coeff_a1 = poly_t_mul(&poly_t_mul(&pkv, &dnv), &qnv);
            let coeff_a0 = poly_t_mul(&poly_t_mul(&qkv, &dnv1), &qnv);

            let cols = deg_t_target + 1;
            let mut basis_polys = Vec::with_capacity(cols);
            let mut max_deg = rhs_poly.len();
            for j in 0..cols {
                let mut tj = vec![BigRational::zero(); j + 1];
                tj[j] = one.clone();
                let tj1 = poly_t_shift_plus_one(&tj);
                let col_poly =
                    uni_sub_test(&poly_t_mul(&coeff_a1, &tj1), &poly_t_mul(&coeff_a0, &tj));
                max_deg = max_deg.max(col_poly.len());
                basis_polys.push(col_poly);
            }
            let mut mat = vec![vec![BigRational::zero(); cols]; max_deg];
            let mut rhs = vec![BigRational::zero(); max_deg];
            for (r, v) in rhs_poly.iter().enumerate() {
                rhs[r] = v.clone();
            }
            for (c_idx, bpoly) in basis_polys.iter().enumerate() {
                for (r, v) in bpoly.iter().enumerate() {
                    mat[r][c_idx] = v.clone();
                }
            }
            let sol = solve_linear_rat_test(mat, rhs, cols)?;
            for j in 0..cols {
                per_t_samples[j].push(sol[j].clone());
            }
        }

        let mut cnum: BTreeMap<(usize, usize), BigRational> = BTreeMap::new();
        for (dt, vals) in per_t_samples.iter().enumerate() {
            let interp = lagrange_interpolate_test(vals);
            for (dn, v) in interp.into_iter().enumerate() {
                if !v.is_zero() {
                    cnum.insert((dn, dt), v);
                }
            }
        }

        Ok(SaddleShiftDeformedWzCert {
            max_s: 4,
            n_start: 0,
            k_start: 0,
            p_n0: nt_map_to_poly_test(&pn),
            q_n0: nt_map_to_poly_test(&qn),
            p_k0: nt_map_to_poly_test(&pk),
            q_k0: nt_map_to_poly_test(&qk),
            cert_num0: nt_map_to_poly_test(&cnum),
            cert_den0: nt_map_to_poly_test(&cden),
            base_f_num: TScalarPoly {
                coeffs: vec![one.clone()],
            },
            base_f_den: TScalarPoly {
                coeffs: vec![one.clone(), rat(4, 1), rat(4, 1)],
            },
            r_s: rat(1, 64),
            k_majorant: TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 64),
                t0: rat(1, 16),
                alpha: rat(3, 2),
                shift: 12,
                start_index: 0,
            },
            n_col_maj: 2,
            col_n_ratio: rat(9, 10),
            p_n0_factors,
            q_n0_factors,
            base_f_num_factors: FactoredNtPoly {
                coeff: one.clone(),
                factors: Vec::new(),
            },
            base_f_den_factors: FactoredNtPoly {
                coeff: one,
                factors: vec![LinearNtFactor {
                    alpha: zero,
                    beta: rat(2, 1),
                    gamma: rat(1, 1),
                    power: 2,
                }],
            },
            lambda_1: rat(1, 10),
            lambda_2: rat(2, 5),
            lambda_split: rat(1, 2),
            n0: 32,
            c_curv: rat(70, 1),
        })
    }

    #[test]
    fn verifies_saddle_shift_dougall_4111_positive_orders() -> Result<(), Box<dyn std::error::Error>>
    {
        let cert = build_dougall_4111_saddle_cert()?;
        let verdict = verify_saddle_shift_deformed_two_index_sum(&cert)?;
        assert_eq!(verdict.evidence, EvidenceLevel::Proved);
        assert_eq!(verdict.max_s, 4);
        assert_eq!(verdict.f_sign, 1);
        assert_eq!(verdict.n_col_maj, 2);
        assert_eq!(verdict.col_n_ratio, rat(9, 10));

        // JSON round-trip check.
        let json = serde_json::to_string(&cert)?;
        let decoded: SaddleShiftDeformedWzCert = serde_json::from_str(&json)?;
        let v2 = verify_saddle_shift_deformed_two_index_sum(&decoded)?;
        assert_eq!(v2, verdict);
        Ok(())
    }

    #[test]
    fn rejects_saddle_shift_mutations_and_nonvanishing_s1() -> Result<(), Box<dyn std::error::Error>>
    {
        let base = build_dougall_4111_saddle_cert()?;

        // Mutation 1: max_s = 0 must be rejected (never prove a = 0 where S_inf(0) = 1 != 0).
        let mut m_zero_s = base.clone();
        m_zero_s.max_s = 0;
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_zero_s),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 2: wrong linear factorization witness for p_n0.
        let mut m_bad_fac = base.clone();
        m_bad_fac.p_n0_factors.factors[0].gamma += rat(1, 1);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_bad_fac),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 3: mutated p_n0 polynomial breaks cleared WZ telescoping identity.
        let mut m_bad_pn = base.clone();
        if let Some(t) = m_bad_pn.p_n0.terms.first_mut() {
            t.coeff += rat(1, 1);
        }
        assert!(verify_saddle_shift_deformed_two_index_sum(&m_bad_pn).is_err());

        // Mutation 4: failing fixed-column vertical contraction (ratio 1/2 < 16384/19683).
        let mut m_bad_col = base.clone();
        m_bad_col.col_n_ratio = rat(1, 2);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_bad_col),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 5: non-vanishing [s^1] counterexample F(n, t) = 1 / (t + 1)^2, G = 0
        // (valid WZ pair & k_majorant, but [s^1] S_N(s) = -2*zeta(3) != 0 while sum G = 0).
        let nonvanish = SaddleShiftDeformedWzCert {
            max_s: 2,
            n_start: 0,
            k_start: 0,
            p_n0: NtScalarPoly {
                terms: vec![NtScalarTerm {
                    deg_n: 0,
                    deg_t: 0,
                    coeff: rat(1, 1),
                }],
            },
            q_n0: NtScalarPoly {
                terms: vec![NtScalarTerm {
                    deg_n: 0,
                    deg_t: 0,
                    coeff: rat(1, 1),
                }],
            },
            p_k0: TScalarPoly {
                coeffs: vec![rat(1, 1), rat(2, 1), rat(1, 1)],
            }
            .to_nt_poly(),
            q_k0: TScalarPoly {
                coeffs: vec![rat(4, 1), rat(4, 1), rat(1, 1)],
            }
            .to_nt_poly(),
            cert_num0: NtScalarPoly { terms: Vec::new() },
            cert_den0: NtScalarPoly {
                terms: vec![NtScalarTerm {
                    deg_n: 0,
                    deg_t: 0,
                    coeff: rat(1, 1),
                }],
            },
            base_f_num: TScalarPoly {
                coeffs: vec![rat(1, 1)],
            },
            base_f_den: TScalarPoly {
                coeffs: vec![rat(1, 1), rat(2, 1), rat(1, 1)],
            },
            r_s: rat(1, 16),
            k_majorant: TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 16),
                t0: rat(1, 16),
                alpha: rat(3, 2),
                shift: 8,
                start_index: 0,
            },
            n_col_maj: 0,
            col_n_ratio: rat(9, 10),
            p_n0_factors: FactoredNtPoly {
                coeff: rat(1, 1),
                factors: Vec::new(),
            },
            q_n0_factors: FactoredNtPoly {
                coeff: rat(1, 1),
                factors: Vec::new(),
            },
            base_f_num_factors: FactoredNtPoly {
                coeff: rat(1, 1),
                factors: Vec::new(),
            },
            base_f_den_factors: FactoredNtPoly {
                coeff: rat(1, 1),
                factors: vec![LinearNtFactor {
                    alpha: rat(0, 1),
                    beta: rat(1, 1),
                    gamma: rat(1, 1),
                    power: 2,
                }],
            },
            lambda_1: rat(1, 10),
            lambda_2: rat(2, 5),
            lambda_split: rat(1, 2),
            n0: 32,
            c_curv: rat(60, 1),
        };
        assert!(verify_saddle_shift_deformed_two_index_sum(&nonvanish).is_err());

        // Mutation 6: c_curv too small (cannot bound curvature magnitude ~50 on [lambda_1*N, lambda_2*N]).
        let mut m_small_curv = base.clone();
        m_small_curv.c_curv = rat(1, 1);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_small_curv),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 7: lambda_1 past the saddle peak (d1(lambda_1 * N) < 0 instead of > 0).
        let mut m_bad_l1 = base.clone();
        m_bad_l1.lambda_1 = rat(7, 20);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_bad_l1),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 8: lambda_2 before the saddle peak (d1(lambda_2 * N) > 0 instead of < 0).
        let mut m_bad_l2 = base.clone();
        m_bad_l2.lambda_2 = rat(3, 20);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_bad_l2),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        // Mutation 9: lambda_split into positive-curvature tail (u = 2 has d2 > 0).
        let mut m_bad_split = base;
        m_bad_split.lambda_split = rat(2, 1);
        assert!(matches!(
            verify_saddle_shift_deformed_two_index_sum(&m_bad_split),
            Err(DeformSeriesError::InvalidTwoIndexBoundary(_))
        ));

        Ok(())
    }
}
