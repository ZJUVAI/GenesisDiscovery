//! Exact pure-Rust verifier for higher-order creative telescoping certificates,
//! finite hypergeometric sum transformations, and weighted infinite series equalities.
//!
//! All checks use exact `BigInt` and `BigRational` arithmetic with strict input caps,
//! uniform non-vanishing certificates on affine denominators, canonical bivariate
//! polynomial identity normalization, and exact rational majorant contraction bounds.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

/// Maximum number of coefficients allowed in an input [`UniPolyQ`] (degree `<= 24`).
pub const MAX_UNIPOLY_LEN: usize = 25;

/// Maximum bit width allowed for numerator or denominator of an input `BigRational`.
pub const MAX_RAT_BITS: u64 = 8192;

/// Maximum number of terms allowed in an input [`BivPolyQ`].
pub const MAX_BIV_INPUT_TERMS: usize = 128;

/// Maximum degree in `n` or `k` allowed in an input [`BivPolyQ`].
pub const MAX_BIV_INPUT_DEG: usize = 16;

/// Maximum degree in `n` or `k` allowed in internal bivariate polynomial arithmetic.
const MAX_BIV_WORK_DEG: usize = 80;

/// Maximum number of terms allowed in internal bivariate polynomial arithmetic.
const MAX_BIV_WORK_TERMS: usize = 16_384;

/// Maximum recurrence order supported by [`FiniteCreativeTelescopingCert`].
pub const MAX_ORDER: usize = 4;

/// Maximum starting index `n_start` or `n_contraction_start` allowed in certificates.
pub const MAX_N_START: usize = 100;

/// Maximum number of affine denominator factors in a summand or certificate.
pub const MAX_DEN_FACTORS: usize = 16;

/// Maximum number of extra binomial or Pochhammer factors in a summand or closed term.
pub const MAX_EXTRA_FACTORS: usize = 8;

/// Errors returned by creative telescoping and series transformation verification.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CtError {
    #[error("invalid rational scalar: {0}")]
    InvalidRational(String),
    #[error("input limit exceeded: {0}")]
    InputLimitExceeded(String),
    #[error("internal work limit exceeded: {0}")]
    WorkLimitExceeded(String),
    #[error("invalid certificate parameter: {0}")]
    InvalidParameter(String),
    #[error("non-vanishing check failed: {0}")]
    NonVanishingCheckFailed(String),
    #[error("nonnegativity check failed: {0}")]
    NonNegativityCheckFailed(String),
    #[error("division by zero during exact evaluation: {0}")]
    DivisionByZero(String),
    #[error("boundary vanishing failed at k = 0: {0}")]
    BoundaryVanishingFailed(String),
    #[error("cleared creative telescoping polynomial identity failed: {0}")]
    IdentityMismatch(String),
    #[error("exact numerical recurrence cross-check failed at n = {0}")]
    RecurrenceCrossCheckFailed(usize),
    #[error("recurrence mismatch between LHS and RHS: {0}")]
    RecurrenceMismatch(String),
    #[error("base-case equality failed at n = {0}")]
    BaseCaseMismatch(usize),
    #[error("convergence check failed: {0}")]
    ConvergenceCheckFailed(String),
}

fn validate_rat(r: &BigRational, label: &str) -> Result<(), CtError> {
    if !r.denom().is_positive() {
        return Err(CtError::InvalidRational(format!(
            "{label} has non-positive denominator"
        )));
    }
    if r.numer().bits() > MAX_RAT_BITS || r.denom().bits() > MAX_RAT_BITS {
        return Err(CtError::InvalidRational(format!(
            "{label} exceeds {MAX_RAT_BITS}-bit cap"
        )));
    }
    Ok(())
}

fn validate_nonzero_rat(r: &BigRational, label: &str) -> Result<(), CtError> {
    validate_rat(r, label)?;
    if r.is_zero() {
        return Err(CtError::InvalidParameter(format!(
            "{label} must be non-zero"
        )));
    }
    Ok(())
}

fn rat_int(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn rat_usize(v: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn rat_i128(v: i128) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn pow_rat_usize(base: &BigRational, exp: usize) -> BigRational {
    let mut result = BigRational::one();
    let mut acc = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result *= &acc;
        }
        e >>= 1;
        if e > 0 {
            acc = &acc * &acc;
        }
    }
    result
}

fn pow_bigint_usize(base: &BigInt, exp: usize) -> BigInt {
    let mut result = BigInt::one();
    let mut acc = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result *= &acc;
        }
        e >>= 1;
        if e > 0 {
            acc = &acc * &acc;
        }
    }
    result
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

fn exact_pochhammer(start: &BigRational, len: usize) -> BigRational {
    let mut acc = BigRational::one();
    for i in 0..len {
        acc *= start + rat_usize(i);
    }
    acc
}

/// Exact univariate polynomial in `Q[n]`: `sum_{i=0}^{d} coeffs[i] * n^i`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UniPolyQ {
    pub coeffs: Vec<BigRational>,
}

impl UniPolyQ {
    /// Zero polynomial.
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    /// Constant polynomial `1`.
    pub fn one() -> Self {
        Self {
            coeffs: vec![BigRational::one()],
        }
    }

    /// Constant polynomial `c`.
    pub fn constant(c: BigRational) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self { coeffs: vec![c] }
        }
    }

    /// Linear polynomial `c0 + c1 * n`.
    pub fn linear(c0: BigRational, c1: BigRational) -> Self {
        let mut p = Self {
            coeffs: vec![c0, c1],
        };
        p.trim();
        p
    }

    /// Construct from integer coefficients `[c0, c1, ...]`.
    pub fn from_ints(cs: &[i64]) -> Self {
        let mut p = Self {
            coeffs: cs.iter().map(|&c| rat_int(c)).collect(),
        };
        p.trim();
        p
    }

    fn trim(&mut self) {
        while self.coeffs.last().is_some_and(Zero::is_zero) {
            self.coeffs.pop();
        }
    }

    /// Validate input length and scalar bit caps.
    pub fn validate(&self) -> Result<(), CtError> {
        if self.coeffs.len() > MAX_UNIPOLY_LEN {
            return Err(CtError::InputLimitExceeded(format!(
                "UniPolyQ length {} exceeds cap {MAX_UNIPOLY_LEN}",
                self.coeffs.len()
            )));
        }
        for (i, c) in self.coeffs.iter().enumerate() {
            validate_rat(c, &format!("UniPolyQ coeff[{i}]"))?;
        }
        Ok(())
    }

    /// Degree of the polynomial (`0` for the zero polynomial).
    pub fn deg(&self) -> usize {
        for i in (0..self.coeffs.len()).rev() {
            if !self.coeffs[i].is_zero() {
                return i;
            }
        }
        0
    }

    /// True if all coefficients are zero.
    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(Zero::is_zero)
    }

    /// Evaluate at an exact rational `x`.
    pub fn eval(&self, x: &BigRational) -> BigRational {
        let mut acc = BigRational::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc * x + c;
        }
        acc
    }

    /// Evaluate at an integer `n`.
    pub fn eval_int(&self, n: i64) -> BigRational {
        self.eval(&rat_int(n))
    }

    /// Exact polynomial addition.
    pub fn add(&self, other: &Self) -> Self {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let b = other
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            coeffs.push(a + b);
        }
        let mut p = Self { coeffs };
        p.trim();
        p
    }

    /// Exact polynomial subtraction.
    pub fn sub(&self, other: &Self) -> Self {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            let a = self
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let b = other
                .coeffs
                .get(i)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            coeffs.push(a - b);
        }
        let mut p = Self { coeffs };
        p.trim();
        p
    }

    /// Exact polynomial multiplication.
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut coeffs = vec![BigRational::zero(); self.coeffs.len() + other.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in other.coeffs.iter().enumerate() {
                if !b.is_zero() {
                    coeffs[i + j] = &coeffs[i + j] + a * b;
                }
            }
        }
        let mut p = Self { coeffs };
        p.trim();
        p
    }

    /// Exact scalar multiplication.
    pub fn scale(&self, factor: &BigRational) -> Self {
        if factor.is_zero() || self.is_zero() {
            return Self::zero();
        }
        let mut p = Self {
            coeffs: self.coeffs.iter().map(|c| c * factor).collect(),
        };
        p.trim();
        p
    }

    /// Raise polynomial to a non-negative integer power.
    pub fn pow(&self, exp: usize) -> Self {
        let mut result = Self::one();
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        result
    }

    /// Compute `P(n + delta)` exactly.
    pub fn shift(&self, delta: i64) -> Self {
        if delta == 0 || self.is_zero() {
            let mut p = self.clone();
            p.trim();
            return p;
        }
        let lin = Self::linear(rat_int(delta), BigRational::one());
        let mut acc = Self::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc.mul(&lin).add(&Self::constant(c.clone()));
        }
        acc
    }

    /// Certify strict uniform sign on all `n >= n_start` by shifting `n -> n_start + m`
    /// and requiring constant term `!= 0` and all coefficients of `m^i` to share that sign.
    pub fn shifted_nonneg_nonvanishing(&self, n_start: usize) -> Result<i8, CtError> {
        let delta = i64::try_from(n_start)
            .map_err(|_| CtError::InvalidParameter("n_start overflows i64".into()))?;
        let shifted = self.shift(delta);
        let c0 = shifted
            .coeffs
            .first()
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if c0.is_zero() {
            return Err(CtError::NonVanishingCheckFailed(format!(
                "polynomial vanishes at n = {n_start}"
            )));
        }
        let sign: i8 = if c0.is_positive() { 1 } else { -1 };
        for (i, c) in shifted.coeffs.iter().enumerate().skip(1) {
            let bad = if sign > 0 {
                c.is_negative()
            } else {
                c.is_positive()
            };
            if bad {
                return Err(CtError::NonVanishingCheckFailed(format!(
                    "shifted coefficient m^{i} has opposite sign to constant term at n_start = {n_start}"
                )));
            }
        }
        Ok(sign)
    }

    /// Certify `P(n) >= 0` for all `n >= n_start` by shifting `n -> n_start + m`
    /// and requiring all coefficients of `m^i` to be non-negative.
    pub fn shifted_nonneg(&self, n_start: usize) -> Result<(), CtError> {
        let delta = i64::try_from(n_start)
            .map_err(|_| CtError::InvalidParameter("n_start overflows i64".into()))?;
        let shifted = self.shift(delta);
        for (i, c) in shifted.coeffs.iter().enumerate() {
            if c.is_negative() {
                return Err(CtError::NonNegativityCheckFailed(format!(
                    "shifted coefficient m^{i} is negative at n_start = {n_start}"
                )));
            }
        }
        Ok(())
    }
}

/// Single monomial term `coeff * n^deg_n * k^deg_k` of a bivariate polynomial in `Q[n, k]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BivTermQ {
    pub deg_n: usize,
    pub deg_k: usize,
    pub coeff: BigRational,
}

/// Exact bivariate polynomial in `Q[n, k]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BivPolyQ {
    pub terms: Vec<BivTermQ>,
}

impl BivPolyQ {
    /// Zero polynomial.
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    /// Constant polynomial `1`.
    pub fn one() -> Self {
        Self {
            terms: vec![BivTermQ {
                deg_n: 0,
                deg_k: 0,
                coeff: BigRational::one(),
            }],
        }
    }

    /// Construct from integer tuples `(deg_n, deg_k, coeff)`.
    pub fn from_int_terms(items: &[(usize, usize, i64)]) -> Self {
        let terms = items
            .iter()
            .filter(|(_, _, c)| *c != 0)
            .map(|&(deg_n, deg_k, c)| BivTermQ {
                deg_n,
                deg_k,
                coeff: rat_int(c),
            })
            .collect();
        Self { terms }
    }

    /// Validate input term count, degree caps, and rational scalar bit caps.
    pub fn validate(&self) -> Result<(), CtError> {
        if self.terms.len() > MAX_BIV_INPUT_TERMS {
            return Err(CtError::InputLimitExceeded(format!(
                "BivPolyQ has {} terms, cap is {MAX_BIV_INPUT_TERMS}",
                self.terms.len()
            )));
        }
        for (i, t) in self.terms.iter().enumerate() {
            if t.deg_n > MAX_BIV_INPUT_DEG || t.deg_k > MAX_BIV_INPUT_DEG {
                return Err(CtError::InputLimitExceeded(format!(
                    "BivPolyQ term[{i}] degree ({}, {}) exceeds cap {MAX_BIV_INPUT_DEG}",
                    t.deg_n, t.deg_k
                )));
            }
            validate_rat(&t.coeff, &format!("BivPolyQ term[{i}]"))?;
        }
        Ok(())
    }

    fn to_map(&self) -> Result<BivPolyMap, CtError> {
        BivPolyMap::from_biv_poly(self)
    }

    /// Maximum degree in `n` after canonicalizing duplicate terms (`0` for zero polynomial).
    pub fn deg_n(&self) -> usize {
        self.to_map().map_or(0, |m| m.deg_n())
    }

    /// Maximum degree in `k` after canonicalizing duplicate terms (`0` for zero polynomial).
    pub fn deg_k(&self) -> usize {
        self.to_map().map_or(0, |m| m.deg_k())
    }

    /// True if identically zero in `Q[n, k]`.
    pub fn is_zero(&self) -> bool {
        self.to_map().is_ok_and(|m| m.is_zero())
    }

    /// Evaluate at integers `(n, k)`.
    pub fn eval_int(&self, n: i64, k: i64) -> BigRational {
        let nq = rat_int(n);
        let kq = rat_int(k);
        let mut acc = BigRational::zero();
        for t in &self.terms {
            if !t.coeff.is_zero() {
                acc += &t.coeff * pow_rat_usize(&nq, t.deg_n) * pow_rat_usize(&kq, t.deg_k);
            }
        }
        acc
    }

    /// Exact bivariate addition.
    pub fn add(&self, other: &Self) -> Result<Self, CtError> {
        Ok(self.to_map()?.add(&other.to_map()?)?.to_biv_poly())
    }

    /// Exact bivariate subtraction.
    pub fn sub(&self, other: &Self) -> Result<Self, CtError> {
        Ok(self.to_map()?.sub(&other.to_map()?)?.to_biv_poly())
    }

    /// Exact bivariate multiplication.
    pub fn mul(&self, other: &Self) -> Result<Self, CtError> {
        Ok(self.to_map()?.mul(&other.to_map()?)?.to_biv_poly())
    }

    /// Exact scalar multiplication.
    pub fn scale(&self, factor: &BigRational) -> Result<Self, CtError> {
        Ok(self.to_map()?.scale(factor).to_biv_poly())
    }

    /// Exact coordinate shift `P(n + dn, k + dk)`.
    pub fn shift(&self, dn: i64, dk: i64) -> Result<Self, CtError> {
        Ok(self.to_map()?.shift(dn, dk)?.to_biv_poly())
    }
}

/// Canonical sparse bivariate polynomial over `Q[n, k]` with hard work limits.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BivPolyMap {
    terms: BTreeMap<(usize, usize), BigRational>,
}

impl BivPolyMap {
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

    fn from_unipoly_n(p: &UniPolyQ) -> Result<Self, CtError> {
        let mut out = Self::zero();
        for (i, c) in p.coeffs.iter().enumerate() {
            out.add_term(i, 0, c)?;
        }
        Ok(out)
    }

    fn from_affine(a: &AffineNkFactor) -> Result<Self, CtError> {
        let mut out = Self::zero();
        out.add_term(0, 0, &a.c0)?;
        out.add_term(1, 0, &a.cn)?;
        out.add_term(0, 1, &a.ck)?;
        Ok(out)
    }

    fn from_biv_poly(p: &BivPolyQ) -> Result<Self, CtError> {
        let mut out = Self::zero();
        for t in &p.terms {
            out.add_term(t.deg_n, t.deg_k, &t.coeff)?;
        }
        Ok(out)
    }

    fn to_biv_poly(&self) -> BivPolyQ {
        let terms = self
            .terms
            .iter()
            .map(|(&(deg_n, deg_k), coeff)| BivTermQ {
                deg_n,
                deg_k,
                coeff: coeff.clone(),
            })
            .collect();
        BivPolyQ { terms }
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

    fn add_term(&mut self, dn: usize, dk: usize, c: &BigRational) -> Result<(), CtError> {
        if c.is_zero() {
            return Ok(());
        }
        if dn > MAX_BIV_WORK_DEG || dk > MAX_BIV_WORK_DEG {
            return Err(CtError::WorkLimitExceeded(format!(
                "bivariate degree ({dn}, {dk}) exceeds work cap {MAX_BIV_WORK_DEG}"
            )));
        }
        let key = (dn, dk);
        if let Some(existing) = self.terms.get_mut(&key) {
            *existing = &*existing + c;
            if existing.is_zero() {
                self.terms.remove(&key);
            }
        } else {
            if self.terms.len() >= MAX_BIV_WORK_TERMS {
                return Err(CtError::WorkLimitExceeded(format!(
                    "bivariate term count exceeds work cap {MAX_BIV_WORK_TERMS}"
                )));
            }
            self.terms.insert(key, c.clone());
        }
        Ok(())
    }

    fn add(&self, other: &Self) -> Result<Self, CtError> {
        let mut out = self.clone();
        for (&(dn, dk), c) in &other.terms {
            out.add_term(dn, dk, c)?;
        }
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, CtError> {
        let mut out = self.clone();
        for (&(dn, dk), c) in &other.terms {
            out.add_term(dn, dk, &-c)?;
        }
        Ok(out)
    }

    fn scale(&self, factor: &BigRational) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let terms = self
            .terms
            .iter()
            .map(|(&k, v)| (k, v * factor))
            .filter(|(_, v)| !v.is_zero())
            .collect();
        Self { terms }
    }

    fn mul(&self, other: &Self) -> Result<Self, CtError> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let mut out = Self::zero();
        for (&(dn1, dk1), c1) in &self.terms {
            for (&(dn2, dk2), c2) in &other.terms {
                let dn = dn1
                    .checked_add(dn2)
                    .ok_or_else(|| CtError::WorkLimitExceeded("deg_n overflow".into()))?;
                let dk = dk1
                    .checked_add(dk2)
                    .ok_or_else(|| CtError::WorkLimitExceeded("deg_k overflow".into()))?;
                out.add_term(dn, dk, &(c1 * c2))?;
            }
        }
        Ok(out)
    }

    fn pow(&self, exp: usize) -> Result<Self, CtError> {
        let mut result = Self::one();
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(result)
    }

    fn shift(&self, dn: i64, dk: i64) -> Result<Self, CtError> {
        if (dn == 0 && dk == 0) || self.is_zero() {
            return Ok(self.clone());
        }
        let max_n = self.deg_n();
        let max_k = self.deg_k();

        let n_lin = AffineNkFactor {
            c0: rat_int(dn),
            cn: BigRational::one(),
            ck: BigRational::zero(),
        };
        let k_lin = AffineNkFactor {
            c0: rat_int(dk),
            cn: BigRational::zero(),
            ck: BigRational::one(),
        };
        let n_step = Self::from_affine(&n_lin)?;
        let k_step = Self::from_affine(&k_lin)?;

        let mut n_pows = Vec::with_capacity(max_n + 1);
        n_pows.push(Self::one());
        for i in 1..=max_n {
            let next = n_pows[i - 1].mul(&n_step)?;
            n_pows.push(next);
        }

        let mut k_pows = Vec::with_capacity(max_k + 1);
        k_pows.push(Self::one());
        for j in 1..=max_k {
            let next = k_pows[j - 1].mul(&k_step)?;
            k_pows.push(next);
        }

        let mut out = Self::zero();
        for (&(i, j), c) in &self.terms {
            let prod = n_pows[i].mul(&k_pows[j])?.scale(c);
            out = out.add(&prod)?;
        }
        Ok(out)
    }

    /// True if substituting `k = 0` gives the zero polynomial in `Q[n]`.
    fn vanishes_at_k_zero(&self) -> bool {
        self.terms.keys().all(|&(_, dk)| dk > 0)
    }
}

/// Affine linear factor `c0 + cn * n + ck * k` in `Q[n, k]`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AffineNkFactor {
    pub c0: BigRational,
    pub cn: BigRational,
    pub ck: BigRational,
}

impl AffineNkFactor {
    /// Construct from integer coefficients `c0 + cn * n + ck * k`.
    pub fn from_ints(c0: i64, cn: i64, ck: i64) -> Self {
        Self {
            c0: rat_int(c0),
            cn: rat_int(cn),
            ck: rat_int(ck),
        }
    }

    /// Validate rational scalar bit caps.
    pub fn validate(&self) -> Result<(), CtError> {
        validate_rat(&self.c0, "AffineNkFactor.c0")?;
        validate_rat(&self.cn, "AffineNkFactor.cn")?;
        validate_rat(&self.ck, "AffineNkFactor.ck")?;
        Ok(())
    }

    /// Evaluate at integers `(n, k)`.
    pub fn eval_int(&self, n: i64, k: i64) -> BigRational {
        &self.c0 + &self.cn * rat_int(n) + &self.ck * rat_int(k)
    }

    /// Shift coordinates `(n, k) -> (n + dn, k + dk)`.
    pub fn shift(&self, dn: i64, dk: i64) -> Self {
        Self {
            c0: &self.c0 + &self.cn * rat_int(dn) + &self.ck * rat_int(dk),
            cn: self.cn.clone(),
            ck: self.ck.clone(),
        }
    }

    /// Certify strict uniform sign (`+1` or `-1`) for all integers `n >= n_start`
    /// and `0 <= k <= slope_u * n + offset_v`.
    pub fn certify_nonvanishing_on_extended_range(
        &self,
        n_start: usize,
        slope_u: usize,
        offset_v: usize,
    ) -> Result<i8, CtError> {
        let ns = rat_usize(n_start);
        let u = rat_usize(slope_u);
        let v = rat_usize(offset_v);

        // Endpoint k = 0: f(n_start + m, 0) = (c0 + cn * n_start) + cn * m
        let val_k0 = &self.c0 + &self.cn * &ns;
        if val_k0.is_zero() {
            return Err(CtError::NonVanishingCheckFailed(format!(
                "affine factor vanishes at (n={n_start}, k=0)"
            )));
        }
        let sign: i8 = if val_k0.is_positive() { 1 } else { -1 };
        let same_sign_or_zero = |x: &BigRational| {
            if sign > 0 {
                !x.is_negative()
            } else {
                !x.is_positive()
            }
        };
        let same_strict_sign = |x: &BigRational| {
            if sign > 0 {
                x.is_positive()
            } else {
                x.is_negative()
            }
        };

        if !same_sign_or_zero(&self.cn) {
            return Err(CtError::NonVanishingCheckFailed(format!(
                "affine factor slope in n along k = 0 disagrees with sign {sign}"
            )));
        }

        // Endpoint k = slope_u * n + offset_v:
        // f(n_start + m, u*(n_start + m) + v) = val_kmax + slope_kmax * m
        let slope_kmax = &self.cn + &u * &self.ck;
        let val_kmax = &self.c0 + &self.ck * &v + &slope_kmax * &ns;
        if !same_strict_sign(&val_kmax) {
            return Err(CtError::NonVanishingCheckFailed(format!(
                "affine factor at upper boundary k = {slope_u}*n + {offset_v} fails strict sign {sign}"
            )));
        }
        if !same_sign_or_zero(&slope_kmax) {
            return Err(CtError::NonVanishingCheckFailed(format!(
                "affine factor slope along k = {slope_u}*n + {offset_v} disagrees with sign {sign}"
            )));
        }

        Ok(sign)
    }

    /// Normalize a non-constant affine factor so its leading coefficient (`cn`, else `ck`) is `1`.
    /// Returns `(scale, Option<normalized_factor>)`. For a pure constant `c0`, returns `(c0, None)`.
    fn normalize(&self) -> Result<(BigRational, Option<Self>), CtError> {
        if !self.cn.is_zero() {
            let s = self.cn.clone();
            let inv = s.recip();
            Ok((
                s,
                Some(Self {
                    c0: &self.c0 * &inv,
                    cn: BigRational::one(),
                    ck: &self.ck * &inv,
                }),
            ))
        } else if !self.ck.is_zero() {
            let s = self.ck.clone();
            let inv = s.recip();
            Ok((
                s,
                Some(Self {
                    c0: &self.c0 * &inv,
                    cn: BigRational::zero(),
                    ck: BigRational::one(),
                }),
            ))
        } else if !self.c0.is_zero() {
            Ok((self.c0.clone(), None))
        } else {
            Err(CtError::DivisionByZero(
                "zero affine factor in denominator".into(),
            ))
        }
    }
}

/// Rational function in `Q(n, k)` whose denominator is a product of canonicalized affine factors.
#[derive(Debug, Clone)]
struct RationalBiv {
    num: BivPolyMap,
    den: BTreeMap<AffineNkFactor, usize>,
}

impl RationalBiv {
    fn one() -> Self {
        Self {
            num: BivPolyMap::one(),
            den: BTreeMap::new(),
        }
    }

    fn mul_scalar(&mut self, c: &BigRational) {
        self.num = self.num.scale(c);
    }

    fn mul_poly(&mut self, p: &BivPolyMap) -> Result<(), CtError> {
        self.num = self.num.mul(p)?;
        Ok(())
    }

    fn mul_affine_pow(&mut self, f: &AffineNkFactor, exp: usize) -> Result<(), CtError> {
        if exp == 0 {
            return Ok(());
        }
        let fp = BivPolyMap::from_affine(f)?.pow(exp)?;
        self.num = self.num.mul(&fp)?;
        Ok(())
    }

    fn div_affine_pow(&mut self, f: &AffineNkFactor, exp: usize) -> Result<(), CtError> {
        if exp == 0 {
            return Ok(());
        }
        let (scale, norm_opt) = f.normalize()?;
        let scale_inv = pow_rat_usize(&scale.recip(), exp);
        self.num = self.num.scale(&scale_inv);
        if let Some(norm) = norm_opt {
            *self.den.entry(norm).or_insert(0) += exp;
        }
        Ok(())
    }

    fn mul_or_div_affine(&mut self, f: &AffineNkFactor, power: i8) -> Result<(), CtError> {
        let abs_p = usize::from(power.unsigned_abs());
        if power > 0 {
            self.mul_affine_pow(f, abs_p)
        } else {
            self.div_affine_pow(f, abs_p)
        }
    }
}

/// Extra binomial or rising Pochhammer factor in [`FiniteHypergeomSummand`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ExtraBinomFactor {
    /// Binomial factor `C(top_n * n + top_k * k + top_c, k)^power`.
    UpperNkLowerK {
        top_n: usize,
        top_k: usize,
        top_c: usize,
        power: i8,
    },
    /// Rising Pochhammer factor with strictly positive `base > 0`:
    /// - if `is_len_k == true`: `(base + slope_n * n)_{k + offset}^power`
    /// - if `is_len_k == false`: `(base)_{slope_n * n + offset}^power`
    RisingPochhammer {
        base: BigRational,
        is_len_k: bool,
        slope_n: usize,
        offset: usize,
        power: i8,
    },
}

impl ExtraBinomFactor {
    fn validate(&self) -> Result<(), CtError> {
        match self {
            Self::UpperNkLowerK {
                top_n,
                top_k,
                top_c,
                power,
            } => {
                if *top_n > 3 || *top_k > 3 || *top_c > 8 {
                    return Err(CtError::InputLimitExceeded(format!(
                        "UpperNkLowerK ({top_n}, {top_k}, {top_c}) exceeds cap (3, 3, 8)"
                    )));
                }
                let p = power.unsigned_abs();
                if !(1..=6).contains(&p) {
                    return Err(CtError::InvalidParameter(format!(
                        "UpperNkLowerK |power|={p} must be in 1..=6"
                    )));
                }
                Ok(())
            }
            Self::RisingPochhammer {
                base,
                is_len_k,
                slope_n,
                offset,
                power,
            } => {
                validate_rat(base, "RisingPochhammer.base")?;
                if !base.is_positive() {
                    return Err(CtError::InvalidParameter(
                        "RisingPochhammer.base must be strictly positive".into(),
                    ));
                }
                if *offset > 8 {
                    return Err(CtError::InputLimitExceeded(format!(
                        "RisingPochhammer.offset={offset} exceeds cap 8"
                    )));
                }
                let p = power.unsigned_abs();
                if !(1..=6).contains(&p) {
                    return Err(CtError::InvalidParameter(format!(
                        "RisingPochhammer |power|={p} must be in 1..=6"
                    )));
                }
                if *is_len_k {
                    if *slope_n > 3 {
                        return Err(CtError::InputLimitExceeded(format!(
                            "RisingPochhammer.slope_n={slope_n} exceeds cap 3"
                        )));
                    }
                } else if !(1..=3).contains(slope_n) {
                    return Err(CtError::InvalidParameter(format!(
                        "RisingPochhammer.slope_n={slope_n} must be in 1..=3 when is_len_k is false"
                    )));
                }
                Ok(())
            }
        }
    }
}

/// Check `top_n * n + (top_k - 1) * k + top_c >= 0` for all `n >= n_start` and `0 <= k <= u * n + w`.
fn check_upper_ge_k_on_range(
    top_n: usize,
    top_k: usize,
    top_c: usize,
    n_start: usize,
    u: usize,
    w: usize,
    label: &str,
) -> Result<(), CtError> {
    let a = top_n as i128;
    let bm1 = (top_k as i128) - 1;
    let c = top_c as i128;
    let ns = n_start as i128;
    let ui = u as i128;
    let wi = w as i128;

    // At k = 0: a * n + c >= 0 (always holds since a, c, ns >= 0).
    // At k = u * n + w: (a + bm1 * u) * n + (bm1 * w + c) >= 0 for all n >= n_start.
    let slope_n = a + bm1 * ui;
    let val_at_start = slope_n * ns + bm1 * wi + c;
    if slope_n < 0 || val_at_start < 0 {
        return Err(CtError::NonNegativityCheckFailed(format!(
            "{label}: negative binomial power violates top >= k on 0 <= k <= {u}*n + {w} (n >= {n_start})"
        )));
    }
    Ok(())
}

/// Explicit factorized finite hypergeometric summand `F(n, k)` supported on
/// `0 <= k <= U(n) := support_slope * n + support_offset`:
///
/// `F(n, k) = C(U(n), k)^support_binom_pow * z_n^n * z_k^k * (poly_num(n, k) / prod den_factors(n, k)) * prod binom_factors(n, k)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FiniteHypergeomSummand {
    pub support_slope: usize,
    pub support_offset: usize,
    pub support_binom_pow: u8,
    pub z_n: BigRational,
    pub z_k: BigRational,
    pub poly_num: BivPolyQ,
    pub den_factors: Vec<AffineNkFactor>,
    pub binom_factors: Vec<ExtraBinomFactor>,
}

impl FiniteHypergeomSummand {
    /// Upper summation bound `U(n) = support_slope * n + support_offset`.
    pub fn upper_bound(&self, n: usize) -> usize {
        self.support_slope * n + self.support_offset
    }

    /// Validate structural caps and scalar bit widths.
    pub fn validate(&self) -> Result<(), CtError> {
        if !(1..=2).contains(&self.support_slope) {
            return Err(CtError::InvalidParameter(format!(
                "support_slope={} must be in 1..=2",
                self.support_slope
            )));
        }
        if self.support_offset > 4 {
            return Err(CtError::InvalidParameter(format!(
                "support_offset={} must be in 0..=4",
                self.support_offset
            )));
        }
        if !(1..=6).contains(&self.support_binom_pow) {
            return Err(CtError::InvalidParameter(format!(
                "support_binom_pow={} must be in 1..=6",
                self.support_binom_pow
            )));
        }
        validate_nonzero_rat(&self.z_n, "FiniteHypergeomSummand.z_n")?;
        validate_nonzero_rat(&self.z_k, "FiniteHypergeomSummand.z_k")?;
        self.poly_num.validate()?;
        if self.den_factors.len() > MAX_DEN_FACTORS {
            return Err(CtError::InputLimitExceeded(format!(
                "summand den_factors len {} exceeds cap {MAX_DEN_FACTORS}",
                self.den_factors.len()
            )));
        }
        for d in &self.den_factors {
            d.validate()?;
        }
        if self.binom_factors.len() > MAX_EXTRA_FACTORS {
            return Err(CtError::InputLimitExceeded(format!(
                "summand binom_factors len {} exceeds cap {MAX_EXTRA_FACTORS}",
                self.binom_factors.len()
            )));
        }
        for b in &self.binom_factors {
            b.validate()?;
        }
        Ok(())
    }

    /// Evaluate `F(n, k)` exactly as a `BigRational` (`0` outside `0 <= k <= U(n)`).
    pub fn eval_term(&self, n: usize, k: i64) -> Result<BigRational, CtError> {
        let upper = self.upper_bound(n);
        if k < 0 {
            return Ok(BigRational::zero());
        }
        let ku = usize::try_from(k)
            .map_err(|_| CtError::InvalidParameter("k overflows usize".into()))?;
        if ku > upper {
            return Ok(BigRational::zero());
        }
        let n_i64 =
            i64::try_from(n).map_err(|_| CtError::InvalidParameter("n overflows i64".into()))?;

        let sup_binom =
            pow_bigint_usize(&exact_binom(upper, ku), usize::from(self.support_binom_pow));
        let mut acc = BigRational::from_integer(sup_binom);
        acc *= pow_rat_usize(&self.z_n, n);
        acc *= pow_rat_usize(&self.z_k, ku);
        acc *= self.poly_num.eval_int(n_i64, k);

        for d in &self.den_factors {
            let dv = d.eval_int(n_i64, k);
            if dv.is_zero() {
                return Err(CtError::DivisionByZero(format!(
                    "summand denominator vanished at (n={n}, k={k})"
                )));
            }
            acc /= dv;
        }

        for factor in &self.binom_factors {
            match factor {
                ExtraBinomFactor::UpperNkLowerK {
                    top_n,
                    top_k,
                    top_c,
                    power,
                } => {
                    let top = top_n * n + top_k * ku + top_c;
                    let abs_p = usize::from(power.unsigned_abs());
                    if *power > 0 {
                        let b = pow_bigint_usize(&exact_binom(top, ku), abs_p);
                        acc *= BigRational::from_integer(b);
                    } else {
                        if ku > top {
                            return Err(CtError::DivisionByZero(format!(
                                "negative UpperNkLowerK C({top}, {ku}) vanished at (n={n}, k={k})"
                            )));
                        }
                        let b = pow_bigint_usize(&exact_binom(top, ku), abs_p);
                        acc /= BigRational::from_integer(b);
                    }
                }
                ExtraBinomFactor::RisingPochhammer {
                    base,
                    is_len_k,
                    slope_n,
                    offset,
                    power,
                } => {
                    let (start, len) = if *is_len_k {
                        (base + rat_usize(slope_n * n), ku + offset)
                    } else {
                        (base.clone(), slope_n * n + offset)
                    };
                    let poch = exact_pochhammer(&start, len);
                    let abs_p = usize::from(power.unsigned_abs());
                    let pval = pow_rat_usize(&poch, abs_p);
                    if *power > 0 {
                        acc *= pval;
                    } else {
                        if pval.is_zero() {
                            return Err(CtError::DivisionByZero(format!(
                                "RisingPochhammer vanished at (n={n}, k={k})"
                            )));
                        }
                        acc /= pval;
                    }
                }
            }
        }

        Ok(acc)
    }

    /// Evaluate the finite sum `S(n) = sum_{k=0}^{U(n)} F(n, k)` exactly.
    pub fn eval_sum(&self, n: usize) -> Result<BigRational, CtError> {
        let upper = self.upper_bound(n);
        let mut total = BigRational::zero();
        for k in 0..=upper {
            let ki = i64::try_from(k)
                .map_err(|_| CtError::InvalidParameter("k overflows i64".into()))?;
            total += self.eval_term(n, ki)?;
        }
        Ok(total)
    }

    /// Compute the exact rational function `F(n + j, k) / H_ext(n, k)` in `Q(n, k)`,
    /// where `H_ext(n, k)` uses `U_ext(n) = U(n + order)` and shifted upper bounds
    /// `T_ext(n, k) = T(n + order, k)` for `UpperNkLowerK` factors.
    fn shift_n_ratio(&self, j: usize, order: usize) -> Result<RationalBiv, CtError> {
        let u = self.support_slope;
        let v = self.support_offset;
        let v_ext = u * order + v;
        let mut ratio = RationalBiv::one();

        // 1. Support binomial C(U(n + j), k)^p / C(U_ext(n), k)^p
        //    = (prod_{t=0}^{d-1} (U_ext(n) - t - k) / (U_ext(n) - t))^p, d = u * (order - j).
        let d_sup = u * (order - j);
        let p_sup = usize::from(self.support_binom_pow);
        for t in 0..d_sup {
            let c0_num = i64::try_from(v_ext)
                .map_err(|_| CtError::WorkLimitExceeded("v_ext overflow".into()))?
                - i64::try_from(t).map_err(|_| CtError::WorkLimitExceeded("t overflow".into()))?;
            let num_f = AffineNkFactor::from_ints(c0_num, u as i64, -1);
            let den_f = AffineNkFactor::from_ints(c0_num, u as i64, 0);
            ratio.mul_affine_pow(&num_f, p_sup)?;
            ratio.div_affine_pow(&den_f, p_sup)?;
        }

        // 2. z_n^(n + j) / z_n^n = z_n^j
        ratio.mul_scalar(&pow_rat_usize(&self.z_n, j));

        // 3. poly_num(n + j, k)
        let j_i64 =
            i64::try_from(j).map_err(|_| CtError::WorkLimitExceeded("j overflow".into()))?;
        let shifted_poly = self.poly_num.to_map()?.shift(j_i64, 0)?;
        ratio.mul_poly(&shifted_poly)?;

        // 4. 1 / prod den_factors(n + j, k)
        for d in &self.den_factors {
            let shifted_d = d.shift(j_i64, 0);
            ratio.div_affine_pow(&shifted_d, 1)?;
        }

        // 5. Extra factors
        for factor in &self.binom_factors {
            match factor {
                ExtraBinomFactor::UpperNkLowerK {
                    top_n,
                    top_k,
                    top_c,
                    power,
                } => {
                    // C(T(n + j, k), k) / C(T(n + order, k), k)
                    // = prod_{t=0}^{d-1} (T_ext(n, k) - t - k) / (T_ext(n, k) - t)
                    let d_top = top_n * (order - j);
                    let c_ext = top_n * order + top_c;
                    for t in 0..d_top {
                        let c0 = (c_ext as i64) - (t as i64);
                        let num_f =
                            AffineNkFactor::from_ints(c0, *top_n as i64, (*top_k as i64) - 1);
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
                        // (base + s*n + d)_{k + off} / (base + s*n)_{k + off}
                        // = prod_{t=0}^{d-1} (base + s*n + k + off + t) / (base + s*n + t)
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
                        // (base)_{s*n + off + d} / (base)_{s*n + off}
                        // = prod_{t=0}^{d-1} (base + s*n + off + t)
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

        Ok(ratio)
    }

    /// Compute the exact rational function `H_ext(n, k + 1) / H_ext(n, k)` in `Q(n, k)`.
    fn shift_k_ext_ratio(&self, order: usize) -> Result<RationalBiv, CtError> {
        let u = self.support_slope;
        let v_ext = u * order + self.support_offset;
        let p_sup = usize::from(self.support_binom_pow);
        let mut ratio = RationalBiv::one();

        // 1. C(U_ext(n), k + 1)^p / C(U_ext(n), k)^p = ((U_ext(n) - k) / (k + 1))^p
        let num_sup = AffineNkFactor::from_ints(v_ext as i64, u as i64, -1);
        let den_sup = AffineNkFactor::from_ints(1, 0, 1);
        ratio.mul_affine_pow(&num_sup, p_sup)?;
        ratio.div_affine_pow(&den_sup, p_sup)?;

        // 2. z_k^(k + 1) / z_k^k = z_k
        ratio.mul_scalar(&self.z_k);

        // 3. Extra factors
        for factor in &self.binom_factors {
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
                        // C(M, k + 1) / C(M, k) = (M - k) / (k + 1)
                        let num_f = AffineNkFactor::from_ints(c_ext as i64, *top_n as i64, -1);
                        ratio.mul_or_div_affine(&num_f, *power)?;
                        ratio.mul_or_div_affine(&k_plus_1, -*power)?;
                    } else {
                        // C(M + b, k + 1) / C(M, k) = (prod_{t=1}^{b} (M + t)) / ((k + 1) * prod_{t=1}^{b-1} (M - k + t))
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
                        // (base + s*n)_{k + off + 1} / (base + s*n)_{k + off} = base + s*n + k + off
                        let f = AffineNkFactor {
                            c0: base + rat_usize(*offset),
                            cn: rat_usize(*slope_n),
                            ck: BigRational::one(),
                        };
                        ratio.mul_or_div_affine(&f, *power)?;
                    }
                    // When is_len_k == false, factor is independent of k (ratio = 1).
                }
            }
        }

        Ok(ratio)
    }

    /// Construct a strictly positive majorant `M(n)` such that
    /// `sum_{k=0}^{U(n)} |F(n, k)| <= M(n)` for all `n >= n_start`, returning
    /// the exact rational shift ratio `M(n + 1) / M(n) = (num, den)` in `Q[n]^2`
    /// (with `den(n) > 0` for all `n >= n_start`).
    ///
    /// Returns `Ok(None)` if `poly_num` is identically zero (so `F(n, k) == 0`).
    fn majorant_shift_ratio(
        &self,
        n_start: usize,
    ) -> Result<Option<(UniPolyQ, UniPolyQ)>, CtError> {
        let poly_map = self.poly_num.to_map()?;
        if poly_map.is_zero() {
            return Ok(None);
        }

        let u = self.support_slope;
        let v = self.support_offset;
        let p_sup = usize::from(self.support_binom_pow);

        let mut num = UniPolyQ::one();
        let mut den = UniPolyQ::one();

        // 1. sum_{k=0}^{U(n)} C(U(n), k)^p * |z_k|^k <= (2^(p-1) * (1 + |z_k|))^{U(n)}
        //    Shift ratio as n -> n + 1 is (2^(p-1) * (1 + |z_k|))^u.
        let sup_base =
            pow_rat_usize(&rat_int(2), p_sup - 1) * (BigRational::one() + self.z_k.abs());
        let sup_ratio = pow_rat_usize(&sup_base, u);
        num = num.scale(&sup_ratio);

        // 2. |z_n|^n shift ratio is |z_n|.
        num = num.scale(&self.z_n.abs());

        // 3. |poly_num(n, k)| <= P_bar(n) := 1 + sum |c_{i,j}| * n^i * (u*n + v)^j > 0.
        let u_lin = UniPolyQ::linear(rat_usize(v), rat_usize(u));
        let n_lin = UniPolyQ::linear(BigRational::zero(), BigRational::one());
        let mut p_bar = UniPolyQ::one();
        for (&(dn, dk), c) in &poly_map.terms {
            let term = n_lin.pow(dn).mul(&u_lin.pow(dk)).scale(&c.abs());
            p_bar = p_bar.add(&term);
        }
        num = num.mul(&p_bar.shift(1));
        den = den.mul(&p_bar);

        // 4. Each den_factor D_i(n, k) has uniform sign s_i on n >= n_start, 0 <= k <= U(n).
        //    Its minimum absolute value on [0, U(n)] is achieved at k = 0 or k = U(n).
        for d in &self.den_factors {
            let s = d.certify_nonvanishing_on_extended_range(n_start, u, v)?;
            let sr = rat_int(i64::from(s));
            let s_ck = &sr * &d.ck;
            let lower_n = if !s_ck.is_negative() {
                // Minimum at k = 0: s * (c0 + cn * n)
                UniPolyQ::linear(&sr * &d.c0, &sr * &d.cn)
            } else {
                // Minimum at k = u*n + v: s * (c0 + ck*v + (cn + ck*u)*n)
                UniPolyQ::linear(
                    &sr * (&d.c0 + &d.ck * rat_usize(v)),
                    &sr * (&d.cn + &d.ck * rat_usize(u)),
                )
            };
            // 1 / |D_i(n, k)| <= 1 / lower_n(n) => shift ratio is lower_n(n) / lower_n(n + 1).
            num = num.mul(&lower_n);
            den = den.mul(&lower_n.shift(1));
        }

        // 5. Extra factors:
        //    Group `is_len_k == true` Pochhammer factors by `(slope_n, offset)` so opposing
        //    powers can pair tightly without introducing spurious factorial growth.
        let mut poch_k_groups: BTreeMap<(usize, usize), (Vec<BigRational>, Vec<BigRational>)> =
            BTreeMap::new();

        for factor in &self.binom_factors {
            match factor {
                ExtraBinomFactor::UpperNkLowerK {
                    top_n,
                    top_k,
                    top_c: _,
                    power,
                } => {
                    if *power > 0 {
                        // C(top_n*n + top_k*k + top_c, k) <= 2^{(top_n + top_k*u)*n + (top_k*v + top_c)}
                        let growth_exp = (*top_n + *top_k * u) * usize::from(power.unsigned_abs());
                        let growth_ratio = pow_rat_usize(&rat_int(2), growth_exp);
                        num = num.scale(&growth_ratio);
                    }
                    // When power < 0, C(top, k) >= 1 so C(top, k)^power <= 1 (ratio = 1).
                }
                ExtraBinomFactor::RisingPochhammer {
                    base,
                    is_len_k,
                    slope_n,
                    offset,
                    power,
                } => {
                    let abs_p = usize::from(power.unsigned_abs());
                    if !*is_len_k {
                        // Exact factor (base)_{s*n + off}^power: independent of k.
                        let mut shift_prod = UniPolyQ::one();
                        for t in 0..*slope_n {
                            let lin =
                                UniPolyQ::linear(base + rat_usize(offset + t), rat_usize(*slope_n));
                            shift_prod = shift_prod.mul(&lin);
                        }
                        let shift_pow = shift_prod.pow(abs_p);
                        if *power > 0 {
                            num = num.mul(&shift_pow);
                        } else {
                            den = den.mul(&shift_pow);
                        }
                    } else {
                        let entry = poch_k_groups.entry((*slope_n, *offset)).or_default();
                        if *power > 0 {
                            for _ in 0..abs_p {
                                entry.0.push(base.clone());
                            }
                        } else {
                            for _ in 0..abs_p {
                                entry.1.push(base.clone());
                            }
                        }
                    }
                }
            }
        }

        for ((s, off), (mut pos_bases, mut neg_bases)) in poch_k_groups {
            pos_bases.sort();
            neg_bases.sort();
            let paired = pos_bases.len().min(neg_bases.len());
            for i in 0..paired {
                let a = &pos_bases[i];
                let b = &neg_bases[i];
                if a <= b {
                    // (a + s*n)_L / (b + s*n)_L <= 1 (shift ratio = 1).
                } else {
                    // Monotonically increasing in L => bounded by value at L_max(n) = u*n + v + off.
                    // Shift ratio of (x + s*n)_{u*n + v + off} is
                    // prod_{t=0}^{s+u-1} (x + (s+u)*n + v + off + t) / prod_{t=0}^{s-1} (x + s*n + t).
                    let (a_num, a_den) = poch_len_k_max_shift(a, s, u, v + off);
                    let (b_num, b_den) = poch_len_k_max_shift(b, s, u, v + off);
                    // Ratio of (a-bound) / (b-bound) = (a_num * b_den) / (a_den * b_num).
                    num = num.mul(&a_num).mul(&b_den);
                    den = den.mul(&a_den).mul(&b_num);
                }
            }
            for a in pos_bases.iter().skip(paired) {
                // Unpaired positive (a + s*n)_L <= (max(1, a) + s*n)_{L_max(n)}.
                let a_tilde = if a < &BigRational::one() {
                    BigRational::one()
                } else {
                    a.clone()
                };
                let (a_num, a_den) = poch_len_k_max_shift(&a_tilde, s, u, v + off);
                num = num.mul(&a_num);
                den = den.mul(&a_den);
            }
            // Unpaired negative (b + s*n)_L^(-1) <= max(1, 1/b) (constant, shift ratio = 1).
        }

        Ok(Some((num, den)))
    }
}

/// Shift ratio `(A(n+1))_{L(n+1)} / (A(n))_{L(n)}` for `A(n) = base + s*n`, `L(n) = u*n + c`.
fn poch_len_k_max_shift(base: &BigRational, s: usize, u: usize, c: usize) -> (UniPolyQ, UniPolyQ) {
    let mut num = UniPolyQ::one();
    for t in 0..(s + u) {
        let lin = UniPolyQ::linear(base + rat_usize(c + t), rat_usize(s + u));
        num = num.mul(&lin);
    }
    let mut den = UniPolyQ::one();
    for t in 0..s {
        let lin = UniPolyQ::linear(base + rat_usize(t), rat_usize(s));
        den = den.mul(&lin);
    }
    (num, den)
}

/// Higher-order creative telescoping certificate proving
/// `sum_{j=0}^{order} c_j(n) * S(n + j) = 0` for all `n >= n_start`,
/// where `S(n) = sum_{k=0}^{U(n)} F(n, k)` and
/// `G(n, k) = (cert_num(n, k) / prod cert_den_factors(n, k)) * H_ext(n, k)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FiniteCreativeTelescopingCert {
    pub summand: FiniteHypergeomSummand,
    pub n_start: usize,
    pub order: usize,
    pub c_polys: Vec<UniPolyQ>,
    pub cert_num: BivPolyQ,
    pub cert_den_factors: Vec<AffineNkFactor>,
}

/// Verdict returned upon successful verification of [`FiniteCreativeTelescopingCert`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CreativeTelescopingVerdict {
    pub n_start: usize,
    pub order: usize,
    pub leading_sign: i8,
    pub checked_points: usize,
}

/// Verify a [`FiniteCreativeTelescopingCert`] with exact rational polynomial arithmetic.
pub fn verify_creative_telescoping(
    cert: &FiniteCreativeTelescopingCert,
) -> Result<CreativeTelescopingVerdict, CtError> {
    if !(1..=MAX_ORDER).contains(&cert.order) {
        return Err(CtError::InvalidParameter(format!(
            "order={} must be in 1..={MAX_ORDER}",
            cert.order
        )));
    }
    if cert.n_start > MAX_N_START {
        return Err(CtError::InputLimitExceeded(format!(
            "n_start={} exceeds cap {MAX_N_START}",
            cert.n_start
        )));
    }
    if cert.c_polys.len() != cert.order + 1 {
        return Err(CtError::InvalidParameter(format!(
            "c_polys length {} must equal order + 1 ({})",
            cert.c_polys.len(),
            cert.order + 1
        )));
    }
    if cert.cert_den_factors.len() > MAX_DEN_FACTORS {
        return Err(CtError::InputLimitExceeded(format!(
            "cert_den_factors len {} exceeds cap {MAX_DEN_FACTORS}",
            cert.cert_den_factors.len()
        )));
    }

    cert.summand.validate()?;
    for cp in &cert.c_polys {
        cp.validate()?;
    }
    cert.cert_num.validate()?;
    for q in &cert.cert_den_factors {
        q.validate()?;
    }

    let u = cert.summand.support_slope;
    let v = cert.summand.support_offset;
    let v_ext = u * cert.order + v;

    // 1. Certify all summand and certificate denominator factors are strictly non-vanishing
    //    on n >= n_start, 0 <= k <= U_ext(n) + 1.
    for (i, d) in cert.summand.den_factors.iter().enumerate() {
        d.certify_nonvanishing_on_extended_range(cert.n_start, u, v_ext + 1)
            .map_err(|e| {
                CtError::NonVanishingCheckFailed(format!("summand.den_factors[{i}]: {e}"))
            })?;
    }
    for (i, q) in cert.cert_den_factors.iter().enumerate() {
        q.certify_nonvanishing_on_extended_range(cert.n_start, u, v_ext + 1)
            .map_err(|e| CtError::NonVanishingCheckFailed(format!("cert_den_factors[{i}]: {e}")))?;
    }

    // 2. Certify negative-power UpperNkLowerK factors satisfy top >= k on both U_ext(n)
    //    (for F(n, k)) and U_ext(n) + 1 (for H_ext(n, k) at k = U_ext(n) + 1).
    for (i, factor) in cert.summand.binom_factors.iter().enumerate() {
        if let ExtraBinomFactor::UpperNkLowerK {
            top_n,
            top_k,
            top_c,
            power,
        } = factor
            && *power < 0
        {
            check_upper_ge_k_on_range(
                *top_n,
                *top_k,
                *top_c,
                cert.n_start,
                u,
                v_ext,
                &format!("binom_factors[{i}] base range"),
            )?;
            let c_ext = top_n * cert.order + top_c;
            check_upper_ge_k_on_range(
                *top_n,
                *top_k,
                c_ext,
                cert.n_start,
                u,
                v_ext + 1,
                &format!("binom_factors[{i}] extended range"),
            )?;
        }
    }

    // 3. Certify leading recurrence coefficient c_order(n) != 0 for all n >= n_start.
    let leading_sign = cert.c_polys[cert.order].shifted_nonneg_nonvanishing(cert.n_start)?;

    // 4. Certify boundary vanishing G(n, 0) = 0 identically in n.
    let cert_num_map = cert.cert_num.to_map()?;
    if !cert_num_map.vanishes_at_k_zero() {
        return Err(CtError::BoundaryVanishingFailed(
            "cert_num(n, 0) is not identically zero".into(),
        ));
    }

    // 5. Build exact rational functions for c_j(n) * F(n + j, k) / H_ext(n, k),
    //    G(n, k) / H_ext(n, k), and G(n, k + 1) / H_ext(n, k).
    let mut lhs_terms = Vec::with_capacity(cert.order + 1);
    for j in 0..=cert.order {
        let mut r = cert.summand.shift_n_ratio(j, cert.order)?;
        let cj_biv = BivPolyMap::from_unipoly_n(&cert.c_polys[j])?;
        r.mul_poly(&cj_biv)?;
        lhs_terms.push(r);
    }

    let mut g_cur = RationalBiv::one();
    g_cur.mul_poly(&cert_num_map)?;
    for q in &cert.cert_den_factors {
        g_cur.div_affine_pow(q, 1)?;
    }

    let mut g_nxt = cert.summand.shift_k_ext_ratio(cert.order)?;
    let cert_num_nxt = cert_num_map.shift(0, 1)?;
    g_nxt.mul_poly(&cert_num_nxt)?;
    for q in &cert.cert_den_factors {
        let q_nxt = q.shift(0, 1);
        g_nxt.div_affine_pow(&q_nxt, 1)?;
    }

    // 6. Compute factorwise LCM of all linear denominators and defense-in-depth verify
    //    every denominator factor is non-vanishing on n >= n_start, 0 <= k <= U_ext(n).
    let mut lcm_den: BTreeMap<AffineNkFactor, usize> = BTreeMap::new();
    for term in lhs_terms.iter().chain([&g_cur, &g_nxt]) {
        for (f, &exp) in &term.den {
            let entry = lcm_den.entry(f.clone()).or_insert(0);
            if exp > *entry {
                *entry = exp;
            }
        }
    }
    for f in lcm_den.keys() {
        f.certify_nonvanishing_on_extended_range(cert.n_start, u, v_ext)
            .map_err(|e| {
                CtError::NonVanishingCheckFailed(format!(
                    "intermediate denominator factor failed non-vanishing guard: {e}"
                ))
            })?;
    }

    // 7. Clear denominators into exact canonical BivPolyMap and check identity == 0.
    let clear_term = |term: &RationalBiv| -> Result<BivPolyMap, CtError> {
        let mut poly = term.num.clone();
        if poly.is_zero() {
            return Ok(poly);
        }
        for (f, &lcm_exp) in &lcm_den {
            let cur_exp = term.den.get(f).copied().unwrap_or(0);
            let diff = lcm_exp - cur_exp;
            if diff > 0 {
                let fp = BivPolyMap::from_affine(f)?.pow(diff)?;
                poly = poly.mul(&fp)?;
            }
        }
        Ok(poly)
    };

    let mut acc = BivPolyMap::zero();
    for term in &lhs_terms {
        acc = acc.add(&clear_term(term)?)?;
    }
    let cleared_g_nxt = clear_term(&g_nxt)?;
    let cleared_g_cur = clear_term(&g_cur)?;
    // Telescoping identity: sum c_j F(n+j, k) - (G(n, k+1) - G(n, k)) == 0.
    acc = acc.sub(&cleared_g_nxt)?.add(&cleared_g_cur)?;

    if !acc.is_zero() {
        return Err(CtError::IdentityMismatch(format!(
            "cleared identity residual has {} non-zero term(s)",
            acc.terms.len()
        )));
    }

    // 8. Exact rational cross-check of sum_{j=0}^order c_j(n) * S(n + j) == 0
    //    for n = n_start ..= n_start + order + 1.
    let check_end = cert.n_start + cert.order + 1;
    let mut sum_cache: Vec<BigRational> = Vec::with_capacity(2 * cert.order + 2);
    for m in cert.n_start..=(check_end + cert.order) {
        sum_cache.push(cert.summand.eval_sum(m)?);
    }
    let mut checked_points = 0usize;
    for n in cert.n_start..=check_end {
        let n_i64 =
            i64::try_from(n).map_err(|_| CtError::InvalidParameter("n overflows i64".into()))?;
        let mut lhs_val = BigRational::zero();
        for j in 0..=cert.order {
            let cj = cert.c_polys[j].eval_int(n_i64);
            let idx = (n - cert.n_start) + j;
            lhs_val += cj * &sum_cache[idx];
        }
        if !lhs_val.is_zero() {
            return Err(CtError::RecurrenceCrossCheckFailed(n));
        }
        checked_points += 1;
    }

    Ok(CreativeTelescopingVerdict {
        n_start: cert.n_start,
        order: cert.order,
        leading_sign,
        checked_points,
    })
}

/// Binomial factor `C(top_n * n + top_c, bot_n * n + bot_c)^power` in a [`ClosedHypergeomTerm`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UpperLowerN {
    pub top_n: usize,
    pub top_c: usize,
    pub bot_n: usize,
    pub bot_c: usize,
    pub power: i8,
}

impl UpperLowerN {
    fn validate(&self, n_start: usize) -> Result<(), CtError> {
        if self.top_n > 6 || self.top_c > 16 || self.bot_n > 6 || self.bot_c > 16 {
            return Err(CtError::InputLimitExceeded(format!(
                "UpperLowerN ({}, {}, {}, {}) exceeds caps (6, 16, 6, 16)",
                self.top_n, self.top_c, self.bot_n, self.bot_c
            )));
        }
        let p = self.power.unsigned_abs();
        if !(1..=6).contains(&p) {
            return Err(CtError::InvalidParameter(format!(
                "UpperLowerN |power|={p} must be in 1..=6"
            )));
        }
        // Require top(n) >= bot(n) >= 0 for all n >= n_start.
        let diff_n = (self.top_n as i128) - (self.bot_n as i128);
        let diff_at_start =
            diff_n * (n_start as i128) + ((self.top_c as i128) - (self.bot_c as i128));
        if diff_n < 0 || diff_at_start < 0 {
            return Err(CtError::NonNegativityCheckFailed(format!(
                "UpperLowerN violates top >= bot for n >= {n_start}"
            )));
        }
        Ok(())
    }

    /// Exact shift ratio `C(top(n+1), bot(n+1))^power / C(top(n), bot(n))^power`.
    fn shift_ratio_poly(&self) -> (UniPolyQ, UniPolyQ) {
        let rem_n = self.top_n - self.bot_n;
        let rem_c = (self.top_c as i128) - (self.bot_c as i128);

        let mut base_num = UniPolyQ::one();
        for t in 1..=self.top_n {
            let lin = UniPolyQ::linear(rat_usize(self.top_c + t), rat_usize(self.top_n));
            base_num = base_num.mul(&lin);
        }

        let mut base_den = UniPolyQ::one();
        for t in 1..=self.bot_n {
            let lin = UniPolyQ::linear(rat_usize(self.bot_c + t), rat_usize(self.bot_n));
            base_den = base_den.mul(&lin);
        }
        for t in 1..=rem_n {
            let lin = UniPolyQ::linear(rat_i128(rem_c + (t as i128)), rat_usize(rem_n));
            base_den = base_den.mul(&lin);
        }

        let abs_p = usize::from(self.power.unsigned_abs());
        if self.power > 0 {
            (base_num.pow(abs_p), base_den.pow(abs_p))
        } else {
            (base_den.pow(abs_p), base_num.pow(abs_p))
        }
    }
}

/// Pochhammer factor `(base)_{stride_n * n + offset}^power` in a [`ClosedHypergeomTerm`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClosedPochhammer {
    pub base: BigRational,
    pub stride_n: usize,
    pub offset: usize,
    pub power: i8,
}

impl ClosedPochhammer {
    fn validate(&self) -> Result<(), CtError> {
        validate_rat(&self.base, "ClosedPochhammer.base")?;
        if !self.base.is_positive() {
            return Err(CtError::InvalidParameter(
                "ClosedPochhammer.base must be strictly positive".into(),
            ));
        }
        if !(1..=6).contains(&self.stride_n) || self.offset > 16 {
            return Err(CtError::InputLimitExceeded(format!(
                "ClosedPochhammer (stride_n={}, offset={}) exceeds caps (1..=6, <=16)",
                self.stride_n, self.offset
            )));
        }
        let p = self.power.unsigned_abs();
        if !(1..=6).contains(&p) {
            return Err(CtError::InvalidParameter(format!(
                "ClosedPochhammer |power|={p} must be in 1..=6"
            )));
        }
        Ok(())
    }

    fn shift_ratio_poly(&self) -> (UniPolyQ, UniPolyQ) {
        let mut prod = UniPolyQ::one();
        for t in 0..self.stride_n {
            let lin = UniPolyQ::linear(
                &self.base + rat_usize(self.offset + t),
                rat_usize(self.stride_n),
            );
            prod = prod.mul(&lin);
        }
        let abs_p = usize::from(self.power.unsigned_abs());
        if self.power > 0 {
            (prod.pow(abs_p), UniPolyQ::one())
        } else {
            (UniPolyQ::one(), prod.pow(abs_p))
        }
    }
}

/// Closed-form hypergeometric sequence `T(n)` for `n >= n_start`:
/// `T(n) = z_n^n * (poly_num(n) / prod den_factors(n)) * prod binom_factors(n) * prod pochhammer_factors(n)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClosedHypergeomTerm {
    pub z_n: BigRational,
    pub poly_num: UniPolyQ,
    pub den_factors: Vec<UniPolyQ>,
    pub binom_factors: Vec<UpperLowerN>,
    pub pochhammer_factors: Vec<ClosedPochhammer>,
}

impl ClosedHypergeomTerm {
    /// Validate caps and certify non-vanishing of denominators and binomial bounds on `n >= n_start`.
    pub fn validate(&self, n_start: usize) -> Result<(), CtError> {
        validate_nonzero_rat(&self.z_n, "ClosedHypergeomTerm.z_n")?;
        self.poly_num.validate()?;
        if self.den_factors.len() > MAX_DEN_FACTORS {
            return Err(CtError::InputLimitExceeded(format!(
                "ClosedHypergeomTerm.den_factors len {} exceeds cap {MAX_DEN_FACTORS}",
                self.den_factors.len()
            )));
        }
        for (i, d) in self.den_factors.iter().enumerate() {
            d.validate()?;
            d.shifted_nonneg_nonvanishing(n_start).map_err(|e| {
                CtError::NonVanishingCheckFailed(format!(
                    "ClosedHypergeomTerm.den_factors[{i}]: {e}"
                ))
            })?;
        }
        if self.binom_factors.len() + self.pochhammer_factors.len() > MAX_EXTRA_FACTORS {
            return Err(CtError::InputLimitExceeded(format!(
                "ClosedHypergeomTerm extra factor count exceeds cap {MAX_EXTRA_FACTORS}"
            )));
        }
        for b in &self.binom_factors {
            b.validate(n_start)?;
        }
        for p in &self.pochhammer_factors {
            p.validate()?;
        }
        Ok(())
    }

    /// Evaluate `T(n)` exactly as a `BigRational`.
    pub fn eval_at(&self, n: usize) -> Result<BigRational, CtError> {
        let n_i64 =
            i64::try_from(n).map_err(|_| CtError::InvalidParameter("n overflows i64".into()))?;
        let mut acc = pow_rat_usize(&self.z_n, n) * self.poly_num.eval_int(n_i64);

        for d in &self.den_factors {
            let dv = d.eval_int(n_i64);
            if dv.is_zero() {
                return Err(CtError::DivisionByZero(format!(
                    "ClosedHypergeomTerm denominator vanished at n = {n}"
                )));
            }
            acc /= dv;
        }

        for b in &self.binom_factors {
            let top = b.top_n * n + b.top_c;
            let bot = b.bot_n * n + b.bot_c;
            let abs_p = usize::from(b.power.unsigned_abs());
            if b.power > 0 {
                let bv = pow_bigint_usize(&exact_binom(top, bot), abs_p);
                acc *= BigRational::from_integer(bv);
            } else {
                if bot > top {
                    return Err(CtError::DivisionByZero(format!(
                        "ClosedHypergeomTerm C({top}, {bot}) vanished at n = {n}"
                    )));
                }
                let bv = pow_bigint_usize(&exact_binom(top, bot), abs_p);
                acc /= BigRational::from_integer(bv);
            }
        }

        for p in &self.pochhammer_factors {
            let len = p.stride_n * n + p.offset;
            let pv = pow_rat_usize(
                &exact_pochhammer(&p.base, len),
                usize::from(p.power.unsigned_abs()),
            );
            if p.power > 0 {
                acc *= pv;
            } else {
                if pv.is_zero() {
                    return Err(CtError::DivisionByZero(format!(
                        "ClosedHypergeomTerm Pochhammer vanished at n = {n}"
                    )));
                }
                acc /= pv;
            }
        }

        Ok(acc)
    }

    /// Shift ratio `H_T(n + 1) / H_T(n)` of the strictly non-zero hypergeometric core
    /// `H_T(n) = z_n^n * prod binom_factors * prod pochhammer_factors`.
    fn core_shift_ratio_poly(&self) -> (UniPolyQ, UniPolyQ) {
        let mut num = UniPolyQ::constant(self.z_n.clone());
        let mut den = UniPolyQ::one();
        for b in &self.binom_factors {
            let (bn, bd) = b.shift_ratio_poly();
            num = num.mul(&bn);
            den = den.mul(&bd);
        }
        for p in &self.pochhammer_factors {
            let (pn, pd) = p.shift_ratio_poly();
            num = num.mul(&pn);
            den = den.mul(&pd);
        }
        (num, den)
    }

    /// Exact shift ratio `T(n + 1) / T(n)` as `(numerator, denominator)` in `Q[n]`.
    pub fn shift_ratio_poly(&self) -> (UniPolyQ, UniPolyQ) {
        let (mut num, mut den) = self.core_shift_ratio_poly();
        num = num.mul(&self.poly_num.shift(1));
        den = den.mul(&self.poly_num);
        for d in &self.den_factors {
            num = num.mul(d);
            den = den.mul(&d.shift(1));
        }
        (num, den)
    }

    /// Construct a strictly positive majorant shift ratio `M(n + 1) / M(n) = (num, den)`
    /// for `|T(n)|` on `n >= n_start` (with `den(n) > 0` for all `n >= n_start`).
    /// Returns `Ok(None)` if `poly_num` is identically zero.
    fn abs_majorant_shift_ratio(
        &self,
        n_start: usize,
        require_nonvanishing: bool,
    ) -> Result<Option<(UniPolyQ, UniPolyQ)>, CtError> {
        if self.poly_num.is_zero() {
            if require_nonvanishing {
                return Err(CtError::NonVanishingCheckFailed(
                    "ClosedHypergeomTerm.poly_num is identically zero".into(),
                ));
            }
            return Ok(None);
        }

        // Hypergeometric core with |z_n|: all binomial and Pochhammer shift polynomials are > 0.
        let mut num = UniPolyQ::constant(self.z_n.abs());
        let mut den = UniPolyQ::one();
        for b in &self.binom_factors {
            let (bn, bd) = b.shift_ratio_poly();
            num = num.mul(&bn);
            den = den.mul(&bd);
        }
        for p in &self.pochhammer_factors {
            let (pn, pd) = p.shift_ratio_poly();
            num = num.mul(&pn);
            den = den.mul(&pd);
        }

        // Polynomial numerator: use exact |poly_num| if single-sign on n >= n_start,
        // else majorize by 1 + sum |c_i| n^i > 0.
        match self.poly_num.shifted_nonneg_nonvanishing(n_start) {
            Ok(s) => {
                let abs_p = self.poly_num.scale(&rat_int(i64::from(s)));
                num = num.mul(&abs_p.shift(1));
                den = den.mul(&abs_p);
            }
            Err(e) => {
                if require_nonvanishing {
                    return Err(e);
                }
                let mut p_bar = UniPolyQ::one();
                let n_lin = UniPolyQ::linear(BigRational::zero(), BigRational::one());
                for (i, c) in self.poly_num.coeffs.iter().enumerate() {
                    if !c.is_zero() {
                        p_bar = p_bar.add(&n_lin.pow(i).scale(&c.abs()));
                    }
                }
                num = num.mul(&p_bar.shift(1));
                den = den.mul(&p_bar);
            }
        }

        // Denominator factors: each is already certified uniform sign on n >= n_start.
        for d in &self.den_factors {
            let s = d.shifted_nonneg_nonvanishing(n_start)?;
            let abs_d = d.scale(&rat_int(i64::from(s)));
            num = num.mul(&abs_d);
            den = den.mul(&abs_d.shift(1));
        }

        Ok(Some((num, den)))
    }
}

/// Right-hand side of a finite hypergeometric transformation identity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum TransformRhs {
    /// Another finite hypergeometric sum proved to satisfy the exact same recurrence.
    Sum(Box<FiniteCreativeTelescopingCert>),
    /// A closed-form hypergeometric sequence proved to satisfy the exact same recurrence.
    ClosedTerm(ClosedHypergeomTerm),
}

/// Certificate proving `L(n) = R(n)` for all `n >= lhs.n_start` by showing both sides
/// satisfy the same linear recurrence with non-vanishing leading coefficient and match
/// on all `lhs.order` initial base cases.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HypergeomTransformCert {
    pub lhs: FiniteCreativeTelescopingCert,
    pub rhs: TransformRhs,
}

/// Verdict returned upon successful verification of [`HypergeomTransformCert`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HypergeomTransformVerdict {
    pub n_start: usize,
    pub order: usize,
    pub base_cases_checked: usize,
}

/// Verify a [`HypergeomTransformCert`].
pub fn verify_hypergeom_transform(
    cert: &HypergeomTransformCert,
) -> Result<HypergeomTransformVerdict, CtError> {
    let lhs_verdict = verify_creative_telescoping(&cert.lhs)?;
    let n_start = lhs_verdict.n_start;
    let order = lhs_verdict.order;

    match &cert.rhs {
        TransformRhs::Sum(rhs_ct) => {
            verify_creative_telescoping(rhs_ct)?;
            if rhs_ct.n_start != n_start {
                return Err(CtError::RecurrenceMismatch(format!(
                    "n_start mismatch: lhs={}, rhs={}",
                    n_start, rhs_ct.n_start
                )));
            }
            if rhs_ct.order != order {
                return Err(CtError::RecurrenceMismatch(format!(
                    "order mismatch: lhs={}, rhs={}",
                    order, rhs_ct.order
                )));
            }
            for j in 0..=order {
                if !cert.lhs.c_polys[j].sub(&rhs_ct.c_polys[j]).is_zero() {
                    return Err(CtError::RecurrenceMismatch(format!(
                        "c_polys[{j}] differs between LHS and RHS"
                    )));
                }
            }
        }
        TransformRhs::ClosedTerm(term) => {
            term.validate(n_start)?;
            // Verify sum_{j=0}^order c_j(n) * (T(n + j) / H_T(n)) == 0 in Q[n].
            let (step_num, step_den) = term.core_shift_ratio_poly();

            // Build cumulative core ratios core_num[j] / core_den[j] = H_T(n + j) / H_T(n).
            let mut core_nums = Vec::with_capacity(order + 1);
            let mut core_dens = Vec::with_capacity(order + 1);
            core_nums.push(UniPolyQ::one());
            core_dens.push(UniPolyQ::one());
            for j in 0..order {
                let j_i64 = i64::try_from(j)
                    .map_err(|_| CtError::WorkLimitExceeded("j overflow".into()))?;
                core_nums.push(core_nums[j].mul(&step_num.shift(j_i64)));
                core_dens.push(core_dens[j].mul(&step_den.shift(j_i64)));
            }

            // Term j is c_j(n) * core_num[j] * poly_num(n + j) / (core_den[j] * prod_i den_i(n + j)).
            let mut term_nums = Vec::with_capacity(order + 1);
            let mut term_dens = Vec::with_capacity(order + 1);
            for j in 0..=order {
                let j_i64 = i64::try_from(j)
                    .map_err(|_| CtError::WorkLimitExceeded("j overflow".into()))?;
                let tn = cert.lhs.c_polys[j]
                    .mul(&core_nums[j])
                    .mul(&term.poly_num.shift(j_i64));
                let mut td = core_dens[j].clone();
                for d in &term.den_factors {
                    td = td.mul(&d.shift(j_i64));
                }
                // Defense-in-depth: confirm denominator does not vanish on n >= n_start.
                td.shifted_nonneg_nonvanishing(n_start).map_err(|e| {
                    CtError::NonVanishingCheckFailed(format!(
                        "ClosedTerm shift denominator at j={j}: {e}"
                    ))
                })?;
                term_nums.push(tn);
                term_dens.push(td);
            }

            // Clear all denominators: sum_j term_nums[j] * prod_{i != j} term_dens[i] == 0.
            let mut acc = UniPolyQ::zero();
            for (j, term_num) in term_nums.iter().enumerate() {
                let mut contrib = term_num.clone();
                for (i, td) in term_dens.iter().enumerate() {
                    if i != j {
                        contrib = contrib.mul(td);
                    }
                }
                acc = acc.add(&contrib);
            }
            if !acc.is_zero() {
                return Err(CtError::IdentityMismatch(
                    "ClosedTerm does not satisfy the LHS creative telescoping recurrence".into(),
                ));
            }
        }
    }

    // Exact base-case equality for all n in n_start .. n_start + order.
    for n in n_start..(n_start + order) {
        let lhs_val = cert.lhs.summand.eval_sum(n)?;
        let rhs_val = match &cert.rhs {
            TransformRhs::Sum(rhs_ct) => rhs_ct.summand.eval_sum(n)?,
            TransformRhs::ClosedTerm(term) => term.eval_at(n)?,
        };
        if lhs_val != rhs_val {
            return Err(CtError::BaseCaseMismatch(n));
        }
    }

    Ok(HypergeomTransformVerdict {
        n_start,
        order,
        base_cases_checked: order,
    })
}

/// Certificate proving an infinite series equality
/// `sum_{n >= n_start} w(n) * L(n) = sum_{n >= n_start} w(n) * R(n)`
/// with absolute geometric tail contraction `<= rho < 1` for all `n >= n_contraction_start`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransformedSeriesCert {
    pub transform: HypergeomTransformCert,
    pub weight: ClosedHypergeomTerm,
    pub n_contraction_start: usize,
    pub rho: BigRational,
}

/// Verdict returned upon successful verification of [`TransformedSeriesCert`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransformedSeriesVerdict {
    pub n_start: usize,
    pub order: usize,
    pub n_contraction_start: usize,
    pub rho: BigRational,
}

fn check_ratio_le_rho(
    num: &UniPolyQ,
    den: &UniPolyQ,
    rho: &BigRational,
    n_contraction_start: usize,
    side: &str,
) -> Result<(), CtError> {
    let den_sign = den
        .shifted_nonneg_nonvanishing(n_contraction_start)
        .map_err(|e| {
            CtError::ConvergenceCheckFailed(format!(
                "{side} majorant denominator check failed: {e}"
            ))
        })?;
    if den_sign <= 0 {
        return Err(CtError::ConvergenceCheckFailed(format!(
            "{side} majorant denominator is not strictly positive for n >= {n_contraction_start}"
        )));
    }
    let gap = den.scale(rho).sub(num);
    gap.shifted_nonneg(n_contraction_start).map_err(|e| {
        CtError::ConvergenceCheckFailed(format!(
            "{side} contraction bound rho * den - num >= 0 failed: {e}"
        ))
    })
}

/// Verify a [`TransformedSeriesCert`].
pub fn verify_transformed_series(
    cert: &TransformedSeriesCert,
) -> Result<TransformedSeriesVerdict, CtError> {
    let t_verdict = verify_hypergeom_transform(&cert.transform)?;
    let n_start = t_verdict.n_start;

    validate_rat(&cert.rho, "TransformedSeriesCert.rho")?;
    if !cert.rho.is_positive() || cert.rho >= BigRational::one() {
        return Err(CtError::ConvergenceCheckFailed(format!(
            "contraction ratio rho={} must satisfy 0 < rho < 1",
            cert.rho
        )));
    }
    if cert.n_contraction_start < n_start || cert.n_contraction_start > MAX_N_START {
        return Err(CtError::InvalidParameter(format!(
            "n_contraction_start={} must lie in {n_start}..={MAX_N_START}",
            cert.n_contraction_start
        )));
    }

    // Weight must be valid and strictly non-vanishing for all n >= n_start.
    cert.weight.validate(n_start)?;
    let Some((w_num, w_den)) = cert.weight.abs_majorant_shift_ratio(n_start, true)? else {
        return Err(CtError::NonVanishingCheckFailed(
            "weight must not be identically zero".into(),
        ));
    };

    // Certify |w(n+1)| * M_lhs(n+1) / (|w(n)| * M_lhs(n)) <= rho for all n >= n_contraction_start.
    if let Some((l_num, l_den)) = cert.transform.lhs.summand.majorant_shift_ratio(n_start)? {
        let num = w_num.mul(&l_num);
        let den = w_den.mul(&l_den);
        check_ratio_le_rho(&num, &den, &cert.rho, cert.n_contraction_start, "LHS")?;
    }

    // Certify |w(n+1)| * M_rhs(n+1) / (|w(n)| * M_rhs(n)) <= rho for all n >= n_contraction_start.
    let rhs_ratio = match &cert.transform.rhs {
        TransformRhs::Sum(rhs_ct) => rhs_ct.summand.majorant_shift_ratio(n_start)?,
        TransformRhs::ClosedTerm(term) => term.abs_majorant_shift_ratio(n_start, false)?,
    };
    if let Some((r_num, r_den)) = rhs_ratio {
        let num = w_num.mul(&r_num);
        let den = w_den.mul(&r_den);
        check_ratio_le_rho(&num, &den, &cert.rho, cert.n_contraction_start, "RHS")?;
    }

    Ok(TransformedSeriesVerdict {
        n_start,
        order: t_verdict.order,
        n_contraction_start: cert.n_contraction_start,
        rho: cert.rho.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    /// Vandermonde: sum_{k=0}^n C(n, k)^2 = C(2n, n).
    /// Order-1 recurrence: (n + 1) S(n + 1) - (4n + 2) S(n) = 0.
    /// Certificate: G(n, k) = -(k^2 * (3n - 2k + 3)) / (n + 1)^2 * C(n + 1, k)^2.
    fn vandermonde_ct() -> FiniteCreativeTelescopingCert {
        FiniteCreativeTelescopingCert {
            summand: FiniteHypergeomSummand {
                support_slope: 1,
                support_offset: 0,
                support_binom_pow: 2,
                z_n: BigRational::one(),
                z_k: BigRational::one(),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
            },
            n_start: 0,
            order: 1,
            c_polys: vec![UniPolyQ::from_ints(&[-2, -4]), UniPolyQ::from_ints(&[1, 1])],
            cert_num: BivPolyQ::from_int_terms(&[(0, 2, -3), (1, 2, -3), (0, 3, 2)]),
            cert_den_factors: vec![
                AffineNkFactor::from_ints(1, 1, 0),
                AffineNkFactor::from_ints(1, 1, 0),
            ],
        }
    }

    fn vandermonde_transform() -> HypergeomTransformCert {
        HypergeomTransformCert {
            lhs: vandermonde_ct(),
            rhs: TransformRhs::ClosedTerm(ClosedHypergeomTerm {
                z_n: BigRational::one(),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![UpperLowerN {
                    top_n: 2,
                    top_c: 0,
                    bot_n: 1,
                    bot_c: 0,
                    power: 1,
                }],
                pochhammer_factors: vec![],
            }),
        }
    }

    /// Apéry zeta(3) order-2 recurrence for S(n) = sum_{k=0}^n C(n, k)^2 C(n + k, k)^2:
    /// (n + 2)^3 S(n + 2) - (34n^3 + 153n^2 + 231n + 117) S(n + 1) + (n + 1)^3 S(n) = 0.
    fn apery_ct() -> FiniteCreativeTelescopingCert {
        FiniteCreativeTelescopingCert {
            summand: FiniteHypergeomSummand {
                support_slope: 1,
                support_offset: 0,
                support_binom_pow: 2,
                z_n: BigRational::one(),
                z_k: BigRational::one(),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![ExtraBinomFactor::UpperNkLowerK {
                    top_n: 1,
                    top_k: 1,
                    top_c: 0,
                    power: 2,
                }],
            },
            n_start: 0,
            order: 2,
            c_polys: vec![
                UniPolyQ::from_ints(&[1, 3, 3, 1]),
                UniPolyQ::from_ints(&[-117, -231, -153, -34]),
                UniPolyQ::from_ints(&[8, 12, 6, 1]),
            ],
            cert_num: BivPolyQ::from_int_terms(&[
                (0, 4, -384),
                (0, 5, -144),
                (0, 6, 96),
                (1, 4, -1216),
                (1, 5, -240),
                (1, 6, 160),
                (2, 4, -1504),
                (2, 5, -132),
                (2, 6, 88),
                (3, 4, -912),
                (3, 5, -24),
                (3, 6, 16),
                (4, 4, -272),
                (5, 4, -32),
            ]),
            cert_den_factors: vec![
                AffineNkFactor::from_ints(2, 1, 0),
                AffineNkFactor::from_ints(2, 1, 0),
                AffineNkFactor::from_ints(1, 1, 1),
                AffineNkFactor::from_ints(1, 1, 1),
                AffineNkFactor::from_ints(2, 1, 1),
                AffineNkFactor::from_ints(2, 1, 1),
            ],
        }
    }

    /// Delannoy identity (order-2 Sum = Sum):
    /// sum_{k=0}^n C(n, k) C(n + k, k) = sum_{k=0}^n C(n, k)^2 2^k.
    /// Recurrence: (n + 2) D(n + 2) - 3(2n + 3) D(n + 1) + (n + 1) D(n) = 0.
    fn delannoy_transform() -> HypergeomTransformCert {
        let c_polys = vec![
            UniPolyQ::from_ints(&[1, 1]),
            UniPolyQ::from_ints(&[-9, -6]),
            UniPolyQ::from_ints(&[2, 1]),
        ];
        let lhs = FiniteCreativeTelescopingCert {
            summand: FiniteHypergeomSummand {
                support_slope: 1,
                support_offset: 0,
                support_binom_pow: 1,
                z_n: BigRational::one(),
                z_k: BigRational::one(),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![ExtraBinomFactor::UpperNkLowerK {
                    top_n: 1,
                    top_k: 1,
                    top_c: 0,
                    power: 1,
                }],
            },
            n_start: 0,
            order: 2,
            c_polys: c_polys.clone(),
            cert_num: BivPolyQ::from_int_terms(&[(0, 2, -6), (1, 2, -4)]),
            cert_den_factors: vec![
                AffineNkFactor::from_ints(1, 1, 1),
                AffineNkFactor::from_ints(2, 1, 1),
            ],
        };
        let rhs = FiniteCreativeTelescopingCert {
            summand: FiniteHypergeomSummand {
                support_slope: 1,
                support_offset: 0,
                support_binom_pow: 2,
                z_n: BigRational::one(),
                z_k: rat_int(2),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
            },
            n_start: 0,
            order: 2,
            c_polys,
            cert_num: BivPolyQ::from_int_terms(&[
                (0, 2, -2),
                (0, 3, -2),
                (0, 4, 1),
                (1, 2, -7),
                (1, 3, -2),
                (1, 4, 1),
                (2, 2, -7),
                (3, 2, -2),
            ]),
            cert_den_factors: vec![
                AffineNkFactor::from_ints(1, 1, 0),
                AffineNkFactor::from_ints(1, 1, 0),
                AffineNkFactor::from_ints(2, 1, 0),
                AffineNkFactor::from_ints(2, 1, 0),
            ],
        };
        HypergeomTransformCert {
            lhs,
            rhs: TransformRhs::Sum(Box::new(rhs)),
        }
    }

    /// Pfaff-Saalschütz identity (a = 1/2, b = 1/2, c = 3):
    /// sum_{k=0}^n C(n, k) C(n + 1, k)^(-1) * (1/2)_k^2 / ((1)_k (3)_k) = (5/2)_n^2 / ((3)_n (2)_n).
    fn pfaff_saalschutz_transform() -> HypergeomTransformCert {
        let lhs = FiniteCreativeTelescopingCert {
            summand: FiniteHypergeomSummand {
                support_slope: 1,
                support_offset: 0,
                support_binom_pow: 1,
                z_n: BigRational::one(),
                z_k: BigRational::one(),
                poly_num: BivPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![
                    ExtraBinomFactor::UpperNkLowerK {
                        top_n: 1,
                        top_k: 0,
                        top_c: 1,
                        power: -1,
                    },
                    ExtraBinomFactor::RisingPochhammer {
                        base: r(1, 2),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: 2,
                    },
                    ExtraBinomFactor::RisingPochhammer {
                        base: r(1, 1),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: -1,
                    },
                    ExtraBinomFactor::RisingPochhammer {
                        base: r(3, 1),
                        is_len_k: true,
                        slope_n: 0,
                        offset: 0,
                        power: -1,
                    },
                ],
            },
            n_start: 0,
            order: 1,
            c_polys: vec![
                UniPolyQ::from_ints(&[-25, -20, -4]),
                UniPolyQ::from_ints(&[24, 20, 4]),
            ],
            cert_num: BivPolyQ::from_int_terms(&[(0, 1, -16), (0, 2, -8), (1, 1, -8), (1, 2, -4)]),
            cert_den_factors: vec![AffineNkFactor::from_ints(1, 1, 0)],
        };
        let rhs = ClosedHypergeomTerm {
            z_n: BigRational::one(),
            poly_num: UniPolyQ::one(),
            den_factors: vec![],
            binom_factors: vec![],
            pochhammer_factors: vec![
                ClosedPochhammer {
                    base: r(5, 2),
                    stride_n: 1,
                    offset: 0,
                    power: 2,
                },
                ClosedPochhammer {
                    base: r(3, 1),
                    stride_n: 1,
                    offset: 0,
                    power: -1,
                },
                ClosedPochhammer {
                    base: r(2, 1),
                    stride_n: 1,
                    offset: 0,
                    power: -1,
                },
            ],
        };
        HypergeomTransformCert {
            lhs,
            rhs: TransformRhs::ClosedTerm(rhs),
        }
    }

    #[test]
    fn positive_order1_vandermonde_closed_term() -> Result<(), Box<dyn std::error::Error>> {
        let verdict = verify_hypergeom_transform(&vandermonde_transform())?;
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.order, 1);
        assert_eq!(verdict.base_cases_checked, 1);
        Ok(())
    }

    #[test]
    fn positive_order2_apery_zeta3_recurrence() -> Result<(), Box<dyn std::error::Error>> {
        let verdict = verify_creative_telescoping(&apery_ct())?;
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.order, 2);
        assert_eq!(verdict.leading_sign, 1);
        assert_eq!(verdict.checked_points, 4);
        Ok(())
    }

    #[test]
    fn positive_order2_delannoy_sum_to_sum() -> Result<(), Box<dyn std::error::Error>> {
        let verdict = verify_hypergeom_transform(&delannoy_transform())?;
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.order, 2);
        assert_eq!(verdict.base_cases_checked, 2);
        Ok(())
    }

    #[test]
    fn positive_pfaff_saalschutz_negative_binom_and_pochhammer()
    -> Result<(), Box<dyn std::error::Error>> {
        let verdict = verify_hypergeom_transform(&pfaff_saalschutz_transform())?;
        assert_eq!(verdict.n_start, 0);
        assert_eq!(verdict.order, 1);
        assert_eq!(verdict.base_cases_checked, 1);
        Ok(())
    }

    #[test]
    fn positive_transformed_series_vandermonde_weighted() -> Result<(), Box<dyn std::error::Error>>
    {
        let cert = TransformedSeriesCert {
            transform: vandermonde_transform(),
            weight: ClosedHypergeomTerm {
                z_n: r(1, 8),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
            n_contraction_start: 0,
            rho: r(1, 2),
        };
        let verdict = verify_transformed_series(&cert)?;
        assert_eq!(verdict.rho, r(1, 2));
        assert_eq!(verdict.order, 1);
        Ok(())
    }

    #[test]
    fn positive_transformed_series_delannoy_weighted() -> Result<(), Box<dyn std::error::Error>> {
        let cert = TransformedSeriesCert {
            transform: delannoy_transform(),
            weight: ClosedHypergeomTerm {
                z_n: r(1, 16),
                poly_num: UniPolyQ::one(),
                den_factors: vec![UniPolyQ::from_ints(&[1, 1])],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
            n_contraction_start: 0,
            rho: r(1, 2),
        };
        let verdict = verify_transformed_series(&cert)?;
        assert_eq!(verdict.rho, r(1, 2));
        assert_eq!(verdict.order, 2);
        Ok(())
    }

    #[test]
    fn positive_transformed_series_pfaff_saalschutz_weighted()
    -> Result<(), Box<dyn std::error::Error>> {
        let cert = TransformedSeriesCert {
            transform: pfaff_saalschutz_transform(),
            weight: ClosedHypergeomTerm {
                z_n: r(1, 4),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
            n_contraction_start: 0,
            rho: r(1, 2),
        };
        let verdict = verify_transformed_series(&cert)?;
        assert_eq!(verdict.rho, r(1, 2));
        Ok(())
    }

    #[test]
    fn reject_hidden_pole_in_cert_den_factors() {
        let mut ct = vandermonde_ct();
        // (n - k + 1) vanishes along k = n + 1 inside extended range 0 <= k <= U_ext(n) + 1 = n + 2.
        ct.cert_den_factors
            .push(AffineNkFactor::from_ints(1, 1, -1));
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::NonVanishingCheckFailed(_))
        ));
    }

    #[test]
    fn reject_hidden_pole_at_u_ext_plus_one() {
        let mut ct = vandermonde_ct();
        // For vandermonde_ct(), U_ext(n) = n + 1, so U_ext(n) + 1 = n + 2.
        // AffineNkFactor { c0: 2, cn: 1, ck: -1 } is (U_ext(n) + 1 - k), which is strictly
        // positive on 0 <= k <= U_ext(n) and vanishes at k = U_ext(n) + 1.
        ct.cert_den_factors
            .push(AffineNkFactor::from_ints(2, 1, -1));
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::NonVanishingCheckFailed(_))
        ));
    }

    #[test]
    fn reject_leading_coeff_vanishing_at_n_eq_2() {
        let mut ct = vandermonde_ct();
        // Multiply recurrence by (n - 2): c_1(n) = (n + 1)(n - 2) vanishes at n = 2.
        let factor = UniPolyQ::from_ints(&[-2, 1]);
        ct.c_polys = ct.c_polys.iter().map(|p| p.mul(&factor)).collect();
        let factor_biv = BivPolyQ::from_int_terms(&[(0, 0, -2), (1, 0, 1)]);
        if let Ok(scaled_cert) = ct.cert_num.mul(&factor_biv) {
            ct.cert_num = scaled_cert;
        }
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::NonVanishingCheckFailed(_))
        ));
    }

    #[test]
    fn reject_base_case_mismatch_at_n_start_plus_order_minus_1() {
        let mut tr = delannoy_transform();
        // Scale RHS summand by 2 so it satisfies the exact same order-2 recurrence
        // (and even matches if we only broke the second base case via a different poly),
        // or scale by 2 to fail base cases; even sharper: break ONLY n = n_start + order - 1
        // by verifying order-1 base-case mismatch with 2 * C(2n, n).
        if let TransformRhs::Sum(ref mut rhs) = tr.rhs {
            rhs.summand.poly_num = BivPolyQ::from_int_terms(&[(0, 0, 2)]);
            rhs.cert_num = BivPolyQ::from_int_terms(&[
                (0, 2, -4),
                (0, 3, -4),
                (0, 4, 2),
                (1, 2, -14),
                (1, 3, -4),
                (1, 4, 2),
                (2, 2, -14),
                (3, 2, -4),
            ]);
        }
        assert!(matches!(
            verify_hypergeom_transform(&tr),
            Err(CtError::BaseCaseMismatch(0))
        ));

        // Also test exact mismatch specifically at n_start + order - 1 = 1 using a recurrence
        // where both sides agree at n = 0 (both equal 1) and diverge at n = 1!
        // Specifically: Vandermonde shifted to order 2? Even simpler:
        // Delannoy has D(0) = 1, D(1) = 3. The Pell-like sequence with D'(0) = 1, D'(1) = 3
        // can't differ on n = 1 without differing at n = 0 unless it's a different solution
        // of the SAME order-2 recurrence: S_rhs(n) = sum C(n,k)^2 2^k satisfies D(0)=1, D(1)=3.
        // For order 1 starting at n_start = 1, n_start + order - 1 = 1:
        let mut v_tr = vandermonde_transform();
        v_tr.lhs.n_start = 1;
        if let TransformRhs::ClosedTerm(ref mut term) = v_tr.rhs {
            term.poly_num = UniPolyQ::from_ints(&[3]);
        }
        assert!(matches!(
            verify_hypergeom_transform(&v_tr),
            Err(CtError::BaseCaseMismatch(1))
        ));
    }

    #[test]
    fn reject_mutated_cert_num() {
        let mut ct = apery_ct();
        ct.cert_num.terms[0].coeff += BigRational::one();
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::IdentityMismatch(_))
        ));
    }

    #[test]
    fn reject_mutated_c_polys() {
        let mut ct = apery_ct();
        ct.c_polys[1].coeffs[0] += BigRational::one();
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::IdentityMismatch(_))
        ));
    }

    #[test]
    fn reject_mismatched_c_polys_between_lhs_and_rhs() {
        let mut tr = delannoy_transform();
        if let TransformRhs::Sum(ref mut rhs) = tr.rhs {
            // Double all RHS recurrence polynomials and cert_num: RHS is still valid on its own,
            // but its c_polys do not match LHS.
            let two = rat_int(2);
            rhs.c_polys = rhs.c_polys.iter().map(|p| p.scale(&two)).collect();
            if let Ok(scaled) = rhs.cert_num.scale(&two) {
                rhs.cert_num = scaled;
            }
        }
        assert!(matches!(
            verify_hypergeom_transform(&tr),
            Err(CtError::RecurrenceMismatch(_))
        ));
    }

    #[test]
    fn reject_rho_ge_one_in_transformed_series() {
        let cert = TransformedSeriesCert {
            transform: vandermonde_transform(),
            weight: ClosedHypergeomTerm {
                z_n: r(1, 8),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
            n_contraction_start: 0,
            rho: BigRational::one(),
        };
        assert!(matches!(
            verify_transformed_series(&cert),
            Err(CtError::ConvergenceCheckFailed(_))
        ));
    }

    #[test]
    fn reject_negative_extra_binom_violating_top_ge_k() {
        let mut ct = vandermonde_ct();
        // C(n, k)^(-1) violates top >= k on extended range k <= U_ext(n) = n + 1.
        ct.summand
            .binom_factors
            .push(ExtraBinomFactor::UpperNkLowerK {
                top_n: 1,
                top_k: 0,
                top_c: 0,
                power: -1,
            });
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::NonNegativityCheckFailed(_))
        ));
    }

    #[test]
    fn reject_nonzero_boundary_g_at_k_zero() {
        let mut ct = vandermonde_ct();
        ct.cert_num.terms.push(BivTermQ {
            deg_n: 0,
            deg_k: 0,
            coeff: BigRational::one(),
        });
        assert!(matches!(
            verify_creative_telescoping(&ct),
            Err(CtError::BoundaryVanishingFailed(_))
        ));
    }

    #[test]
    fn reject_divergent_weight_in_transformed_series() {
        // Weight 2^(-n) against C(2n, n) ~ 4^n diverges (ratio ~ 2 > 1).
        let cert = TransformedSeriesCert {
            transform: vandermonde_transform(),
            weight: ClosedHypergeomTerm {
                z_n: r(1, 2),
                poly_num: UniPolyQ::one(),
                den_factors: vec![],
                binom_factors: vec![],
                pochhammer_factors: vec![],
            },
            n_contraction_start: 0,
            rho: r(9, 10),
        };
        assert!(matches!(
            verify_transformed_series(&cert),
            Err(CtError::ConvergenceCheckFailed(_))
        ));
    }

    #[test]
    fn reject_serde_unknown_fields() {
        let json = r#"{"coeffs": [], "extra_field": 1}"#;
        let parsed: Result<UniPolyQ, _> = serde_json::from_str(json);
        assert!(parsed.is_err());
    }
}
