//! Minimal pure-Rust L0 verifier for parametric Polynomial Continued Fractions (PCFs).
//!
//! All checks use exact bivariate polynomials over `Q[n, p]` and exact `BigRational` arithmetic.
//! Floating-point numbers are never used. Every certificate checks both algebraic identity
//! and an explicit convergence condition over all integers `n >= n0` and all real `p >= p_min`.

use super::{Pcf, UniPoly};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::fmt;
use thiserror::Error;

/// Maximum allowed polynomial degree in each variable (`n` and the parameter `p`).
pub const MAX_BIV_DEGREE: usize = 16;

/// Maximum allowed starting index `n0` in a convergence certificate.
pub const MAX_CONVERGENCE_START: i64 = 128;

/// Maximum allowed nesting depth for recursive parametric certificates.
pub const MAX_CERT_DEPTH: usize = 16;

/// Errors returned when a parametric PCF specification or certificate fails verification.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum ParametricVerifyError {
    #[error("polynomial degree exceeds limit {MAX_BIV_DEGREE}")]
    DegreeExceeded,
    #[error("invalid parametric PCF specification: {0}")]
    InvalidPcf(String),
    #[error("convergence certificate failed: {0}")]
    InvalidConvergence(String),
    #[error("parametric Euler identity failed: {0}")]
    InvalidEulerIdentity(String),
    #[error("parametric Bauer-Muir transform failed: {0}")]
    InvalidBauerMuir(String),
    #[error("parametric matrix gauge identity failed: {0}")]
    InvalidMatrixGauge(String),
    #[error("certificate nesting depth exceeds limit {MAX_CERT_DEPTH}")]
    CertDepthExceeded,
}

fn trim_rat_vec(v: &mut Vec<BigRational>) {
    while v.last().is_some_and(Zero::is_zero) {
        v.pop();
    }
}

fn shift_uni_coeffs(coeffs: &[BigRational], shift: &BigRational) -> Vec<BigRational> {
    if coeffs.is_empty() || shift.is_zero() {
        let mut out = coeffs.to_vec();
        trim_rat_vec(&mut out);
        return out;
    }
    let mut acc: Vec<BigRational> = Vec::new();
    for c in coeffs.iter().rev() {
        let mut next = vec![BigRational::zero(); acc.len() + 1];
        for (j, a) in acc.iter().enumerate() {
            next[j] += a * shift;
            next[j + 1] += a;
        }
        next[0] += c;
        trim_rat_vec(&mut next);
        acc = next;
    }
    acc
}

fn rat_from_i64(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

/// Exact bivariate polynomial in `(n, p)` over `Q`.
///
/// Stored in canonical lowest-degree-first form: `coeffs[i][j]` is the coefficient
/// of `n^i * p^j`. Trailing zero entries and trailing empty rows are removed.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BivPoly {
    pub coeffs: Vec<Vec<BigRational>>,
}

impl BivPoly {
    /// Returns the zero polynomial `0`.
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    /// Returns the constant polynomial `1`.
    pub fn one() -> Self {
        Self {
            coeffs: vec![vec![BigRational::one()]],
        }
    }

    /// Returns a constant polynomial `c`.
    pub fn constant(c: BigRational) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self {
                coeffs: vec![vec![c]],
            }
        }
    }

    /// Returns the constant integer polynomial `c`.
    pub fn from_i64(c: i64) -> Self {
        Self::constant(rat_from_i64(c))
    }

    /// Returns the variable polynomial `n`.
    pub fn var_n() -> Self {
        Self {
            coeffs: vec![Vec::new(), vec![BigRational::one()]],
        }
    }

    /// Returns the variable polynomial `p`.
    pub fn var_p() -> Self {
        Self {
            coeffs: vec![vec![BigRational::zero(), BigRational::one()]],
        }
    }

    /// Builds a canonical `BivPoly` from a 2D table where `coeffs[i][j]` is the
    /// coefficient of `n^i * p^j`, rejecting degrees above `MAX_BIV_DEGREE`.
    pub fn from_coeffs(mut coeffs: Vec<Vec<BigRational>>) -> Result<Self, ParametricVerifyError> {
        for row in &mut coeffs {
            trim_rat_vec(row);
        }
        while coeffs.last().is_some_and(Vec::is_empty) {
            coeffs.pop();
        }
        let poly = Self { coeffs };
        if poly.deg_n() > MAX_BIV_DEGREE || poly.deg_p() > MAX_BIV_DEGREE {
            return Err(ParametricVerifyError::DegreeExceeded);
        }
        Ok(poly)
    }

    /// Builds a canonical `BivPoly` from an integer table where `rows[i][j]` is
    /// the coefficient of `n^i * p^j`.
    pub fn from_i64_grid(rows: &[&[i64]]) -> Result<Self, ParametricVerifyError> {
        let coeffs = rows
            .iter()
            .map(|row| row.iter().map(|&c| rat_from_i64(c)).collect())
            .collect();
        Self::from_coeffs(coeffs)
    }

    /// Embeds a univariate polynomial in `n` as a `BivPoly`.
    pub fn from_n_poly(poly: &UniPoly) -> Result<Self, ParametricVerifyError> {
        let coeffs = poly
            .coeffs
            .iter()
            .map(|c| {
                if c.is_zero() {
                    Vec::new()
                } else {
                    vec![c.clone()]
                }
            })
            .collect();
        Self::from_coeffs(coeffs)
    }

    /// Embeds a univariate polynomial in `p` as a `BivPoly` of degree 0 in `n`.
    pub fn from_p_poly(poly: &UniPoly) -> Result<Self, ParametricVerifyError> {
        Self::from_coeffs(vec![poly.coeffs.clone()])
    }

    /// Returns a normalized copy and checks degree limits in both variables.
    pub fn canonicalize(&self) -> Result<Self, ParametricVerifyError> {
        Self::from_coeffs(self.coeffs.clone())
    }

    /// Returns `true` if the polynomial is identically zero.
    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|row| row.iter().all(Zero::is_zero))
    }

    /// Returns the degree in `n` (`0` for constants and zero).
    pub fn deg_n(&self) -> usize {
        self.coeffs
            .iter()
            .rposition(|row| row.iter().any(|c| !c.is_zero()))
            .unwrap_or(0)
    }

    /// Returns the degree in `p` (`0` for polynomials independent of `p`).
    pub fn deg_p(&self) -> usize {
        self.coeffs
            .iter()
            .filter_map(|row| row.iter().rposition(|c| !c.is_zero()))
            .max()
            .unwrap_or(0)
    }

    /// Returns `true` if the polynomial has degree `0` in `n`.
    pub fn is_independent_of_n(&self) -> bool {
        self.deg_n() == 0
    }

    /// Returns the coefficient of `n^i * p^j`.
    pub fn coeff(&self, i: usize, j: usize) -> BigRational {
        self.coeffs
            .get(i)
            .and_then(|row| row.get(j))
            .cloned()
            .unwrap_or_else(BigRational::zero)
    }

    /// Returns `-self`.
    pub fn neg(&self) -> Self {
        let mut coeffs: Vec<Vec<BigRational>> = self
            .coeffs
            .iter()
            .map(|row| {
                let mut r: Vec<BigRational> = row.iter().map(|c| -c).collect();
                trim_rat_vec(&mut r);
                r
            })
            .collect();
        while coeffs.last().is_some_and(Vec::is_empty) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// Returns `s * self`.
    pub fn scale(&self, s: &BigRational) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero();
        }
        let mut coeffs: Vec<Vec<BigRational>> = self
            .coeffs
            .iter()
            .map(|row| {
                let mut r: Vec<BigRational> = row.iter().map(|c| c * s).collect();
                trim_rat_vec(&mut r);
                r
            })
            .collect();
        while coeffs.last().is_some_and(Vec::is_empty) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// Returns `self + other`.
    pub fn add(&self, other: &Self) -> Self {
        let rows = self.coeffs.len().max(other.coeffs.len());
        let mut out = Vec::with_capacity(rows);
        for i in 0..rows {
            let r1 = self.coeffs.get(i).map(Vec::as_slice).unwrap_or(&[]);
            let r2 = other.coeffs.get(i).map(Vec::as_slice).unwrap_or(&[]);
            let cols = r1.len().max(r2.len());
            let mut row = vec![BigRational::zero(); cols];
            for (j, c) in r1.iter().enumerate() {
                row[j] += c;
            }
            for (j, c) in r2.iter().enumerate() {
                row[j] += c;
            }
            trim_rat_vec(&mut row);
            out.push(row);
        }
        while out.last().is_some_and(Vec::is_empty) {
            out.pop();
        }
        Self { coeffs: out }
    }

    /// Returns `self - other`.
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    /// Returns `self * other`, enforcing `MAX_BIV_DEGREE` in both `n` and `p`.
    pub fn mul(&self, other: &Self) -> Result<Self, ParametricVerifyError> {
        let a = self.canonicalize()?;
        let b = other.canonicalize()?;
        if a.is_zero() || b.is_zero() {
            return Ok(Self::zero());
        }
        let dn = a.deg_n() + b.deg_n();
        let dp = a.deg_p() + b.deg_p();
        if dn > MAX_BIV_DEGREE || dp > MAX_BIV_DEGREE {
            return Err(ParametricVerifyError::DegreeExceeded);
        }
        let mut out = vec![vec![BigRational::zero(); dp + 1]; dn + 1];
        for (i1, r1) in a.coeffs.iter().enumerate() {
            for (j1, c1) in r1.iter().enumerate() {
                if c1.is_zero() {
                    continue;
                }
                for (i2, r2) in b.coeffs.iter().enumerate() {
                    for (j2, c2) in r2.iter().enumerate() {
                        if !c2.is_zero() {
                            out[i1 + i2][j1 + j2] += c1 * c2;
                        }
                    }
                }
            }
        }
        Self::from_coeffs(out)
    }

    /// Exact polynomial shift `P(n + shift, p)`.
    pub fn shift_n(&self, shift: i64) -> Result<Self, ParametricVerifyError> {
        let canon = self.canonicalize()?;
        if canon.is_zero() || shift == 0 || canon.deg_n() == 0 {
            return Ok(canon);
        }
        let linear = Self::var_n().add(&Self::from_i64(shift));
        let mut acc = Self::zero();
        for row in canon.coeffs.iter().rev() {
            let row_poly = if row.is_empty() {
                Self::zero()
            } else {
                Self {
                    coeffs: vec![row.clone()],
                }
            };
            acc = acc.mul(&linear)?.add(&row_poly);
        }
        Ok(acc)
    }

    /// Exact polynomial shift `P(n, p + shift)`.
    pub fn shift_p(&self, shift: &BigRational) -> Result<Self, ParametricVerifyError> {
        let canon = self.canonicalize()?;
        if canon.is_zero() || shift.is_zero() || canon.deg_p() == 0 {
            return Ok(canon);
        }
        let shifted_rows = canon
            .coeffs
            .iter()
            .map(|row| shift_uni_coeffs(row, shift))
            .collect();
        Self::from_coeffs(shifted_rows)
    }

    /// Exact simultaneous shift `Q(u, v) = P(n0 + u, p0 + v)`.
    pub fn shift_np(&self, n0: i64, p0: &BigRational) -> Result<Self, ParametricVerifyError> {
        self.shift_n(n0)?.shift_p(p0)
    }

    /// Evaluates `p = p_val`, returning a univariate polynomial in `n`.
    pub fn eval_p(&self, p_val: &BigRational) -> UniPoly {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for row in &self.coeffs {
            let mut acc = BigRational::zero();
            for c in row.iter().rev() {
                acc = acc * p_val + c;
            }
            out.push(acc);
        }
        UniPoly::from_coeffs(out)
    }

    /// Evaluates `n = n_val`, returning a univariate polynomial in `p`.
    pub fn eval_n(&self, n_val: i64) -> UniPoly {
        let n_rat = rat_from_i64(n_val);
        let mut acc: Vec<BigRational> = Vec::new();
        for row in self.coeffs.iter().rev() {
            for c in &mut acc {
                *c = &*c * &n_rat;
            }
            if row.len() > acc.len() {
                acc.resize(row.len(), BigRational::zero());
            }
            for (j, c) in row.iter().enumerate() {
                acc[j] += c;
            }
        }
        UniPoly::from_coeffs(acc)
    }

    /// Evaluates `n = n_val`, returning a `BivPoly` of degree `0` in `n`.
    pub fn eval_n_biv(&self, n_val: i64) -> Result<Self, ParametricVerifyError> {
        Self::from_p_poly(&self.eval_n(n_val))
    }

    /// Evaluates `P(n_val, p_val)` in `Q`.
    pub fn eval_np(&self, n_val: i64, p_val: &BigRational) -> BigRational {
        self.eval_p(p_val).eval_i64(n_val)
    }

    /// Sound sufficient check that `P(n, p) >= 0` for all real `n >= n0` and `p >= p0`.
    ///
    /// Substitutes `n = n0 + u` and `p = p0 + v` and checks that every coefficient
    /// in `Q[u, v]` is non-negative.
    pub fn is_nonneg_from(&self, n0: i64, p0: &BigRational) -> bool {
        let Ok(shifted) = self.shift_np(n0, p0) else {
            return false;
        };
        shifted
            .coeffs
            .iter()
            .all(|row| row.iter().all(|c| !c.is_negative()))
    }

    /// Sound sufficient check that `P(n, p) > 0` for all real `n >= n0` and `p >= p0`.
    ///
    /// Substitutes `n = n0 + u` and `p = p0 + v` and checks that every coefficient
    /// is non-negative and the constant term `P(n0, p0)` is strictly positive.
    pub fn is_positive_from(&self, n0: i64, p0: &BigRational) -> bool {
        let Ok(shifted) = self.shift_np(n0, p0) else {
            return false;
        };
        if !shifted.coeff(0, 0).is_positive() {
            return false;
        }
        shifted
            .coeffs
            .iter()
            .all(|row| row.iter().all(|c| !c.is_negative()))
    }

    /// Sound sufficient check that `P(n, p) != 0` for all real `n >= n0` and `p >= p0`.
    pub fn is_nonzero_from(&self, n0: i64, p0: &BigRational) -> bool {
        self.is_positive_from(n0, p0) || self.neg().is_positive_from(n0, p0)
    }
}

impl fmt::Display for BivPoly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut first = true;
        for (i, row) in self.coeffs.iter().enumerate() {
            for (j, c) in row.iter().enumerate() {
                if c.is_zero() {
                    continue;
                }
                if !first {
                    if c.is_positive() {
                        write!(f, " + ")?;
                    } else {
                        write!(f, " - ")?;
                    }
                } else if c.is_negative() {
                    write!(f, "-")?;
                }
                let abs_c = c.abs();
                if i == 0 && j == 0 {
                    write!(f, "{abs_c}")?;
                } else {
                    let mut wrote = false;
                    if !abs_c.is_one() {
                        write!(f, "{abs_c}")?;
                        wrote = true;
                    }
                    if i > 0 {
                        if wrote {
                            write!(f, "*")?;
                        }
                        if i == 1 {
                            write!(f, "n")?;
                        } else {
                            write!(f, "n^{i}")?;
                        }
                        wrote = true;
                    }
                    if j > 0 {
                        if wrote {
                            write!(f, "*")?;
                        }
                        if j == 1 {
                            write!(f, "p")?;
                        } else {
                            write!(f, "p^{j}")?;
                        }
                    }
                }
                first = false;
            }
        }
        Ok(())
    }
}

/// Parametric Polynomial Continued Fraction over a single real parameter `param >= p_min`:
/// `x(p) = b0(p) + K_{n=1}^inf (a_n(p) / b_n(p))`.
///
/// Optional overrides `a1, b1` (for `n = 1`) and `a2, b2` (for `n = 2`) must be polynomials
/// in `p` only (degree `0` in `n`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParametricPcf {
    pub param: String,
    pub p_min: BigRational,
    pub b0: BivPoly,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub a1: Option<BivPoly>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b1: Option<BivPoly>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub a2: Option<BivPoly>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b2: Option<BivPoly>,
    pub a: BivPoly,
    pub b: BivPoly,
}

impl ParametricPcf {
    /// Checks parameter naming, degree limits, and `n`-independence of `b0` and overrides.
    pub fn validate(&self) -> Result<(), ParametricVerifyError> {
        let valid_name = !self.param.is_empty()
            && self.param != "n"
            && self
                .param
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic())
            && self
                .param
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !valid_name {
            return Err(ParametricVerifyError::InvalidPcf(format!(
                "invalid parameter name '{}'",
                self.param
            )));
        }
        let b0 = self.b0.canonicalize()?;
        if !b0.is_independent_of_n() {
            return Err(ParametricVerifyError::InvalidPcf(
                "b0 must be independent of n".to_string(),
            ));
        }
        let _ = self.a.canonicalize()?;
        let _ = self.b.canonicalize()?;
        for (label, ov) in [
            ("a1", &self.a1),
            ("b1", &self.b1),
            ("a2", &self.a2),
            ("b2", &self.b2),
        ] {
            if let Some(poly) = ov {
                let canon = poly.canonicalize()?;
                if !canon.is_independent_of_n() {
                    return Err(ParametricVerifyError::InvalidPcf(format!(
                        "{label} override must be independent of n"
                    )));
                }
            }
        }
        Ok(())
    }

    /// Returns the first index `n >= 1` after which neither `a_n` nor `b_n` uses an override.
    pub fn override_end(&self) -> i64 {
        if self.a2.is_some() || self.b2.is_some() {
            3
        } else if self.a1.is_some() || self.b1.is_some() {
            2
        } else {
            1
        }
    }

    /// Returns `a_n(p)` as a `BivPoly` of degree `0` in `n`.
    pub fn eval_a_biv(&self, n: usize) -> Result<BivPoly, ParametricVerifyError> {
        if n == 1
            && let Some(a1) = &self.a1
        {
            return a1.canonicalize();
        }
        if n == 2
            && let Some(a2) = &self.a2
        {
            return a2.canonicalize();
        }
        self.a.eval_n_biv(n as i64)
    }

    /// Returns `b_n(p)` as a `BivPoly` of degree `0` in `n`.
    pub fn eval_b_biv(&self, n: usize) -> Result<BivPoly, ParametricVerifyError> {
        if n == 1
            && let Some(b1) = &self.b1
        {
            return b1.canonicalize();
        }
        if n == 2
            && let Some(b2) = &self.b2
        {
            return b2.canonicalize();
        }
        self.b.eval_n_biv(n as i64)
    }

    /// Evaluates `b0(p_val)` in `Q`.
    pub fn eval_b0(&self, p_val: &BigRational) -> BigRational {
        self.b0.eval_np(0, p_val)
    }

    /// Evaluates `a_n(p_val)` in `Q`.
    pub fn eval_a(&self, n: usize, p_val: &BigRational) -> BigRational {
        if n == 1
            && let Some(a1) = &self.a1
        {
            return a1.eval_np(0, p_val);
        }
        if n == 2
            && let Some(a2) = &self.a2
        {
            return a2.eval_np(0, p_val);
        }
        self.a.eval_np(n as i64, p_val)
    }

    /// Evaluates `b_n(p_val)` in `Q`.
    pub fn eval_b(&self, n: usize, p_val: &BigRational) -> BigRational {
        if n == 1
            && let Some(b1) = &self.b1
        {
            return b1.eval_np(0, p_val);
        }
        if n == 2
            && let Some(b2) = &self.b2
        {
            return b2.eval_np(0, p_val);
        }
        self.b.eval_np(n as i64, p_val)
    }

    /// Specializes the parametric PCF to a concrete `Pcf` at `p_val >= p_min`
    /// when no `n = 2` overrides are present.
    pub fn specialize(&self, p_val: &BigRational) -> Option<Pcf> {
        if p_val < &self.p_min || self.a2.is_some() || self.b2.is_some() {
            return None;
        }
        Some(Pcf {
            b0: self.eval_b0(p_val),
            a1: self.a1.as_ref().map(|p| p.eval_np(0, p_val)),
            b1: self.b1.as_ref().map(|p| p.eval_np(0, p_val)),
            a: self.a.eval_p(p_val),
            b: self.b.eval_p(p_val),
        })
    }

    /// Computes the exact rational convergent `P_depth / Q_depth` at `p = p_val`.
    pub fn convergent_at(&self, p_val: &BigRational, depth: usize) -> Option<BigRational> {
        let mut p_prev = BigRational::one();
        let mut p_curr = self.eval_b0(p_val);
        let mut q_prev = BigRational::zero();
        let mut q_curr = BigRational::one();
        for n in 1..=depth {
            let an = self.eval_a(n, p_val);
            let bn = self.eval_b(n, p_val);
            let p_next = &bn * &p_curr + &an * &p_prev;
            let q_next = &bn * &q_curr + &an * &q_prev;
            p_prev = p_curr;
            p_curr = p_next;
            q_prev = q_curr;
            q_curr = q_next;
        }
        if q_curr.is_zero() {
            None
        } else {
            Some(p_curr / q_curr)
        }
    }
}

/// Convergence certificate for a parametric PCF over all real `p >= p_min`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParametricConvergenceCert {
    /// Pringsheim dominance: `b(n, p) > 0`, `b(n, p) - a(n, p) >= 1 + delta`, and
    /// `b(n, p) + a(n, p) >= 1 + delta` for all `n >= n0` and `p >= p_min`, with `delta > 0`.
    WorpitzkyPringsheim { n0: i64, delta: BigRational },
    /// Positive-term Worpitzky contraction: `a(n, p) > 0`, `b(n, p) > 0`, and
    /// `b(n, p) * b(n - 1, p) * (1/4 - eps) - a(n, p) >= 0` for all `n >= n0` and `p >= p_min`,
    /// with `0 < eps < 1/4`.
    PositiveRatioBound { n0: i64, eps: BigRational },
    /// Positive-term Seidel-Stern geometric contraction: `a(n, p) > 0`, `b(n, p) > 0`, and
    /// `b(n, p) * b(n - 1, p) - eps * a(n, p) >= 0` for all `n >= n0` and `p >= p_min`,
    /// with `eps > 0`.
    BauerMuirContraction { n0: i64, eps: BigRational },
}

/// Proof certificate for a parametric PCF identity over all real `p >= p_min`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParametricPcfCert {
    /// Exact parametric Euler continued-fraction-to-series identity with convergence proof.
    EulerDirect {
        c0: BivPoly,
        u: BivPoly,
        v: BivPoly,
        convergence: ParametricConvergenceCert,
    },
    /// Exact parametric Bauer-Muir transformation with polynomial shift `w(n, p)`.
    BauerMuir {
        source: ParametricPcf,
        source_cert: Box<ParametricPcfCert>,
        w: BivPoly,
        convergence: ParametricConvergenceCert,
    },
    /// Exact parametric 2x2 polynomial matrix gauge equivalence.
    MatrixGauge {
        source: ParametricPcf,
        source_cert: Box<ParametricPcfCert>,
        u: [[BivPoly; 2]; 2],
        lambda1: BivPoly,
        lambda2: BivPoly,
        start_n: usize,
        shift: i64,
        boundary_scale: BivPoly,
        convergence: ParametricConvergenceCert,
    },
}

impl ParametricPcfCert {
    /// Returns the convergence certificate attached to the target PCF of this proof.
    pub fn convergence(&self) -> &ParametricConvergenceCert {
        match self {
            Self::EulerDirect { convergence, .. }
            | Self::BauerMuir { convergence, .. }
            | Self::MatrixGauge { convergence, .. } => convergence,
        }
    }
}

type BivMat2 = [[BivPoly; 2]; 2];

fn biv_mat_mul(a: &BivMat2, b: &BivMat2) -> Result<BivMat2, ParametricVerifyError> {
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

fn biv_mat_scale(s: &BivPoly, m: &BivMat2) -> Result<BivMat2, ParametricVerifyError> {
    Ok([
        [s.mul(&m[0][0])?, s.mul(&m[0][1])?],
        [s.mul(&m[1][0])?, s.mul(&m[1][1])?],
    ])
}

fn biv_mat_shift_n(m: &BivMat2, shift: i64) -> Result<BivMat2, ParametricVerifyError> {
    Ok([
        [m[0][0].shift_n(shift)?, m[0][1].shift_n(shift)?],
        [m[1][0].shift_n(shift)?, m[1][1].shift_n(shift)?],
    ])
}

fn biv_mat_eval_n(m: &BivMat2, n: i64) -> Result<BivMat2, ParametricVerifyError> {
    Ok([
        [m[0][0].eval_n_biv(n)?, m[0][1].eval_n_biv(n)?],
        [m[1][0].eval_n_biv(n)?, m[1][1].eval_n_biv(n)?],
    ])
}

fn biv_mat_eq(a: &BivMat2, b: &BivMat2) -> bool {
    a[0][0].sub(&b[0][0]).is_zero()
        && a[0][1].sub(&b[0][1]).is_zero()
        && a[1][0].sub(&b[1][0]).is_zero()
        && a[1][1].sub(&b[1][1]).is_zero()
}

fn biv_eq(a: &BivPoly, b: &BivPoly) -> bool {
    a.sub(b).is_zero()
}

fn pcf_prefix_matrix_biv(
    pcf: &ParametricPcf,
    upto_n: usize,
) -> Result<BivMat2, ParametricVerifyError> {
    let mut acc: BivMat2 = [
        [BivPoly::one(), pcf.b0.canonicalize()?],
        [BivPoly::zero(), BivPoly::one()],
    ];
    for n in 1..=upto_n {
        let step: BivMat2 = [
            [BivPoly::zero(), pcf.eval_a_biv(n)?],
            [BivPoly::one(), pcf.eval_b_biv(n)?],
        ];
        acc = biv_mat_mul(&acc, &step)?;
    }
    Ok(acc)
}

fn check_positive_pair_convergence(
    pcf: &ParametricPcf,
    n0: i64,
    scale_lhs: &BigRational,
    scale_rhs: &BigRational,
    label: &str,
) -> Result<(), ParametricVerifyError> {
    if !(2..=MAX_CONVERGENCE_START).contains(&n0) {
        return Err(ParametricVerifyError::InvalidConvergence(format!(
            "{label}: n0 must be in 2..={MAX_CONVERGENCE_START}"
        )));
    }
    let pair_clear = if pcf.a2.is_some() || pcf.b2.is_some() {
        4
    } else if pcf.a1.is_some() || pcf.b1.is_some() {
        3
    } else {
        2
    };
    let poly_start = n0.max(pair_clear);

    // Check individual override-affected terms inside the tail `n0..poly_start`.
    for k in n0..poly_start {
        let ku = k as usize;
        let ak = pcf.eval_a_biv(ku)?;
        let bk = pcf.eval_b_biv(ku)?;
        let bk_prev = pcf.eval_b_biv(ku - 1)?;
        if !ak.is_positive_from(0, &pcf.p_min)
            || !bk.is_positive_from(0, &pcf.p_min)
            || !bk_prev.is_positive_from(0, &pcf.p_min)
        {
            return Err(ParametricVerifyError::InvalidConvergence(format!(
                "{label}: a_{k}(p), b_{k}(p), and b_{}(p) must be positive for p >= p_min",
                k - 1
            )));
        }
        let margin = bk.mul(&bk_prev)?.scale(scale_lhs).sub(&ak.scale(scale_rhs));
        if !margin.is_nonneg_from(0, &pcf.p_min) {
            return Err(ParametricVerifyError::InvalidConvergence(format!(
                "{label}: ratio inequality failed at n = {k}"
            )));
        }
    }

    // Check polynomial tail `n >= poly_start`.
    if !pcf.a.is_positive_from(poly_start, &pcf.p_min) {
        return Err(ParametricVerifyError::InvalidConvergence(format!(
            "{label}: a(n, p) is not certified positive for n >= {poly_start}, p >= p_min"
        )));
    }
    if !pcf.b.is_positive_from(poly_start - 1, &pcf.p_min) {
        return Err(ParametricVerifyError::InvalidConvergence(format!(
            "{label}: b(n, p) is not certified positive for n >= {}, p >= p_min",
            poly_start - 1
        )));
    }
    let b_prev = pcf.b.shift_n(-1)?;
    let poly_margin = pcf
        .b
        .mul(&b_prev)?
        .scale(scale_lhs)
        .sub(&pcf.a.scale(scale_rhs));
    if !poly_margin.is_nonneg_from(poly_start, &pcf.p_min) {
        return Err(ParametricVerifyError::InvalidConvergence(format!(
            "{label}: ratio inequality failed for n >= {poly_start}, p >= p_min"
        )));
    }

    // Check prefix finiteness so the strictly positive tail `f_{n0} > 0` never hits a zero denominator.
    for k in 2..n0 {
        let ku = k as usize;
        let ak = pcf.eval_a_biv(ku)?;
        let bk = pcf.eval_b_biv(ku)?;
        if !ak.is_positive_from(0, &pcf.p_min) || !bk.is_nonneg_from(0, &pcf.p_min) {
            return Err(ParametricVerifyError::InvalidConvergence(format!(
                "{label}: prefix term n = {k} must have a_{k}(p) > 0 and b_{k}(p) >= 0"
            )));
        }
    }
    let b1 = pcf.eval_b_biv(1)?;
    if !b1.is_nonneg_from(0, &pcf.p_min) {
        return Err(ParametricVerifyError::InvalidConvergence(format!(
            "{label}: b_1(p) must be non-negative for p >= p_min"
        )));
    }
    Ok(())
}

/// Independently verifies a `ParametricConvergenceCert` for `pcf` over all `p >= pcf.p_min`.
pub fn verify_parametric_convergence(
    pcf: &ParametricPcf,
    cert: &ParametricConvergenceCert,
) -> Result<(), ParametricVerifyError> {
    pcf.validate()?;
    match cert {
        ParametricConvergenceCert::WorpitzkyPringsheim { n0, delta } => {
            if !(1..=MAX_CONVERGENCE_START).contains(n0) {
                return Err(ParametricVerifyError::InvalidConvergence(format!(
                    "WorpitzkyPringsheim: n0 must be in 1..={MAX_CONVERGENCE_START}"
                )));
            }
            if !delta.is_positive() {
                return Err(ParametricVerifyError::InvalidConvergence(
                    "WorpitzkyPringsheim: delta must be strictly positive".to_string(),
                ));
            }
            let threshold = BivPoly::constant(BigRational::one() + delta);
            let poly_start = (*n0).max(pcf.override_end());

            // Check override terms inside the tail `n0..poly_start`.
            for k in *n0..poly_start {
                let ku = k as usize;
                let ak = pcf.eval_a_biv(ku)?;
                let bk = pcf.eval_b_biv(ku)?;
                if !bk.is_positive_from(0, &pcf.p_min)
                    || !bk.sub(&ak).sub(&threshold).is_nonneg_from(0, &pcf.p_min)
                    || !bk.add(&ak).sub(&threshold).is_nonneg_from(0, &pcf.p_min)
                {
                    return Err(ParametricVerifyError::InvalidConvergence(format!(
                        "WorpitzkyPringsheim: dominance failed at override n = {k}"
                    )));
                }
            }

            // Check polynomial tail `n >= poly_start`.
            if !pcf.b.is_positive_from(poly_start, &pcf.p_min) {
                return Err(ParametricVerifyError::InvalidConvergence(format!(
                    "WorpitzkyPringsheim: b(n, p) is not certified positive for n >= {poly_start}"
                )));
            }
            if !pcf
                .b
                .sub(&pcf.a)
                .sub(&threshold)
                .is_nonneg_from(poly_start, &pcf.p_min)
                || !pcf
                    .b
                    .add(&pcf.a)
                    .sub(&threshold)
                    .is_nonneg_from(poly_start, &pcf.p_min)
            {
                return Err(ParametricVerifyError::InvalidConvergence(format!(
                    "WorpitzkyPringsheim: b(n, p) - |a(n, p)| >= 1 + delta failed for n >= {poly_start}"
                )));
            }

            // Check prefix finiteness when `n0 > 1` so `|f_k| < 1` propagates down and `b_1 + f_2 != 0`.
            if *n0 > 1 {
                let one = BivPoly::one();
                for k in 2..*n0 {
                    let ku = k as usize;
                    let ak = pcf.eval_a_biv(ku)?;
                    let bk = pcf.eval_b_biv(ku)?;
                    if !bk.is_positive_from(0, &pcf.p_min)
                        || !bk.sub(&ak).sub(&one).is_nonneg_from(0, &pcf.p_min)
                        || !bk.add(&ak).sub(&one).is_nonneg_from(0, &pcf.p_min)
                    {
                        return Err(ParametricVerifyError::InvalidConvergence(format!(
                            "WorpitzkyPringsheim: prefix dominance b_{k} - |a_{k}| >= 1 failed"
                        )));
                    }
                }
                let b1 = pcf.eval_b_biv(1)?;
                let b1_ge_one = b1.sub(&one).is_nonneg_from(0, &pcf.p_min);
                let b1_le_neg_one = b1.neg().sub(&one).is_nonneg_from(0, &pcf.p_min);
                if !b1_ge_one && !b1_le_neg_one {
                    return Err(ParametricVerifyError::InvalidConvergence(
                        "WorpitzkyPringsheim: |b_1(p)| >= 1 required to avoid a pole when n0 > 1"
                            .to_string(),
                    ));
                }
            }
            Ok(())
        }
        ParametricConvergenceCert::PositiveRatioBound { n0, eps } => {
            let quarter = BigRational::new(BigInt::from(1), BigInt::from(4));
            if !eps.is_positive() || eps >= &quarter {
                return Err(ParametricVerifyError::InvalidConvergence(
                    "PositiveRatioBound: eps must satisfy 0 < eps < 1/4".to_string(),
                ));
            }
            let factor = quarter - eps;
            check_positive_pair_convergence(
                pcf,
                *n0,
                &factor,
                &BigRational::one(),
                "PositiveRatioBound",
            )
        }
        ParametricConvergenceCert::BauerMuirContraction { n0, eps } => {
            if !eps.is_positive() {
                return Err(ParametricVerifyError::InvalidConvergence(
                    "BauerMuirContraction: eps must be strictly positive".to_string(),
                ));
            }
            check_positive_pair_convergence(
                pcf,
                *n0,
                &BigRational::one(),
                eps,
                "BauerMuirContraction",
            )
        }
    }
}

fn verify_bauer_muir_limit_preserved(
    source: &ParametricPcf,
    source_conv: &ParametricConvergenceCert,
    w: &BivPoly,
    p_min: &BigRational,
) -> Result<(), ParametricVerifyError> {
    match source_conv {
        ParametricConvergenceCert::WorpitzkyPringsheim { n0, .. } => {
            let one = BivPoly::one();
            let upper = one.sub(w).is_nonneg_from(*n0, p_min);
            let lower = one.add(w).is_nonneg_from(*n0, p_min);
            if upper && lower {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidBauerMuir(
                    "limit preservation requires |w(n, p)| <= 1 on the Pringsheim tail".to_string(),
                ))
            }
        }
        ParametricConvergenceCert::PositiveRatioBound { n0, .. } => {
            if w.is_nonneg_from(*n0, p_min) {
                return Ok(());
            }
            let start = (*n0).max(source.override_end());
            let two_w = w.scale(&rat_from_i64(2));
            let in_disk = source.b.sub(&two_w).is_nonneg_from(start, p_min)
                && source.b.add(&two_w).is_nonneg_from(start, p_min);
            if in_disk {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidBauerMuir(
                    "limit preservation requires w(n, p) >= 0 or |w(n, p)| <= b(n, p)/2 on the tail"
                        .to_string(),
                ))
            }
        }
        ParametricConvergenceCert::BauerMuirContraction { n0, .. } => {
            if w.is_nonneg_from(*n0, p_min) {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidBauerMuir(
                    "limit preservation requires w(n, p) >= 0 on the positive-term tail"
                        .to_string(),
                ))
            }
        }
    }
}

fn verify_gauge_limit_preserved(
    pcf: &ParametricPcf,
    pcf_conv: &ParametricConvergenceCert,
    u: &BivMat2,
    start_n: i64,
) -> Result<(), ParametricVerifyError> {
    // When `U[0][1] == 0`, every convergent matches identically: `C_source(n + shift) == C_target(n)`.
    if u[0][1].is_zero() {
        return Ok(());
    }
    let u01 = &u[0][1];
    let u11 = &u[1][1];
    if !u11.is_nonzero_from(start_n, &pcf.p_min) {
        return Err(ParametricVerifyError::InvalidMatrixGauge(
            "non-diagonal gauge requires U[1][1](n, p) != 0 for n >= start_n".to_string(),
        ));
    }
    let (signed_u01, pos_u11) = if u11.is_positive_from(start_n, &pcf.p_min) {
        (u01.clone(), u11.clone())
    } else {
        (u01.neg(), u11.neg())
    };
    match pcf_conv {
        ParametricConvergenceCert::WorpitzkyPringsheim { n0, .. } => {
            let tail = start_n.max(*n0);
            if pos_u11.sub(&signed_u01).is_nonneg_from(tail, &pcf.p_min)
                && pos_u11.add(&signed_u01).is_nonneg_from(tail, &pcf.p_min)
            {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidMatrixGauge(
                    "non-diagonal gauge requires |U[0][1]| <= |U[1][1]| on the Pringsheim tail"
                        .to_string(),
                ))
            }
        }
        ParametricConvergenceCert::PositiveRatioBound { n0, .. } => {
            let tail = start_n.max(*n0).max(pcf.override_end());
            if signed_u01.is_nonneg_from(tail, &pcf.p_min) {
                return Ok(());
            }
            let rhs = pcf.b.mul(&pos_u11)?;
            let two_u01 = signed_u01.scale(&rat_from_i64(2));
            if rhs.sub(&two_u01).is_nonneg_from(tail, &pcf.p_min)
                && rhs.add(&two_u01).is_nonneg_from(tail, &pcf.p_min)
            {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidMatrixGauge(
                    "non-diagonal gauge failed Worpitzky disk limit-preservation check".to_string(),
                ))
            }
        }
        ParametricConvergenceCert::BauerMuirContraction { n0, .. } => {
            let tail = start_n.max(*n0);
            if signed_u01.is_nonneg_from(tail, &pcf.p_min) {
                Ok(())
            } else {
                Err(ParametricVerifyError::InvalidMatrixGauge(
                    "non-diagonal gauge requires U[0][1]/U[1][1] >= 0 on the positive-term tail"
                        .to_string(),
                ))
            }
        }
    }
}

fn verify_parametric_pcf_inner(
    pcf: &ParametricPcf,
    cert: &ParametricPcfCert,
    depth: usize,
) -> Result<(), ParametricVerifyError> {
    if depth > MAX_CERT_DEPTH {
        return Err(ParametricVerifyError::CertDepthExceeded);
    }
    pcf.validate()?;
    match cert {
        ParametricPcfCert::EulerDirect {
            c0,
            u,
            v,
            convergence,
        } => {
            let c0 = c0.canonicalize()?;
            let u = u.canonicalize()?;
            let v = v.canonicalize()?;
            if !c0.is_independent_of_n() {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "c0 must be independent of n".to_string(),
                ));
            }
            if pcf.a2.is_some() || pcf.b2.is_some() {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "EulerDirect PCF must not specify n = 2 overrides".to_string(),
                ));
            }
            if !biv_eq(&pcf.b0, &c0) {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "b0(p) != c0(p)".to_string(),
                ));
            }
            if !v.is_nonzero_from(1, &pcf.p_min) {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "v(n, p) may vanish for n >= 1, p >= p_min".to_string(),
                ));
            }
            let a1 = pcf.eval_a_biv(1)?;
            let b1 = pcf.eval_b_biv(1)?;
            let u1 = u.eval_n_biv(1)?;
            let v1 = v.eval_n_biv(1)?;
            if !biv_eq(&a1, &u1) || !biv_eq(&b1, &v1) {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "n = 1 terms do not match (u(1, p), v(1, p))".to_string(),
                ));
            }
            let v_prev = v.shift_n(-1)?;
            let expected_a = u.mul(&v_prev)?.neg();
            let expected_b = u.add(&v);
            if !biv_eq(&pcf.a, &expected_a) || !biv_eq(&pcf.b, &expected_b) {
                return Err(ParametricVerifyError::InvalidEulerIdentity(
                    "a(n, p) != -u(n, p)*v(n - 1, p) or b(n, p) != u(n, p) + v(n, p)".to_string(),
                ));
            }
            verify_parametric_convergence(pcf, convergence)?;
            Ok(())
        }
        ParametricPcfCert::BauerMuir {
            source,
            source_cert,
            w,
            convergence,
        } => {
            source.validate()?;
            if source.param != pcf.param {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "source and target must use the same parameter name".to_string(),
                ));
            }
            if source.p_min > pcf.p_min {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "source.p_min must be <= target.p_min".to_string(),
                ));
            }
            if source.a2.is_some() || source.b2.is_some() {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "source PCF must not specify n = 2 overrides".to_string(),
                ));
            }
            verify_parametric_pcf_inner(source, source_cert, depth + 1)?;
            let w = w.canonicalize()?;

            // Check b0' = b0 + w(0, p).
            let w0 = w.eval_n_biv(0)?;
            let w1 = w.eval_n_biv(1)?;
            let expected_b0 = source.b0.add(&w0);
            if !biv_eq(&pcf.b0, &expected_b0) {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "b0'(p) != b0(p) + w(0, p)".to_string(),
                ));
            }

            // General polynomial phi(n, p) = a(n, p) - w(n - 1, p) * (b(n, p) + w(n, p)).
            let w_prev = w.shift_n(-1)?;
            let w_prev2 = w.shift_n(-2)?;
            let b_plus_w = source.b.add(&w);
            let phi = source.a.sub(&w_prev.mul(&b_plus_w)?);
            let phi_prev = phi.shift_n(-1)?;

            let source_has_n1_override = source.a1.is_some() || source.b1.is_some();
            if !source_has_n1_override {
                if pcf.a2.is_some() || pcf.b2.is_some() {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "target must not specify n = 2 overrides when source has no n = 1 overrides"
                            .to_string(),
                    ));
                }
                if !phi.is_nonzero_from(1, &pcf.p_min) {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "phi(n, p) may vanish for n >= 1, p >= p_min".to_string(),
                    ));
                }
                let phi1 = phi.eval_n_biv(1)?;
                let expected_b1 = source.eval_b_biv(1)?.add(&w1);
                if !biv_eq(&pcf.eval_a_biv(1)?, &phi1) || !biv_eq(&pcf.eval_b_biv(1)?, &expected_b1)
                {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "n = 1 terms do not match (phi(1, p), b(1, p) + w(1, p))".to_string(),
                    ));
                }
            } else {
                // Handle n = 1 and n = 2 explicitly when source overrides a_1 or b_1.
                let src_a1 = source.eval_a_biv(1)?;
                let src_b1 = source.eval_b_biv(1)?;
                let phi1 = src_a1.sub(&w0.mul(&src_b1.add(&w1))?);
                if !phi1.is_nonzero_from(0, &pcf.p_min) {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "phi_1(p) may vanish for p >= p_min".to_string(),
                    ));
                }
                if !phi.is_nonzero_from(2, &pcf.p_min) {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "phi(n, p) may vanish for n >= 2, p >= p_min".to_string(),
                    ));
                }
                let expected_b1 = src_b1.add(&w1);
                if !biv_eq(&pcf.eval_a_biv(1)?, &phi1) || !biv_eq(&pcf.eval_b_biv(1)?, &expected_b1)
                {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "n = 1 terms do not match (phi_1(p), b_1(p) + w(1, p))".to_string(),
                    ));
                }
                let phi2 = phi.eval_n_biv(2)?;
                let w2 = w.eval_n_biv(2)?;
                let src_b2 = source.eval_b_biv(2)?;
                let tgt_a2 = pcf.eval_a_biv(2)?;
                let tgt_b2 = pcf.eval_b_biv(2)?;
                let lhs_a2 = tgt_a2.mul(&phi1)?;
                let rhs_a2 = src_a1.mul(&phi2)?;
                let lhs_b2 = tgt_b2.mul(&phi1)?;
                let rhs_b2 = src_b2.add(&w2).mul(&phi1)?.sub(&w0.mul(&phi2)?);
                if !biv_eq(&lhs_a2, &rhs_a2) || !biv_eq(&lhs_b2, &rhs_b2) {
                    return Err(ParametricVerifyError::InvalidBauerMuir(
                        "n = 2 cleared Bauer-Muir recurrence failed".to_string(),
                    ));
                }
            }

            // Cleared bivariate identities for all n >= 2 (or n >= 3 when source has n = 1 override):
            //   a'(n, p) * phi(n - 1, p) == a(n - 1, p) * phi(n, p)
            //   b'(n, p) * phi(n - 1, p) == (b(n, p) + w(n, p)) * phi(n - 1, p) - w(n - 2, p) * phi(n, p)
            let src_a_prev = source.a.shift_n(-1)?;
            let lhs_a = pcf.a.mul(&phi_prev)?;
            let rhs_a = src_a_prev.mul(&phi)?;
            if !biv_eq(&lhs_a, &rhs_a) {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "a'(n, p) * phi(n - 1, p) != a(n - 1, p) * phi(n, p)".to_string(),
                ));
            }
            let lhs_b = pcf.b.mul(&phi_prev)?;
            let rhs_b = b_plus_w.mul(&phi_prev)?.sub(&w_prev2.mul(&phi)?);
            if !biv_eq(&lhs_b, &rhs_b) {
                return Err(ParametricVerifyError::InvalidBauerMuir(
                    "b'(n, p) * phi(n - 1, p) != (b(n, p) + w(n, p)) * phi(n - 1, p) - w(n - 2, p) * phi(n, p)"
                        .to_string(),
                ));
            }

            // Verify convergence of target PCF and limit preservation of modifying sequence w(n, p).
            verify_parametric_convergence(pcf, convergence)?;
            verify_bauer_muir_limit_preserved(source, source_cert.convergence(), &w, &pcf.p_min)?;
            Ok(())
        }
        ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale,
            convergence,
        } => {
            source.validate()?;
            if source.param != pcf.param {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "source and target must use the same parameter name".to_string(),
                ));
            }
            if source.p_min > pcf.p_min {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "source.p_min must be <= target.p_min".to_string(),
                ));
            }
            verify_parametric_pcf_inner(source, source_cert, depth + 1)?;

            if *start_n == 0 || *start_n > 12 || shift.abs() > 6 {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "start_n must be in 1..=12 and |shift| <= 6".to_string(),
                ));
            }
            let start_i = *start_n as i64;
            let start2_i = start_i + *shift;
            if start2_i < 1 {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "start_n + shift must be >= 1".to_string(),
                ));
            }
            if start_i < pcf.override_end() {
                return Err(ParametricVerifyError::InvalidMatrixGauge(format!(
                    "start_n must be >= {} to clear target overrides",
                    pcf.override_end()
                )));
            }
            if start2_i < source.override_end() {
                return Err(ParametricVerifyError::InvalidMatrixGauge(format!(
                    "start_n + shift must be >= {} to clear source overrides",
                    source.override_end()
                )));
            }

            let u_mat: BivMat2 = [
                [u[0][0].canonicalize()?, u[0][1].canonicalize()?],
                [u[1][0].canonicalize()?, u[1][1].canonicalize()?],
            ];
            let lambda1 = lambda1.canonicalize()?;
            let lambda2 = lambda2.canonicalize()?;
            let boundary_scale = boundary_scale.canonicalize()?;
            if !boundary_scale.is_independent_of_n()
                || !boundary_scale.is_nonzero_from(0, &pcf.p_min)
            {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "boundary_scale must depend only on p and be non-zero for p >= p_min"
                        .to_string(),
                ));
            }

            let det_u = u_mat[0][0]
                .mul(&u_mat[1][1])?
                .sub(&u_mat[0][1].mul(&u_mat[1][0])?);
            if !det_u.is_nonzero_from(start_i - 1, &pcf.p_min) {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "det(U(n, p)) may vanish for n >= start_n - 1, p >= p_min".to_string(),
                ));
            }
            if !lambda1.is_nonzero_from(start_i, &pcf.p_min)
                || !lambda2.is_nonzero_from(start_i, &pcf.p_min)
            {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "lambda1(n, p) or lambda2(n, p) may vanish for n >= start_n, p >= p_min"
                        .to_string(),
                ));
            }

            // Check exact bivariate polynomial matrix identity:
            //   lambda1(n, p) * M_target(n, p) * U(n, p) == lambda2(n, p) * U(n - 1, p) * M_source(n + shift, p)
            let m_target: BivMat2 = [
                [BivPoly::zero(), pcf.a.canonicalize()?],
                [BivPoly::one(), pcf.b.canonicalize()?],
            ];
            let m_source: BivMat2 = [
                [BivPoly::zero(), source.a.shift_n(*shift)?],
                [BivPoly::one(), source.b.shift_n(*shift)?],
            ];
            let u_prev = biv_mat_shift_n(&u_mat, -1)?;
            let lhs = biv_mat_scale(&lambda1, &biv_mat_mul(&m_target, &u_mat)?)?;
            let rhs = biv_mat_scale(&lambda2, &biv_mat_mul(&u_prev, &m_source)?)?;
            if !biv_mat_eq(&lhs, &rhs) {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "lambda1(n,p)*M_target(n,p)*U(n,p) != lambda2(n,p)*U(n-1,p)*M_source(n+shift,p)"
                        .to_string(),
                ));
            }

            // Check exact prefix boundary match in Q[p]:
            //   P_target(start_n - 1, p) * U(start_n - 1, p) == boundary_scale(p) * P_source(start_n - 1 + shift, p)
            let p_target = pcf_prefix_matrix_biv(pcf, *start_n - 1)?;
            let p_source = pcf_prefix_matrix_biv(source, (start2_i - 1) as usize)?;
            let u0 = biv_mat_eval_n(&u_mat, start_i - 1)?;
            let b_lhs = biv_mat_mul(&p_target, &u0)?;
            let b_rhs = biv_mat_scale(&boundary_scale, &p_source)?;
            if !biv_mat_eq(&b_lhs, &b_rhs) {
                return Err(ParametricVerifyError::InvalidMatrixGauge(
                    "prefix boundary matrix mismatch".to_string(),
                ));
            }

            verify_parametric_convergence(pcf, convergence)?;
            verify_gauge_limit_preserved(pcf, convergence, &u_mat, start_i)?;
            Ok(())
        }
    }
}

/// Independently verifies a parametric PCF proof certificate over all real `p >= pcf.p_min`.
pub fn verify_parametric_pcf(
    pcf: &ParametricPcf,
    cert: &ParametricPcfCert,
) -> Result<(), ParametricVerifyError> {
    verify_parametric_pcf_inner(pcf, cert, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(num: i64, den: i64) -> BigRational {
        BigRational::new(BigInt::from(num), BigInt::from(den))
    }

    fn must_biv(rows: &[&[i64]]) -> BivPoly {
        match BivPoly::from_i64_grid(rows) {
            Ok(p) => p,
            Err(err) => panic!("invalid test BivPoly: {err}"),
        }
    }

    /// Builds the parametric Euler PCF for `exp(1/p) = 1 + sum_{k=1}^inf 1 / (k! * p^k)`
    /// valid for all real `p >= 1`.
    fn euler_exp_pcf(p_min: BigRational) -> (ParametricPcf, ParametricPcfCert) {
        // c0 = 1, u(n, p) = 1, v(n, p) = n * p
        // a_1 = 1, b_1 = p; for n >= 2: a(n, p) = -(n - 1)*p = p - n*p, b(n, p) = 1 + n*p
        let c0 = must_biv(&[&[1]]);
        let u = must_biv(&[&[1]]);
        let v = must_biv(&[&[], &[0, 1]]);
        let pcf = ParametricPcf {
            param: "p".to_string(),
            p_min,
            b0: must_biv(&[&[1]]),
            a1: Some(must_biv(&[&[1]])),
            b1: Some(must_biv(&[&[0, 1]])),
            a2: None,
            b2: None,
            a: must_biv(&[&[0, 1], &[0, -1]]),
            b: must_biv(&[&[1], &[0, 1]]),
        };
        let cert = ParametricPcfCert::EulerDirect {
            c0,
            u,
            v,
            convergence: ParametricConvergenceCert::WorpitzkyPringsheim {
                n0: 2,
                delta: rat(1, 2),
            },
        };
        (pcf, cert)
    }

    /// Builds the parametric Euler PCF for `p * ln(1 + 1/p) = 1 + sum_{k=1}^inf (-1)^k / ((k+1)*p^k)`
    /// valid for all real `p >= 2`.
    fn euler_p_ln_pcf(p_min: BigRational) -> (ParametricPcf, ParametricPcfCert) {
        // c0 = 1, u(n, p) = -n, v(n, p) = (n + 1)*p
        // a_1 = -1, b_1 = 2*p; for n >= 2: a(n, p) = n^2 * p, b(n, p) = p + (p - 1)*n
        let c0 = must_biv(&[&[1]]);
        let u = must_biv(&[&[], &[-1]]);
        let v = must_biv(&[&[0, 1], &[0, 1]]);
        let pcf = ParametricPcf {
            param: "p".to_string(),
            p_min,
            b0: must_biv(&[&[1]]),
            a1: Some(must_biv(&[&[-1]])),
            b1: Some(must_biv(&[&[0, 2]])),
            a2: None,
            b2: None,
            a: must_biv(&[&[], &[], &[0, 1]]),
            b: must_biv(&[&[0, 1], &[-1, 1]]),
        };
        let cert = ParametricPcfCert::EulerDirect {
            c0,
            u,
            v,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
        };
        (pcf, cert)
    }

    /// Builds the Bauer-Muir accelerated PCF of `p * ln(1 + 1/p)` using `w(n, p) = n`.
    fn bauer_muir_p_ln_pcf(p_min: BigRational) -> (ParametricPcf, ParametricPcfCert) {
        let (source, source_cert) = euler_p_ln_pcf(p_min.clone());
        // With w(n, p) = n:
        //   phi_1(p) = -1, phi(n, p) = p (for n >= 2)
        //   b0' = 1, a1' = -1, b1' = 2*p + 1
        //   for n >= 2: a'(n, p) = (n - 1)^2 * p = p - 2*n*p + n^2*p
        //               b'(n, p) = (n + 1)*p - (n - 2) = (2 + p) + (p - 1)*n
        let target = ParametricPcf {
            param: "p".to_string(),
            p_min,
            b0: must_biv(&[&[1]]),
            a1: Some(must_biv(&[&[-1]])),
            b1: Some(must_biv(&[&[1, 2]])),
            a2: None,
            b2: None,
            a: must_biv(&[&[0, 1], &[0, -2], &[0, 1]]),
            b: must_biv(&[&[2, 1], &[-1, 1]]),
        };
        let cert = ParametricPcfCert::BauerMuir {
            source,
            source_cert: Box::new(source_cert),
            w: must_biv(&[&[], &[1]]),
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
        };
        (target, cert)
    }

    /// Computes exact partial sum `1 + sum_{k=1}^terms 1 / (k! * p^k)` for `exp(1/p)`.
    fn exp_inv_p_series(p_val: &BigRational, terms: usize) -> BigRational {
        let mut sum = BigRational::one();
        let mut term = BigRational::one();
        for k in 1..=terms {
            term /= rat_from_i64(k as i64) * p_val;
            sum += &term;
        }
        sum
    }

    /// Computes exact partial sum `1 + sum_{k=1}^terms (-1)^k / ((k + 1) * p^k)` for `p * ln(1 + 1/p)`.
    fn p_ln_series(p_val: &BigRational, terms: usize) -> BigRational {
        let mut sum = BigRational::one();
        let mut p_pow = BigRational::one();
        for k in 1..=terms {
            p_pow *= p_val;
            let sign = if k % 2 == 1 { -1 } else { 1 };
            sum += rat_from_i64(sign) / (rat_from_i64((k + 1) as i64) * &p_pow);
        }
        sum
    }

    #[test]
    fn verifies_parametric_euler_exp_for_all_p_ge_1() {
        let (pcf, cert) = euler_exp_pcf(rat_from_i64(1));
        assert_eq!(verify_parametric_pcf(&pcf, &cert), Ok(()));

        // Exact rational cross-check: Euler PCF depth k equals exact k-th partial sum of exp(1/p).
        for p_int in [1_i64, 2, 3, 5] {
            let p_val = rat_from_i64(p_int);
            let conv = match pcf.convergent_at(&p_val, 14) {
                Some(v) => v,
                None => panic!("convergent vanished for p = {p_int}"),
            };
            let series = exp_inv_p_series(&p_val, 14);
            assert_eq!(conv, series);
        }
    }

    #[test]
    fn verifies_parametric_euler_atan_with_positive_ratio_bound() {
        // p * arctan(1/p) = 1 + sum_{k=1}^inf (-1)^k / ((2k+1) * p^(2k))
        // u(n, p) = -(2n - 1), v(n, p) = (2n + 1) * p^2
        // a_1 = -1, b_1 = 3*p^2
        // for n >= 2: a(n, p) = (2n - 1)^2 * p^2 = (1 - 4n + 4n^2) * p^2
        //             b(n, p) = (2n + 1)*p^2 - (2n - 1) = (1 + p^2) + (2*p^2 - 2)*n
        let pcf = ParametricPcf {
            param: "p".to_string(),
            p_min: rat_from_i64(3),
            b0: must_biv(&[&[1]]),
            a1: Some(must_biv(&[&[-1]])),
            b1: Some(must_biv(&[&[0, 0, 3]])),
            a2: None,
            b2: None,
            a: must_biv(&[&[0, 0, 1], &[0, 0, -4], &[0, 0, 4]]),
            b: must_biv(&[&[1, 0, 1], &[-2, 0, 2]]),
        };
        let cert = ParametricPcfCert::EulerDirect {
            c0: must_biv(&[&[1]]),
            u: must_biv(&[&[1], &[-2]]),
            v: must_biv(&[&[0, 0, 1], &[0, 0, 2]]),
            convergence: ParametricConvergenceCert::PositiveRatioBound {
                n0: 2,
                eps: rat(1, 20),
            },
        };
        assert_eq!(verify_parametric_pcf(&pcf, &cert), Ok(()));
    }

    #[test]
    fn verifies_parametric_bauer_muir_acceleration_and_numerical_agreement() {
        let (target, cert) = bauer_muir_p_ln_pcf(rat_from_i64(2));
        assert_eq!(verify_parametric_pcf(&target, &cert), Ok(()));

        // Check high-accuracy exact rational agreement at p = 2, 3, 5 AND faster convergence than source.
        let (source, _) = euler_p_ln_pcf(rat_from_i64(2));
        let tol = rat(1, 1_000_000_000_000);
        for p_int in [2_i64, 3, 5] {
            let p_val = rat_from_i64(p_int);
            let ref_val = p_ln_series(&p_val, 80);
            let bm_val = match target.convergent_at(&p_val, 40) {
                Some(v) => v,
                None => panic!("Bauer-Muir convergent vanished at p = {p_int}"),
            };
            let src_val = match source.convergent_at(&p_val, 40) {
                Some(v) => v,
                None => panic!("source convergent vanished at p = {p_int}"),
            };
            let bm_err = (&bm_val - &ref_val).abs();
            let src_err = (&src_val - &ref_val).abs();
            assert!(bm_err < tol, "p={p_int}: bm_err={bm_err} >= tol");
            assert!(src_err < tol, "p={p_int}: src_err={src_err} >= tol");

            // At depth 10, Bauer-Muir (w = n) must strictly beat the unaccelerated Euler PCF.
            let bm_10 = match target.convergent_at(&p_val, 10) {
                Some(v) => v,
                None => panic!("Bauer-Muir depth-10 convergent vanished"),
            };
            let src_10 = match source.convergent_at(&p_val, 10) {
                Some(v) => v,
                None => panic!("source depth-10 convergent vanished"),
            };
            assert!((&bm_10 - &ref_val).abs() < (&src_10 - &ref_val).abs());
        }
    }

    #[test]
    fn verifies_parametric_bauer_muir_with_n2_override_on_exp() {
        // Apply Bauer-Muir with w(n, p) = -1 to Euler PCF of exp(1/p) for p >= 2:
        //   phi_1(p) = 1 - (-1)*(p - 1) = p, phi(n, p) = p for n >= 2
        //   b0' = 0, a1' = p, b1' = p - 1, a2' = 1, b2' = 2p + 1
        //   for n >= 3: a'(n, p) = -(n - 2)*p, b'(n, p) = n*p + 1
        let (source, source_cert) = euler_exp_pcf(rat_from_i64(2));
        let target = ParametricPcf {
            param: "p".to_string(),
            p_min: rat_from_i64(2),
            b0: BivPoly::zero(),
            a1: Some(must_biv(&[&[0, 1]])),
            b1: Some(must_biv(&[&[-1, 1]])),
            a2: Some(must_biv(&[&[1]])),
            b2: Some(must_biv(&[&[1, 2]])),
            a: must_biv(&[&[0, 2], &[0, -1]]),
            b: must_biv(&[&[1], &[0, 1]]),
        };
        let cert = ParametricPcfCert::BauerMuir {
            source,
            source_cert: Box::new(source_cert),
            w: must_biv(&[&[-1]]),
            convergence: ParametricConvergenceCert::WorpitzkyPringsheim {
                n0: 2,
                delta: rat(1, 2),
            },
        };
        assert_eq!(verify_parametric_pcf(&target, &cert), Ok(()));

        // Numerical cross-check at p = 2, 3, 5 against exp(1/p) series.
        let tol = rat(1, 1_000_000_000_000);
        for p_int in [2_i64, 3, 5] {
            let p_val = rat_from_i64(p_int);
            let conv = match target.convergent_at(&p_val, 16) {
                Some(v) => v,
                None => panic!("convergent vanished at p = {p_int}"),
            };
            let ref_val = exp_inv_p_series(&p_val, 24);
            assert!((&conv - &ref_val).abs() < tol);
        }
    }

    #[test]
    fn verifies_parametric_matrix_gauge_equivalence() {
        // Equivalence transform scaling `source` (p * ln(1 + 1/p)) by c(n, p) = n + p:
        //   b0' = 1, a1' = -(1 + p), b1' = 2*p*(1 + p)
        //   a'(n, p) = (n + p)*(n - 1 + p) * a(n, p)
        //   b'(n, p) = (n + p) * b(n, p)
        // Gauge: U(n, p) = [[n + p, 0], [0, 1]], lambda1 = 1, lambda2 = n + p,
        //        start_n = 2, shift = 0, boundary_scale = 1 + p.
        let (source, source_cert) = euler_p_ln_pcf(rat_from_i64(2));
        let c = must_biv(&[&[0, 1], &[1]]); // n + p
        let c_prev = match c.shift_n(-1) {
            Ok(p) => p,
            Err(err) => panic!("shift failed: {err}"),
        };
        let c1 = match c.eval_n_biv(1) {
            Ok(p) => p,
            Err(err) => panic!("eval_n failed: {err}"),
        };
        let scaled_a1 = match c1.mul(&must_biv(&[&[-1]])) {
            Ok(p) => p,
            Err(err) => panic!("mul failed: {err}"),
        };
        let scaled_b1 = match c1.mul(&must_biv(&[&[0, 2]])) {
            Ok(p) => p,
            Err(err) => panic!("mul failed: {err}"),
        };
        let scaled_a = match c.mul(&c_prev).and_then(|cc| cc.mul(&source.a)) {
            Ok(p) => p,
            Err(err) => panic!("mul failed: {err}"),
        };
        let scaled_b = match c.mul(&source.b) {
            Ok(p) => p,
            Err(err) => panic!("mul failed: {err}"),
        };
        let target = ParametricPcf {
            param: "p".to_string(),
            p_min: rat_from_i64(2),
            b0: must_biv(&[&[1]]),
            a1: Some(scaled_a1),
            b1: Some(scaled_b1),
            a2: None,
            b2: None,
            a: scaled_a,
            b: scaled_b,
        };
        let cert = ParametricPcfCert::MatrixGauge {
            source: source.clone(),
            source_cert: Box::new(source_cert),
            u: [
                [c.clone(), BivPoly::zero()],
                [BivPoly::zero(), BivPoly::one()],
            ],
            lambda1: BivPoly::one(),
            lambda2: c,
            start_n: 2,
            shift: 0,
            boundary_scale: c1,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
        };
        assert_eq!(verify_parametric_pcf(&target, &cert), Ok(()));

        // Exact convergent equality holds at every depth for diagonal gauge transforms.
        for p_int in [2_i64, 3, 5] {
            let p_val = rat_from_i64(p_int);
            assert_eq!(
                target.convergent_at(&p_val, 10),
                source.convergent_at(&p_val, 10)
            );
        }
    }

    #[test]
    fn rejects_mutated_b_polynomial() {
        let (mut pcf, cert) = euler_exp_pcf(rat_from_i64(2));
        pcf.b = pcf.b.add(&BivPoly::one());
        assert!(matches!(
            verify_parametric_pcf(&pcf, &cert),
            Err(ParametricVerifyError::InvalidEulerIdentity(_))
        ));

        let (mut bm_pcf, bm_cert) = bauer_muir_p_ln_pcf(rat_from_i64(2));
        bm_pcf.b = bm_pcf.b.add(&BivPoly::one());
        assert!(matches!(
            verify_parametric_pcf(&bm_pcf, &bm_cert),
            Err(ParametricVerifyError::InvalidBauerMuir(_))
        ));
    }

    #[test]
    fn rejects_zero_or_vanishing_phi_in_bauer_muir() {
        // Choose w(n, p) so phi(n, p) vanishes identically or on the domain:
        // For p_ln_pcf with p_min = 0, phi(n, p) = p vanishes at p = 0!
        let (source, source_cert) = euler_p_ln_pcf(rat_from_i64(2));
        let (mut target, _) = bauer_muir_p_ln_pcf(rat_from_i64(2));
        // Mutate source and target to claim p_min = 0 (where phi(n, 0) = 0).
        let mut src_zero = source;
        src_zero.p_min = rat_from_i64(0);
        target.p_min = rat_from_i64(0);
        let cert = ParametricPcfCert::BauerMuir {
            source: src_zero,
            source_cert: Box::new(source_cert),
            w: must_biv(&[&[], &[1]]),
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 2),
            },
        };
        assert!(verify_parametric_pcf(&target, &cert).is_err());

        // Also test direct vanishing phi_1(p) when w(0, p) makes phi_1 == 0 on a valid source:
        // For euler_exp_pcf (p >= 1): a_1 = 1, b_1 = p. Pick w = 0? No, phi_1 = 1.
        // Pick w = -p on a constant-ish case: for source a_1 = 1, b_1 = p, pick w(n, p) = 1:
        // phi_1 = 1 - 1*(p + 1) = -p (nonzero for p >= 1), pick w(n, p) = p - 1 -> at n=1, phi_1 = 1 - (p-1)*(2p-1) vanishes at p = 1!
        let (exp_src, exp_cert) = euler_exp_pcf(rat_from_i64(1));
        let bad_bm = ParametricPcfCert::BauerMuir {
            source: exp_src.clone(),
            source_cert: Box::new(exp_cert),
            w: must_biv(&[&[-1, 1]]),
            convergence: ParametricConvergenceCert::WorpitzkyPringsheim {
                n0: 2,
                delta: rat(1, 2),
            },
        };
        assert!(matches!(
            verify_parametric_pcf(&exp_src, &bad_bm),
            Err(ParametricVerifyError::InvalidBauerMuir(_))
        ));
    }

    #[test]
    fn rejects_invalid_convergence_certificates_and_divergent_prefix() {
        // 1. Non-positive delta in WorpitzkyPringsheim.
        let (pcf, _) = euler_exp_pcf(rat_from_i64(2));
        let bad_delta = ParametricConvergenceCert::WorpitzkyPringsheim {
            n0: 2,
            delta: rat_from_i64(0),
        };
        assert!(matches!(
            verify_parametric_convergence(&pcf, &bad_delta),
            Err(ParametricVerifyError::InvalidConvergence(_))
        ));

        // 2. eps >= 1/4 in PositiveRatioBound.
        let bad_eps = ParametricConvergenceCert::PositiveRatioBound {
            n0: 2,
            eps: rat(1, 4),
        };
        assert!(matches!(
            verify_parametric_convergence(&pcf, &bad_eps),
            Err(ParametricVerifyError::InvalidConvergence(_))
        ));

        // 3. Divergent Euler series counterexample: u = 10, v = 1/2 gives sum 20^k = inf.
        //    Its tail a(n) = -5, b(n) = 21/2 satisfies b - |a| >= 2, but b_1 = 1/2 < 1 hits a pole!
        let div_pcf = ParametricPcf {
            param: "p".to_string(),
            p_min: rat_from_i64(1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_i64(10)),
            b1: Some(BivPoly::constant(rat(1, 2))),
            a2: None,
            b2: None,
            a: BivPoly::from_i64(-5),
            b: BivPoly::constant(rat(21, 2)),
        };
        let div_cert = ParametricPcfCert::EulerDirect {
            c0: BivPoly::zero(),
            u: BivPoly::from_i64(10),
            v: BivPoly::constant(rat(1, 2)),
            convergence: ParametricConvergenceCert::WorpitzkyPringsheim {
                n0: 2,
                delta: rat_from_i64(1),
            },
        };
        assert!(matches!(
            verify_parametric_pcf(&div_pcf, &div_cert),
            Err(ParametricVerifyError::InvalidConvergence(_))
        ));
    }

    #[test]
    fn rejects_wrong_parameter_bound_p_min() {
        // At p_min = 0, v(n, p) = n*p vanishes at p = 0, so Euler identity fails.
        let (pcf_zero_min, cert_zero_min) = euler_exp_pcf(rat_from_i64(0));
        assert!(matches!(
            verify_parametric_pcf(&pcf_zero_min, &cert_zero_min),
            Err(ParametricVerifyError::InvalidEulerIdentity(_))
        ));

        // At p_min = 1/4, v(n, p) > 0, but Pringsheim dominance b + a - (1 + 1/2) = p - 1/2 fails.
        let (pcf_small_min, cert_small_min) = euler_exp_pcf(rat(1, 4));
        assert!(matches!(
            verify_parametric_pcf(&pcf_small_min, &cert_small_min),
            Err(ParametricVerifyError::InvalidConvergence(_))
        ));

        // For BauerMuir, target cannot claim a wider domain (smaller p_min) than source.
        let (mut target, cert) = bauer_muir_p_ln_pcf(rat_from_i64(2));
        target.p_min = rat_from_i64(1);
        assert!(matches!(
            verify_parametric_pcf(&target, &cert),
            Err(ParametricVerifyError::InvalidBauerMuir(_))
        ));
    }

    #[test]
    fn biv_poly_operations_and_degree_cap() {
        // P(n, p) = (n - 2) * (p - 3) + 1 = 7 - 2*p - 3*n + n*p
        let p = must_biv(&[&[7, -2], &[-3, 1]]);
        assert!(p.is_positive_from(2, &rat_from_i64(3)));
        assert!(p.is_nonneg_from(2, &rat_from_i64(3)));
        assert!(p.is_nonzero_from(2, &rat_from_i64(3)));
        assert!(!p.is_positive_from(1, &rat_from_i64(3)));
        assert_eq!(p.eval_p(&rat_from_i64(3)), UniPoly::from_i64(&[1]));
        assert_eq!(p.eval_n(2), UniPoly::from_i64(&[1]));

        // Exceeding MAX_BIV_DEGREE must return DegreeExceeded.
        let n = BivPoly::var_n();
        let mut pow = BivPoly::one();
        for _ in 0..MAX_BIV_DEGREE {
            pow = match pow.mul(&n) {
                Ok(v) => v,
                Err(err) => panic!("unexpected degree failure within cap: {err}"),
            };
        }
        assert_eq!(pow.deg_n(), MAX_BIV_DEGREE);
        assert_eq!(pow.mul(&n), Err(ParametricVerifyError::DegreeExceeded));

        // Specialization works for p >= p_min and rejects p < p_min.
        let (exp_pcf, _) = euler_exp_pcf(rat_from_i64(2));
        assert!(exp_pcf.specialize(&rat_from_i64(1)).is_none());
        let Some(concrete) = exp_pcf.specialize(&rat_from_i64(3)) else {
            panic!("expected specialization at p = 3");
        };
        assert_eq!(concrete.b0, rat_from_i64(1));
        assert_eq!(concrete.eval_a(1), rat_from_i64(1));
        assert_eq!(concrete.eval_b(1), rat_from_i64(3));
        assert_eq!(concrete.eval_a(2), rat_from_i64(-3));
        assert_eq!(concrete.eval_b(2), rat_from_i64(7));
    }
}
