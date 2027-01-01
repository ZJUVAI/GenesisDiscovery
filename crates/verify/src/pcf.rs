//! Minimal pure-Rust L0 verifier for Polynomial Continued Fractions (PCFs) and constants.
//! Zero C dependencies, zero floating-point trust: every proof is checked by exact
//! univariate polynomial identities in `Q[n]`, and every disproof is checked by exact
//! `BigRational` convergent enclosures for positive-term PCFs.

pub mod cmf_pcf;
pub mod equality;
pub mod irrationality;
pub mod parametric;
pub mod tail;

pub use cmf_pcf::{
    AnchorLimitProof, BlockReduction3, CmfCocycleSpec, CmfPcfVerifyError, CmfTrajectoryCoboundary,
    CmfTrajectoryPcfCert, CmfTrajectoryReport, CoboundaryParametricPcfCert,
    CoboundaryParametricReport, ParametricRateCert, RaySpec, TrajectoryLimitProof,
    verify_cmf_trajectory_pcf, verify_coboundary_parametric_pcf,
};
pub use irrationality::{
    ErrorDecayCert, IntegralityCert, IrrationalityMeasureSpec, IrrationalityReport,
    IrrationalityVerifyError, PcfIrrationalityCert, verify_pcf_irrationality,
};

use expr::{Expr, Interval, Poly, PolyLimits};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;
use thiserror::Error;

const MAX_PCF_DEGREE: usize = 16;
const MAX_PCF_DISPROOF_DEPTH: usize = 512;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum PcfVerifyError {
    #[error("polynomial degree exceeds limit {MAX_PCF_DEGREE}")]
    DegreeExceeded,
    #[error("constant quadratic proof failed: {0}")]
    InvalidConstantQuadratic(String),
    #[error("Euler series identity failed: {0}")]
    InvalidEulerIdentity(String),
    #[error("matrix gauge identity failed: {0}")]
    InvalidMatrixGauge(String),
    #[error("Mobius determinant is zero")]
    DegenerateMobius,
    #[error("CMF cocycle identity failed: {0}")]
    InvalidCmfCocycle(String),
    #[error("disproof enclosure failed: {0}")]
    InvalidDisproof(String),
}

/// Exact univariate polynomial in `n` over `Q`, stored lowest-degree first (`c_0 + c_1 n + ...`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct UniPoly {
    pub coeffs: Vec<BigRational>,
}

impl UniPoly {
    pub fn zero() -> Self {
        Self { coeffs: vec![] }
    }

    pub fn one() -> Self {
        Self {
            coeffs: vec![BigRational::one()],
        }
    }

    pub fn constant(c: BigRational) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self { coeffs: vec![c] }
        }
    }

    pub fn from_coeffs(mut coeffs: Vec<BigRational>) -> Self {
        while coeffs.last().is_some_and(Zero::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn from_i64(coeffs: &[i64]) -> Self {
        Self::from_coeffs(
            coeffs
                .iter()
                .map(|&c| BigRational::from_integer(BigInt::from(c)))
                .collect(),
        )
    }

    fn trimmed_coeffs(&self) -> &[BigRational] {
        let mut end = self.coeffs.len();
        while end > 0 && self.coeffs[end - 1].is_zero() {
            end -= 1;
        }
        &self.coeffs[..end]
    }

    pub fn is_zero(&self) -> bool {
        self.trimmed_coeffs().is_empty()
    }

    pub fn degree(&self) -> usize {
        self.trimmed_coeffs().len().saturating_sub(1)
    }

    pub fn as_constant(&self) -> Option<BigRational> {
        let coeffs = self.trimmed_coeffs();
        if coeffs.is_empty() {
            Some(BigRational::zero())
        } else if coeffs.len() == 1 {
            Some(coeffs[0].clone())
        } else {
            None
        }
    }

    pub fn eval(&self, x: &BigRational) -> BigRational {
        let mut acc = BigRational::zero();
        for c in self.trimmed_coeffs().iter().rev() {
            acc = acc * x + c;
        }
        acc
    }

    pub fn eval_i64(&self, n: i64) -> BigRational {
        self.eval(&BigRational::from_integer(BigInt::from(n)))
    }

    pub fn neg(&self) -> Self {
        Self::from_coeffs(self.coeffs.iter().map(|c| -c).collect())
    }

    pub fn scale(&self, s: &BigRational) -> Self {
        if s.is_zero() {
            return Self::zero();
        }
        Self::from_coeffs(self.coeffs.iter().map(|c| c * s).collect())
    }

    pub fn add(&self, other: &Self) -> Self {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut out = vec![BigRational::zero(); len];
        for (i, c) in self.coeffs.iter().enumerate() {
            out[i] += c;
        }
        for (i, c) in other.coeffs.iter().enumerate() {
            out[i] += c;
        }
        Self::from_coeffs(out)
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Result<Self, PcfVerifyError> {
        let a_coeffs = self.trimmed_coeffs();
        let b_coeffs = other.trimmed_coeffs();
        if a_coeffs.is_empty() || b_coeffs.is_empty() {
            return Ok(Self::zero());
        }
        let deg = (a_coeffs.len() - 1) + (b_coeffs.len() - 1);
        if deg > MAX_PCF_DEGREE {
            return Err(PcfVerifyError::DegreeExceeded);
        }
        let mut out = vec![BigRational::zero(); deg + 1];
        for (i, a) in a_coeffs.iter().enumerate() {
            for (j, b) in b_coeffs.iter().enumerate() {
                out[i + j] += a * b;
            }
        }
        Ok(Self::from_coeffs(out))
    }

    /// Exact polynomial composition `p(n + shift)`.
    pub fn shift(&self, shift: i64) -> Result<Self, PcfVerifyError> {
        let coeffs = self.trimmed_coeffs();
        if coeffs.is_empty() {
            return Ok(Self::zero());
        }
        if shift == 0 {
            return Ok(Self::from_coeffs(coeffs.to_vec()));
        }
        let linear = Self::from_i64(&[shift, 1]);
        let mut acc = Self::zero();
        for c in coeffs.iter().rev() {
            acc = acc.mul(&linear)?.add(&Self::constant(c.clone()));
        }
        Ok(acc)
    }

    /// Exact sufficient check that `p(n) > 0` for all integers `n >= start_n` (`start_n >= 1`).
    /// Shifts `q(m) = p(m + start_n)` so `m >= 0`; if all coefficients of `q` are `>= 0`
    /// and `q(0) > 0`, then `p(n) > 0` for EVERY integer `n >= start_n`!
    pub fn is_positive_from(&self, start_n: i64) -> bool {
        let Ok(shifted) = self.shift(start_n) else {
            return false;
        };
        if shifted.is_zero() || !shifted.eval_i64(0).is_positive() {
            return false;
        }
        shifted.coeffs.iter().all(|c| !c.is_negative())
    }

    /// Exact sufficient check that `p(n) != 0` for all integers `n >= start_n`.
    pub fn is_nonzero_from(&self, start_n: i64) -> bool {
        self.is_positive_from(start_n) || self.neg().is_positive_from(start_n)
    }

    /// Exact sufficient check that `p(n) >= 0` for all integers `n >= start_n`.
    pub fn is_nonneg_from(&self, start_n: i64) -> bool {
        let Ok(shifted) = self.shift(start_n) else {
            return false;
        };
        shifted.coeffs.iter().all(|c| !c.is_negative())
    }

    /// Returns `true` if every coefficient of `self` is an integer (`self in Z[n]`).
    pub fn is_integer_poly(&self) -> bool {
        self.trimmed_coeffs().iter().all(BigRational::is_integer)
    }

    /// Exact Euclidean polynomial division in `Q[n]`, returning `Some((quotient, remainder))`
    /// such that `self == divisor * quotient + remainder` and `deg(remainder) < deg(divisor)`
    /// (or `remainder == 0`). Returns `None` if `divisor == 0`.
    pub fn div_rem(&self, divisor: &Self) -> Option<(Self, Self)> {
        let d_coeffs = divisor.trimmed_coeffs();
        let d_lead = d_coeffs.last()?;
        if d_lead.is_zero() {
            return None;
        }
        let mut rem = self.trimmed_coeffs().to_vec();
        let d_deg = d_coeffs.len() - 1;
        if rem.len() <= d_deg {
            return Some((Self::zero(), Self::from_coeffs(rem)));
        }
        let q_len = rem.len() - d_deg;
        let mut quot = vec![BigRational::zero(); q_len];
        for shift in (0..q_len).rev() {
            let lead_idx = shift + d_deg;
            if lead_idx >= rem.len() {
                continue;
            }
            let c = rem[lead_idx].clone();
            if c.is_zero() {
                continue;
            }
            let factor = &c / d_lead;
            quot[shift] = factor.clone();
            for (j, dc) in d_coeffs.iter().enumerate() {
                rem[shift + j] -= &factor * dc;
            }
        }
        Some((Self::from_coeffs(quot), Self::from_coeffs(rem)))
    }
}

impl fmt::Display for UniPoly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut first = true;
        for (deg, c) in self.coeffs.iter().enumerate() {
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
            match deg {
                0 => write!(f, "{abs_c}")?,
                1 => {
                    if abs_c.is_one() {
                        write!(f, "n")?;
                    } else {
                        write!(f, "{abs_c}*n")?;
                    }
                }
                d => {
                    if abs_c.is_one() {
                        write!(f, "n^{d}")?;
                    } else {
                        write!(f, "{abs_c}*n^{d}")?;
                    }
                }
            }
            first = false;
        }
        Ok(())
    }
}

/// Polynomial Continued Fraction:
/// `x = b0 + a_1 / (b_1 + a_2 / (b_2 + ...))`
/// where `a_n = a(n)` and `b_n = b(n)` (with optional `a1`, `b1` overrides for `n = 1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Pcf {
    pub b0: BigRational,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub a1: Option<BigRational>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b1: Option<BigRational>,
    pub a: UniPoly,
    pub b: UniPoly,
}

impl Pcf {
    pub fn eval_a(&self, n: usize) -> BigRational {
        if n == 1
            && let Some(a1) = &self.a1
        {
            return a1.clone();
        }
        self.a.eval_i64(n as i64)
    }

    pub fn eval_b(&self, n: usize) -> BigRational {
        if n == 1
            && let Some(b1) = &self.b1
        {
            return b1.clone();
        }
        self.b.eval_i64(n as i64)
    }

    /// Exact sufficient check that `a_n > 0` and `b_n > 0` for all `n >= 1`.
    pub fn is_all_positive(&self) -> bool {
        let start = if self.a1.is_some() || self.b1.is_some() {
            if !self.eval_a(1).is_positive() || !self.eval_b(1).is_positive() {
                return false;
            }
            2
        } else {
            1
        };
        self.a.is_positive_from(start) && self.b.is_positive_from(start)
    }

    /// Exact convergent pair `(c_{depth-1}, c_{depth})` in `Q` (for `depth >= 2`).
    pub fn adjacent_convergents(&self, depth: usize) -> Option<(BigRational, BigRational)> {
        if depth < 2 {
            return None;
        }
        let mut p_prev = BigRational::one();
        let mut p_curr = self.b0.clone();
        let mut q_prev = BigRational::zero();
        let mut q_curr = BigRational::one();
        for n in 1..=depth {
            let an = self.eval_a(n);
            let bn = self.eval_b(n);
            let p_next = &bn * &p_curr + &an * &p_prev;
            let q_next = &bn * &q_curr + &an * &q_prev;
            p_prev = p_curr;
            p_curr = p_next;
            q_prev = q_curr;
            q_curr = q_next;
        }
        if q_prev.is_zero() || q_curr.is_zero() {
            return None;
        }
        Some((p_prev / q_prev, p_curr / q_curr))
    }

    /// Rigorous exact rational interval `[lo, hi]` enclosing the limit of a positive-term PCF.
    pub fn positive_enclosure(&self, depth: usize) -> Option<Interval> {
        if !self.is_all_positive() {
            return None;
        }
        let (c1, c2) = self.adjacent_convergents(depth)?;
        if c1 <= c2 {
            Interval::new(c1, c2).ok()
        } else {
            Interval::new(c2, c1).ok()
        }
    }
}

/// Formal PCF theorem / equivalence goal.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PcfGoal {
    /// `pcf = target` (where `target` is an exact constant `Expr`, e.g. `(1 + sqrt(5))/2`).
    EqualsExpr { pcf: Pcf, target: Expr },
    /// `pcf = c0 + sum_{k=1}^inf prod_{j=1}^k (u(j) / v(j))` (exact partial-sum identity).
    EqualsEulerSeries {
        pcf: Pcf,
        c0: BigRational,
        u: UniPoly,
        v: UniPoly,
    },
    /// Möbius relation: `pcf1 = (alpha * pcf2 + beta) / (gamma * pcf2 + delta)`.
    MobiusEquiv {
        pcf1: Pcf,
        pcf2: Pcf,
        alpha: BigRational,
        beta: BigRational,
        gamma: BigRational,
        delta: BigRational,
    },
    /// Conservative Matrix Field (CMF) cocycle identity in `Q[x, y]^{2x2}`:
    /// `M_x(x, y) * M_y(x + 1, y) == M_y(x, y) * M_x(x, y + 1)` with non-zero determinants.
    CmfCocycle {
        mx: [[Expr; 2]; 2],
        my: [[Expr; 2]; 2],
    },
    /// 3x3 Conservative Matrix Field (CMF) cocycle identity in `Q[x, y]^{3x3}`
    /// (for Apéry / 3F2-style higher-rank recurrences):
    /// `M_x(x, y) * M_y(x + 1, y) == M_y(x, y) * M_x(x, y + 1)` with non-zero determinants.
    CmfCocycle3 {
        mx: [[Expr; 3]; 3],
        my: [[Expr; 3]; 3],
    },
}

/// Minimal L0 PCF symbolic proof certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PcfProofCert {
    /// Constant positive PCF `a(n) = A > 0, b(n) = B > 0` => `x = b0 + (-B + sqrt(B^2 + 4A))/2`.
    ConstantQuadratic,
    /// Exact Euler continued fraction ↔ hypergeometric series identity.
    EulerDirect,
    /// Exact 2x2 polynomial matrix gauge equivalence (with optional index shift `shift`):
    /// `lambda1(n) * M1(n) * U(n) == lambda2(n) * U(n-1) * M2(n + shift)` for `n >= start_n`,
    /// with `det(U(n)) != 0`, `lambda1(n) != 0`, `lambda2(n) != 0`, and exact boundary match.
    MatrixGauge {
        u: [[UniPoly; 2]; 2],
        lambda1: UniPoly,
        lambda2: UniPoly,
        start_n: usize,
        #[serde(default)]
        shift: i64,
        boundary_scale: BigRational,
    },
    /// Prove `EqualsEulerSeries` by combining a `MatrixGauge` equivalence to an intermediate Euler PCF.
    EulerViaGauge {
        intermediate: Pcf,
        gauge: Box<PcfProofCert>,
    },
    /// Exact bivariate polynomial verification of a Conservative Matrix Field cocycle identity.
    CmfExact,
    /// Exact 3x3 bivariate polynomial verification of a Conservative Matrix Field cocycle identity.
    CmfExact3,
}

fn default_pcf_prec() -> u32 {
    128
}

/// Rigorous exact rational-enclosure disproof certificate for positive-term PCFs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PcfDisproofCert {
    pub depth: usize,
    #[serde(default = "default_pcf_prec")]
    pub precision_bits: u32,
}

pub(crate) type PolyMat2 = [[UniPoly; 2]; 2];
pub(crate) type RatMat2 = [[BigRational; 2]; 2];

pub(crate) fn poly_mat_mul(a: &PolyMat2, b: &PolyMat2) -> Result<PolyMat2, PcfVerifyError> {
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

pub(crate) fn poly_mat_scale(s: &UniPoly, m: &PolyMat2) -> Result<PolyMat2, PcfVerifyError> {
    Ok([
        [s.mul(&m[0][0])?, s.mul(&m[0][1])?],
        [s.mul(&m[1][0])?, s.mul(&m[1][1])?],
    ])
}

pub(crate) fn poly_mat_shift(m: &PolyMat2, shift: i64) -> Result<PolyMat2, PcfVerifyError> {
    Ok([
        [m[0][0].shift(shift)?, m[0][1].shift(shift)?],
        [m[1][0].shift(shift)?, m[1][1].shift(shift)?],
    ])
}

pub(crate) fn poly_mat_eval(m: &PolyMat2, n: i64) -> RatMat2 {
    [
        [m[0][0].eval_i64(n), m[0][1].eval_i64(n)],
        [m[1][0].eval_i64(n), m[1][1].eval_i64(n)],
    ]
}

pub(crate) fn rat_mat_mul(a: &RatMat2, b: &RatMat2) -> RatMat2 {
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

pub(crate) fn rat_mat_scale(s: &BigRational, m: &RatMat2) -> RatMat2 {
    [[s * &m[0][0], s * &m[0][1]], [s * &m[1][0], s * &m[1][1]]]
}

pub(crate) fn pcf_prefix_matrix(pcf: &Pcf, upto_n: usize) -> RatMat2 {
    let mut acc: RatMat2 = [
        [BigRational::one(), pcf.b0.clone()],
        [BigRational::zero(), BigRational::one()],
    ];
    for n in 1..=upto_n {
        let step: RatMat2 = [
            [BigRational::zero(), pcf.eval_a(n)],
            [BigRational::one(), pcf.eval_b(n)],
        ];
        acc = rat_mat_mul(&acc, &step);
    }
    acc
}

fn verify_euler_direct(
    pcf: &Pcf,
    c0: &BigRational,
    u: &UniPoly,
    v: &UniPoly,
) -> Result<(), PcfVerifyError> {
    if &pcf.b0 != c0 {
        return Err(PcfVerifyError::InvalidEulerIdentity("b0 != c0".to_string()));
    }
    if !v.is_nonzero_from(1) {
        return Err(PcfVerifyError::InvalidEulerIdentity(
            "v(n) may vanish for n >= 1".to_string(),
        ));
    }
    if pcf.eval_a(1) != u.eval_i64(1) || pcf.eval_b(1) != v.eval_i64(1) {
        return Err(PcfVerifyError::InvalidEulerIdentity(
            "n=1 terms do not match (u(1), v(1))".to_string(),
        ));
    }
    let v_prev = v.shift(-1)?;
    let expected_a = u.mul(&v_prev)?.neg();
    let expected_b = v.add(u);
    if pcf.a != expected_a || pcf.b != expected_b {
        return Err(PcfVerifyError::InvalidEulerIdentity(
            "a(n) != -u(n)*v(n-1) or b(n) != v(n)+u(n)".to_string(),
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_matrix_gauge(
    pcf1: &Pcf,
    pcf2: &Pcf,
    alpha: &BigRational,
    beta: &BigRational,
    gamma: &BigRational,
    delta: &BigRational,
    u: &PolyMat2,
    lambda1: &UniPoly,
    lambda2: &UniPoly,
    start_n: usize,
    shift: i64,
    boundary_scale: &BigRational,
) -> Result<(), PcfVerifyError> {
    let mob_det = alpha * delta - beta * gamma;
    if mob_det.is_zero() {
        return Err(PcfVerifyError::DegenerateMobius);
    }
    if start_n == 0 || start_n > 12 || shift.unsigned_abs() > 6 {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "start_n must be in 1..=12 and |shift| <= 6".to_string(),
        ));
    }
    let start_i = start_n as i64;
    let start2_i = start_i + shift;
    if start2_i < 1 {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "start_n + shift must be >= 1".to_string(),
        ));
    }
    if boundary_scale.is_zero() {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "boundary_scale must be non-zero".to_string(),
        ));
    }
    if (pcf1.a1.is_some() || pcf1.b1.is_some()) && start_n < 2 {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "start_n must be >= 2 when pcf1 has a1/b1 overrides".to_string(),
        ));
    }
    if (pcf2.a1.is_some() || pcf2.b1.is_some()) && start2_i < 2 {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "start_n + shift must be >= 2 when pcf2 has a1/b1 overrides".to_string(),
        ));
    }
    // Require `det(U(n)) != 0` for all `n >= start_n - 1` and `lambda1(n), lambda2(n) != 0` for `n >= start_n`,
    // covering diagonal polynomial equivalence transforms, Bauer-Muir transforms, shifts, and Mobius maps.
    let det_u = u[0][0].mul(&u[1][1])?.sub(&u[0][1].mul(&u[1][0])?);
    if !det_u.is_nonzero_from(start_i - 1) {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "det(U(n)) may vanish for n >= start_n - 1".to_string(),
        ));
    }
    if !lambda1.is_nonzero_from(start_i) || !lambda2.is_nonzero_from(start_i) {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "lambda1(n) or lambda2(n) may vanish for n >= start_n".to_string(),
        ));
    }

    // Check exact polynomial matrix identity: `lambda1(n) * M1(n) * U(n) == lambda2(n) * U(n-1) * M2(n + shift)`.
    let m1: PolyMat2 = [
        [UniPoly::zero(), pcf1.a.clone()],
        [UniPoly::one(), pcf1.b.clone()],
    ];
    let m2: PolyMat2 = [
        [UniPoly::zero(), pcf2.a.shift(shift)?],
        [UniPoly::one(), pcf2.b.shift(shift)?],
    ];
    let u_prev = poly_mat_shift(u, -1)?;
    let lhs = poly_mat_scale(lambda1, &poly_mat_mul(&m1, u)?)?;
    let rhs = poly_mat_scale(lambda2, &poly_mat_mul(&u_prev, &m2)?)?;
    if lhs != rhs {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "lambda1(n)*M1(n)*U(n) != lambda2(n)*U(n-1)*M2(n+shift)".to_string(),
        ));
    }

    // Check exact boundary match: `P1(start_n - 1) * U(start_n - 1) == boundary_scale * H * P2(start_n - 1 + shift)`.
    let p1 = pcf_prefix_matrix(pcf1, start_n - 1);
    let p2 = pcf_prefix_matrix(pcf2, (start2_i - 1) as usize);
    let u0 = poly_mat_eval(u, start_i - 1);
    let h: RatMat2 = [
        [alpha.clone(), beta.clone()],
        [gamma.clone(), delta.clone()],
    ];
    let b_lhs = rat_mat_mul(&p1, &u0);
    let b_rhs = rat_mat_scale(boundary_scale, &rat_mat_mul(&h, &p2));
    if b_lhs != b_rhs {
        return Err(PcfVerifyError::InvalidMatrixGauge(
            "boundary matrix mismatch".to_string(),
        ));
    }
    Ok(())
}

fn eval_cmf_cocycle_polys(
    mx: &[[Expr; 2]; 2],
    my: &[[Expr; 2]; 2],
) -> Result<(bool, bool), PcfVerifyError> {
    let limits = PolyLimits::default();
    let mut sub_x = BTreeMap::new();
    sub_x.insert("x".to_string(), Expr::mk_add(Expr::var("x"), Expr::int(1)));
    let mut sub_y = BTreeMap::new();
    sub_y.insert("y".to_string(), Expr::mk_add(Expr::var("y"), Expr::int(1)));

    let parse_mat = |m: &[[Expr; 2]; 2],
                     sub: Option<&BTreeMap<String, Expr>>|
     -> Result<[[Poly; 2]; 2], PcfVerifyError> {
        let conv = |e: &Expr| -> Result<Poly, PcfVerifyError> {
            let e2 = match sub {
                Some(s) => e.substitute(s),
                None => e.clone(),
            };
            Poly::from_expr(&e2, limits)
                .map_err(|err| PcfVerifyError::InvalidCmfCocycle(err.to_string()))
        };
        Ok([
            [conv(&m[0][0])?, conv(&m[0][1])?],
            [conv(&m[1][0])?, conv(&m[1][1])?],
        ])
    };

    let pmx = parse_mat(mx, None)?;
    let pmy = parse_mat(my, None)?;
    let pmy_x1 = parse_mat(my, Some(&sub_x))?;
    let pmx_y1 = parse_mat(mx, Some(&sub_y))?;

    let det_x = pmx[0][0]
        .mul(&pmx[1][1], limits)
        .and_then(|a| {
            pmx[0][1]
                .mul(&pmx[1][0], limits)
                .and_then(|b| a.sub(&b, limits))
        })
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
    let det_y = pmy[0][0]
        .mul(&pmy[1][1], limits)
        .and_then(|a| {
            pmy[0][1]
                .mul(&pmy[1][0], limits)
                .and_then(|b| a.sub(&b, limits))
        })
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
    let non_degenerate = !det_x.is_zero() && !det_y.is_zero();

    let mat_mul =
        |a: &[[Poly; 2]; 2], b: &[[Poly; 2]; 2]| -> Result<[[Poly; 2]; 2], PcfVerifyError> {
            let cell = |i: usize, j: usize| -> Result<Poly, PcfVerifyError> {
                let p1 = a[i][0]
                    .mul(&b[0][j], limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
                let p2 = a[i][1]
                    .mul(&b[1][j], limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
                p1.add(&p2, limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))
            };
            Ok([[cell(0, 0)?, cell(0, 1)?], [cell(1, 0)?, cell(1, 1)?]])
        };

    let lhs = mat_mul(&pmx, &pmy_x1)?;
    let rhs = mat_mul(&pmy, &pmx_y1)?;
    Ok((lhs == rhs, non_degenerate))
}

/// Exact evaluation of an algebraic expression in a single quadratic field `Q(sqrt(d))`.
/// Returns `Some((a, b, d))` representing `a + b * sqrt(d)` with `d > 0`.
fn eval_quadratic_field(
    expr: &Expr,
    radicand: &mut Option<BigRational>,
) -> Option<(BigRational, BigRational)> {
    match expr {
        Expr::Num(c) => Some((c.clone(), BigRational::zero())),
        Expr::Var(_) => None,
        Expr::Neg(x) => {
            let (a, b) = eval_quadratic_field(x, radicand)?;
            Some((-a, -b))
        }
        Expr::Add(x, y) => {
            let (a1, b1) = eval_quadratic_field(x, radicand)?;
            let (a2, b2) = eval_quadratic_field(y, radicand)?;
            Some((a1 + a2, b1 + b2))
        }
        Expr::Sub(x, y) => {
            let (a1, b1) = eval_quadratic_field(x, radicand)?;
            let (a2, b2) = eval_quadratic_field(y, radicand)?;
            Some((a1 - a2, b1 - b2))
        }
        Expr::Mul(x, y) => {
            let (a1, b1) = eval_quadratic_field(x, radicand)?;
            let (a2, b2) = eval_quadratic_field(y, radicand)?;
            let d = radicand.clone().unwrap_or_else(BigRational::zero);
            Some((&a1 * &a2 + &b1 * &b2 * &d, &a1 * &b2 + &b1 * &a2))
        }
        Expr::Div(x, y) => {
            let (a1, b1) = eval_quadratic_field(x, radicand)?;
            let (a2, b2) = eval_quadratic_field(y, radicand)?;
            let d = radicand.clone().unwrap_or_else(BigRational::zero);
            let norm = &a2 * &a2 - &b2 * &b2 * &d;
            if norm.is_zero() {
                return None;
            }
            Some((
                (&a1 * &a2 - &b1 * &b2 * &d) / &norm,
                (&b1 * &a2 - &a1 * &b2) / &norm,
            ))
        }
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            let r = args[0].eval_rational(&BTreeMap::new()).ok()?;
            if !r.is_positive() {
                return None;
            }
            match radicand {
                None => {
                    *radicand = Some(r);
                    Some((BigRational::zero(), BigRational::one()))
                }
                Some(existing) if existing == &r => Some((BigRational::zero(), BigRational::one())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Independently verify a symbolic PCF proof certificate.
pub fn verify_pcf_proof(goal: &PcfGoal, cert: &PcfProofCert) -> Result<(), PcfVerifyError> {
    match (goal, cert) {
        (PcfGoal::EqualsExpr { pcf, target }, PcfProofCert::ConstantQuadratic) => {
            if pcf.a1.is_some() || pcf.b1.is_some() {
                return Err(PcfVerifyError::InvalidConstantQuadratic(
                    "ConstantQuadratic does not allow a1/b1 overrides".to_string(),
                ));
            }
            let (Some(a_c), Some(b_c)) = (pcf.a.as_constant(), pcf.b.as_constant()) else {
                return Err(PcfVerifyError::InvalidConstantQuadratic(
                    "a(n) and b(n) must be constants".to_string(),
                ));
            };
            if !a_c.is_positive() || !b_c.is_positive() {
                return Err(PcfVerifyError::InvalidConstantQuadratic(
                    "a and b must be strictly positive".to_string(),
                ));
            }
            // 100% exact symbolic verification in Q(sqrt(d)):
            // `t = target - b0` must be strictly positive and satisfy `t^2 + b_c*t - a_c == 0` exactly!
            let mut rad: Option<BigRational> = None;
            let (ta, tb) = eval_quadratic_field(target, &mut rad).ok_or_else(|| {
                PcfVerifyError::InvalidConstantQuadratic(
                    "target is not a single-radical quadratic constant".to_string(),
                )
            })?;
            let d = rad.unwrap_or_else(BigRational::zero);
            let t0 = ta - &pcf.b0;
            // t^2 + b_c * t - a_c = (t0^2 + tb^2*d + b_c*t0 - a_c) + (2*t0*tb + b_c*tb)*sqrt(d)
            let resid_rat = &t0 * &t0 + &tb * &tb * &d + &b_c * &t0 - &a_c;
            let resid_rad = BigRational::from_integer(BigInt::from(2)) * &t0 * &tb + &b_c * &tb;
            if !resid_rat.is_zero() || !resid_rad.is_zero() {
                return Err(PcfVerifyError::InvalidConstantQuadratic(
                    "target does not satisfy t^2 + b*t - a = 0 identically".to_string(),
                ));
            }
            // Verify `t > 0` using exact interval arithmetic so we select the unique positive root.
            let t_iv = target
                .eval_interval(&BTreeMap::new(), 128)
                .map_err(|e| PcfVerifyError::InvalidConstantQuadratic(e.to_string()))?
                .sub(&Interval::point(pcf.b0.clone()));
            if !t_iv.is_strictly_pos() {
                return Err(PcfVerifyError::InvalidConstantQuadratic(
                    "target - b0 is not strictly positive".to_string(),
                ));
            }
            Ok(())
        }
        (PcfGoal::EqualsEulerSeries { pcf, c0, u, v }, PcfProofCert::EulerDirect) => {
            verify_euler_direct(pcf, c0, u, v)
        }
        (
            PcfGoal::EqualsEulerSeries { pcf, c0, u, v },
            PcfProofCert::EulerViaGauge {
                intermediate,
                gauge,
            },
        ) => {
            verify_euler_direct(intermediate, c0, u, v)?;
            let eq_goal = PcfGoal::MobiusEquiv {
                pcf1: pcf.clone(),
                pcf2: intermediate.clone(),
                alpha: BigRational::one(),
                beta: BigRational::zero(),
                gamma: BigRational::zero(),
                delta: BigRational::one(),
            };
            verify_pcf_proof(&eq_goal, gauge)
        }
        (
            PcfGoal::MobiusEquiv {
                pcf1,
                pcf2,
                alpha,
                beta,
                gamma,
                delta,
            },
            PcfProofCert::MatrixGauge {
                u,
                lambda1,
                lambda2,
                start_n,
                shift,
                boundary_scale,
            },
        ) => verify_matrix_gauge(
            pcf1,
            pcf2,
            alpha,
            beta,
            gamma,
            delta,
            u,
            lambda1,
            lambda2,
            *start_n,
            *shift,
            boundary_scale,
        ),
        (PcfGoal::CmfCocycle { mx, my }, PcfProofCert::CmfExact) => {
            let (eq, non_deg) = eval_cmf_cocycle_polys(mx, my)?;
            if !non_deg {
                return Err(PcfVerifyError::InvalidCmfCocycle(
                    "degenerate CMF matrix (det == 0)".to_string(),
                ));
            }
            if !eq {
                return Err(PcfVerifyError::InvalidCmfCocycle(
                    "Mx(x,y)*My(x+1,y) != My(x,y)*Mx(x,y+1)".to_string(),
                ));
            }
            Ok(())
        }
        (PcfGoal::CmfCocycle3 { mx, my }, PcfProofCert::CmfExact3) => {
            let (eq, non_deg) = eval_cmf_cocycle3_polys(mx, my)?;
            if !non_deg {
                return Err(PcfVerifyError::InvalidCmfCocycle(
                    "degenerate 3x3 CMF matrix (det == 0)".to_string(),
                ));
            }
            if !eq {
                return Err(PcfVerifyError::InvalidCmfCocycle(
                    "3x3 Mx(x,y)*My(x+1,y) != My(x,y)*Mx(x,y+1)".to_string(),
                ));
            }
            Ok(())
        }
        _ => Err(PcfVerifyError::InvalidMatrixGauge(
            "certificate kind does not match PCF goal".to_string(),
        )),
    }
}

/// Independently verify a rigorous positive-term convergent-enclosure disproof.
pub fn verify_pcf_disproof(goal: &PcfGoal, cert: &PcfDisproofCert) -> Result<(), PcfVerifyError> {
    if cert.depth < 2 || cert.depth > MAX_PCF_DISPROOF_DEPTH {
        return Err(PcfVerifyError::InvalidDisproof(
            "depth out of allowed range 2..=512".to_string(),
        ));
    }
    match goal {
        PcfGoal::EqualsExpr { pcf, target } => {
            let pcf_iv = pcf.positive_enclosure(cert.depth).ok_or_else(|| {
                PcfVerifyError::InvalidDisproof("PCF is not strictly positive-term".to_string())
            })?;
            let target_iv = target
                .eval_interval(&BTreeMap::new(), cert.precision_bits.clamp(64, 512))
                .map_err(|e| PcfVerifyError::InvalidDisproof(e.to_string()))?;
            let diff = pcf_iv.sub(&target_iv);
            if diff.is_strictly_pos() || diff.is_strictly_neg() {
                Ok(())
            } else {
                Err(PcfVerifyError::InvalidDisproof(
                    "enclosures overlap; inequality not proved".to_string(),
                ))
            }
        }
        PcfGoal::MobiusEquiv {
            pcf1,
            pcf2,
            alpha,
            beta,
            gamma,
            delta,
        } => {
            let iv1 = pcf1.positive_enclosure(cert.depth).ok_or_else(|| {
                PcfVerifyError::InvalidDisproof("pcf1 is not strictly positive-term".to_string())
            })?;
            let iv2 = pcf2.positive_enclosure(cert.depth).ok_or_else(|| {
                PcfVerifyError::InvalidDisproof("pcf2 is not strictly positive-term".to_string())
            })?;
            let num = iv2
                .mul(&Interval::point(alpha.clone()))
                .add(&Interval::point(beta.clone()));
            let den = iv2
                .mul(&Interval::point(gamma.clone()))
                .add(&Interval::point(delta.clone()));
            let rhs = num
                .div(&den)
                .map_err(|e| PcfVerifyError::InvalidDisproof(e.to_string()))?;
            let diff = iv1.sub(&rhs);
            if diff.is_strictly_pos() || diff.is_strictly_neg() {
                Ok(())
            } else {
                Err(PcfVerifyError::InvalidDisproof(
                    "enclosures overlap; disproof failed".to_string(),
                ))
            }
        }
        PcfGoal::EqualsEulerSeries { pcf, c0, u, v } => {
            // For positive-term PCF vs alternating/positive Euler series: compare exact convergent
            // enclosure of `pcf` against exact partial sum enclosure if `u(n)/v(n)` is alternating or check via Euler PCF!
            let euler_pcf = Pcf {
                b0: c0.clone(),
                a1: Some(u.eval_i64(1)),
                b1: Some(v.eval_i64(1)),
                a: u.mul(&v.shift(-1)?)?.neg(),
                b: v.add(u),
            };
            let iv1 = pcf.positive_enclosure(cert.depth).ok_or_else(|| {
                PcfVerifyError::InvalidDisproof("pcf is not strictly positive-term".to_string())
            })?;
            let iv2 = euler_pcf.positive_enclosure(cert.depth).ok_or_else(|| {
                PcfVerifyError::InvalidDisproof(
                    "Euler series PCF is not strictly positive-term".to_string(),
                )
            })?;
            let diff = iv1.sub(&iv2);
            if diff.is_strictly_pos() || diff.is_strictly_neg() {
                Ok(())
            } else {
                Err(PcfVerifyError::InvalidDisproof(
                    "enclosures overlap; disproof failed".to_string(),
                ))
            }
        }
        PcfGoal::CmfCocycle { mx, my } => {
            let (eq, _) = eval_cmf_cocycle_polys(mx, my)?;
            if !eq {
                Ok(())
            } else {
                Err(PcfVerifyError::InvalidDisproof(
                    "CMF cocycle holds identically; cannot disprove".to_string(),
                ))
            }
        }
        PcfGoal::CmfCocycle3 { mx, my } => {
            let (eq, _) = eval_cmf_cocycle3_polys(mx, my)?;
            if !eq {
                Ok(())
            } else {
                Err(PcfVerifyError::InvalidDisproof(
                    "3x3 CMF cocycle holds identically; cannot disprove".to_string(),
                ))
            }
        }
    }
}

fn poly_det3(m: &[[Poly; 3]; 3], limits: PolyLimits) -> Result<Poly, PcfVerifyError> {
    let minor = |r1: usize, r2: usize, c1: usize, c2: usize| -> Result<Poly, PcfVerifyError> {
        let p1 = m[r1][c1]
            .mul(&m[r2][c2], limits)
            .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
        let p2 = m[r1][c2]
            .mul(&m[r2][c1], limits)
            .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
        p1.sub(&p2, limits)
            .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))
    };
    let t0 = m[0][0]
        .mul(&minor(1, 2, 1, 2)?, limits)
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
    let t1 = m[0][1]
        .mul(&minor(1, 2, 0, 2)?, limits)
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
    let t2 = m[0][2]
        .mul(&minor(1, 2, 0, 1)?, limits)
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
    t0.sub(&t1, limits)
        .and_then(|d| d.add(&t2, limits))
        .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))
}

fn eval_cmf_cocycle3_polys(
    mx: &[[Expr; 3]; 3],
    my: &[[Expr; 3]; 3],
) -> Result<(bool, bool), PcfVerifyError> {
    let limits = PolyLimits::default();
    let mut sub_x = BTreeMap::new();
    sub_x.insert(
        "x".to_string(),
        Expr::mk_add(Expr::Var("x".to_string()), Expr::int(1)),
    );
    let mut sub_y = BTreeMap::new();
    sub_y.insert(
        "y".to_string(),
        Expr::mk_add(Expr::Var("y".to_string()), Expr::int(1)),
    );

    let parse_mat =
        |m: &[[Expr; 3]; 3],
         sub: Option<&BTreeMap<String, Expr>>|
         -> Result<[[Poly; 3]; 3], PcfVerifyError> {
            let mut rows: Vec<[Poly; 3]> = Vec::with_capacity(3);
            for row in m {
                let mut cols: Vec<Poly> = Vec::with_capacity(3);
                for cell in row {
                    let e = match sub {
                        Some(s) => cell.substitute(s),
                        None => cell.clone(),
                    };
                    let p = Poly::from_expr(&e, limits)
                        .map_err(|err| PcfVerifyError::InvalidCmfCocycle(err.to_string()))?;
                    cols.push(p);
                }
                rows.push(cols.try_into().map_err(|_| {
                    PcfVerifyError::InvalidCmfCocycle("invalid 3x3 row".to_string())
                })?);
            }
            rows.try_into()
                .map_err(|_| PcfVerifyError::InvalidCmfCocycle("invalid 3x3 matrix".to_string()))
        };

    let mx_p = parse_mat(mx, None)?;
    let my_p = parse_mat(my, None)?;
    let my_sx = parse_mat(my, Some(&sub_x))?;
    let mx_sy = parse_mat(mx, Some(&sub_y))?;

    let det_x = poly_det3(&mx_p, limits)?;
    let det_y = poly_det3(&my_p, limits)?;
    let non_deg = !det_x.is_zero() && !det_y.is_zero();

    let mut equal = true;
    for i in 0..3 {
        for j in 0..3 {
            let mut lhs = Poly::zero();
            let mut rhs = Poly::zero();
            for k in 0..3 {
                let l_term = mx_p[i][k]
                    .mul(&my_sx[k][j], limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
                let r_term = my_p[i][k]
                    .mul(&mx_sy[k][j], limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
                lhs = lhs
                    .add(&l_term, limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
                rhs = rhs
                    .add(&r_term, limits)
                    .map_err(|e| PcfVerifyError::InvalidCmfCocycle(e.to_string()))?;
            }
            if lhs != rhs {
                equal = false;
                break;
            }
        }
        if !equal {
            break;
        }
    }
    Ok((equal, non_deg))
}
