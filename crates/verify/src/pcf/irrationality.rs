//! Pure-Rust verifier for PCF irrationality proofs and effective irrationality exponent bounds.
//!
//! Zero C dependencies and zero floating-point arithmetic in acceptance:
//! - `IntegralityCert::PolyDivisibility` verifies exact polynomial divisibility
//!   `g(n) | b(n)` and `g(n) * g(n - 1) | a(n)` in `Z[n]`, exact normalized continuant
//!   tail convergence, and exact rational error/growth bounds, certifying `EvidenceLevel::Proved`.
//! - `IntegralityCert::AperyLcmCleared` verifies Apéry-style LCM-cleared recurrences
//!   (such as `ln(2)`, `zeta(2)`, `zeta(3)`) via exact polynomial divisibility `g(n - 1) | a(n)`,
//!   exact `BigInt` LCM-cleared integrality up to `check_depth`, Hanson's `d_n <= 3^n` bound
//!   (`lcm_base >= 3`), exact `TailBound` convergence, and exact all-`n` polynomial error/growth
//!   bounds, returning `EvidenceLevel::Checked` to separate finite-depth LCM integrality checks
//!   from all-`n` polynomial divisibility proofs.
//! - Effective irrationality exponent upper bounds `mu(x) <= 1 + p/q` are certified purely in
//!   exact `BigRational` arithmetic via the log-free power inequality `C_Q^q * C_err^p < 1`.

use super::tail::{self, TailBound};
use super::{Pcf, PcfVerifyError, UniPoly};
use crate::model::EvidenceLevel;
use expr::Interval;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use thiserror::Error;

const MAX_IRR_START_N0: usize = 32;
const MAX_LCM_POWER: u32 = 6;
const MIN_LCM_CHECK_DEPTH: usize = 12;
const MAX_LCM_CHECK_DEPTH: usize = 256;
const MAX_MEASURE_EXPONENT: u32 = 256;
const MAX_NORM_TAIL_DEPTH: u32 = 4096;

/// Errors returned when verifying a PCF irrationality certificate.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum IrrationalityVerifyError {
    #[error("PCF polynomial error: {0}")]
    Pcf(#[from] PcfVerifyError),
    #[error("invalid PCF pole or index range: {0}")]
    InvalidDomainOrPole(String),
    #[error("polynomial divisibility or integrality check failed: {0}")]
    InvalidIntegrality(String),
    #[error("tail bound or error decay bound failed: {0}")]
    InvalidErrorBound(String),
    #[error("growth rate or irrationality measure bound failed: {0}")]
    InvalidMeasureBound(String),
}

/// Integrality normalization proof for PCF continuants `(P_n, Q_n)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IntegralityCert {
    /// Exact all-`n` polynomial divisibility: `g(n) > 0` for `n >= n0 - 1`,
    /// `b(n) = g(n) * b_hat(n)` and `a(n) = g(n) * g(n - 1) * a_hat(n)` with
    /// `a_hat, b_hat in Z[n]`. Certifies `EvidenceLevel::Proved`.
    PolyDivisibility { g: UniPoly },
    /// Apéry-style LCM-cleared normalization: `g(n) > 0` for `n >= n0 - 1`,
    /// `g(n - 1) | a(n)` in `Z[n]`, `lcm_base >= 3` (Hanson bound `lcm(1..n) <= 3^n`),
    /// and exact `BigInt` check that `prefix_denom * d_n^lcm_power * (P_n / G_n)` and
    /// `prefix_denom * d_n^lcm_power * (Q_n / G_n)` are integers for all `n in n0..=check_depth`.
    /// Returns `EvidenceLevel::Checked` because LCM integrality is verified up to `check_depth`.
    AperyLcmCleared {
        g: UniPoly,
        lcm_power: u32,
        lcm_base: BigRational,
        prefix_denom: BigInt,
        check_depth: usize,
    },
}

/// Exact error-decay certificate proving `|Q_n_norm * x - P_n_norm| <= K * C_err^n` with `C_err < 1`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ErrorDecayCert {
    /// Uses `TailBound` continuant lower bound `L(n)`:
    /// verifies `C_err * g_factor(n) * L(n + 1) >= L_lcm * |a_eff(n + 1)|` for all `n >= start`.
    TailBoundDecay {
        tail_bound: TailBound,
        c_err: BigRational,
    },
    /// Uses the exact error tail identity `Q_n * x - P_n = -t_n * (Q_{n-1} * x - P_{n-1})`
    /// where `t_n = a_{n+1} / x_{n+1}`, plus `tail_bound` for convergence and denominator safety:
    /// verifies downward induction `sign * x_n >= tail_lower(n) > 0` and
    /// `C_err * g_factor(n) * tail_lower(n + 1) >= L_lcm * |a_eff(n + 1)|` for all `n >= start`.
    TailContraction {
        tail_bound: TailBound,
        tail_lower: UniPoly,
        start: i64,
        c_err: BigRational,
    },
}

/// Optional effective irrationality exponent upper bound `mu(x) <= 1 + p/q`.
///
/// Verified purely in exact `BigRational` arithmetic by certifying:
/// 1. `|Q_n_norm| <= K_Q * C_Q^n` for all `n >= start`,
/// 2. `C_Q^q * C_err^p < 1` (equivalent to `1 - ln(C_Q) / ln(C_err) < 1 + p/q`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrrationalityMeasureSpec {
    pub c_q: BigRational,
    pub p: u32,
    pub q: u32,
}

/// Pure-Rust certificate proving irrationality (and optional effective irrationality measure)
/// of the limit `x` of `pcf`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PcfIrrationalityCert {
    pub pcf: Pcf,
    pub n0: usize,
    pub integrality: IntegralityCert,
    pub error_decay: ErrorDecayCert,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub measure: Option<IrrationalityMeasureSpec>,
}

/// Verified summary returned by `verify_pcf_irrationality`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrrationalityReport {
    pub evidence: EvidenceLevel,
    pub enclosure: Interval,
    pub c_err: BigRational,
    /// Certified irrationality exponent upper bound (strictly `Some(...)` only for `EvidenceLevel::Proved`).
    pub certified_mu_upper: Option<BigRational>,
    /// Finite-depth checked irrationality exponent upper bound (only `Some(...)` for `EvidenceLevel::Checked`).
    pub checked_mu_upper: Option<BigRational>,
}

fn rat_from_i64(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn bigint_gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    a = a.abs();
    b = b.abs();
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn bigint_lcm(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::zero();
    }
    let g = bigint_gcd(a.clone(), b.clone());
    (a / g).abs() * b.abs()
}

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

fn check_pcf_pole_safety(pcf: &Pcf, n0: usize) -> Result<(), IrrationalityVerifyError> {
    if n0 == 0 || n0 > MAX_IRR_START_N0 {
        return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
            "n0 must be in 1..={MAX_IRR_START_N0}"
        )));
    }
    if (pcf.a1.is_some() || pcf.b1.is_some()) && n0 < 2 {
        return Err(IrrationalityVerifyError::InvalidDomainOrPole(
            "n0 must be >= 2 when pcf has a1/b1 overrides".to_string(),
        ));
    }
    for k in 1..n0 {
        if pcf.eval_a(k).is_zero() {
            return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
                "a_{k} == 0 creates a terminating PCF pole"
            )));
        }
    }
    if !pcf.a.is_nonzero_from(n0 as i64) {
        return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
            "a(n) may vanish for n >= {n0}"
        )));
    }
    Ok(())
}

/// Exact `TailBound` verification and interval enclosure for a normalized integer recurrence
/// starting from exact integer continuants `(p_prev, q_prev)` at `n0 - 2` and `(p_curr, q_curr)`
/// at `n0 - 1`, using `a_hat(n), b_hat(n) in Z[n]` for all `n >= n0`.
#[allow(clippy::too_many_arguments)]
fn enclose_normalized_integer_recurrence(
    a_hat: &UniPoly,
    b_hat: &UniPoly,
    n0: usize,
    p_init_prev: &BigInt,
    q_init_prev: &BigInt,
    p_init_curr: &BigInt,
    q_init_curr: &BigInt,
    tb: &TailBound,
) -> Result<Interval, IrrationalityVerifyError> {
    if !matches!(tb.sign, -1 | 1) {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "TailBound sign must be 1 or -1".to_string(),
        ));
    }
    let min_start = (n0.max(2)) as u32;
    if tb.start < min_start || tb.start > 512 {
        return Err(IrrationalityVerifyError::InvalidErrorBound(format!(
            "TailBound start must be in {min_start}..=512"
        )));
    }
    if tb.depth < tb.start || tb.depth > MAX_NORM_TAIL_DEPTH {
        return Err(IrrationalityVerifyError::InvalidErrorBound(format!(
            "TailBound depth must be in {}..={MAX_NORM_TAIL_DEPTH}",
            tb.start
        )));
    }
    if !tb.rho.is_positive() || tb.rho >= BigRational::one() {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "TailBound rho must satisfy 0 < rho < 1".to_string(),
        ));
    }

    let k = i64::from(tb.start);
    let l = &tb.lower;
    let prev = l.shift(-1)?;
    let residual = b_hat.scale(&rat_from_i64(i64::from(tb.sign))).sub(l);
    if !l.is_positive_from(k)
        || !residual.is_positive_from(k + 1)
        || !residual.mul(&prev)?.add(a_hat).is_positive_from(k + 1)
    {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "normalized TailBound ratio induction failed".to_string(),
        ));
    }
    let bound = l.mul(&prev)?.scale(&tb.rho);
    if !bound.add(a_hat).is_positive_from(k + 1) || !bound.sub(a_hat).is_positive_from(k + 1) {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "normalized TailBound geometric contraction failed".to_string(),
        ));
    }

    let mut u = p_init_prev.clone();
    let mut x = p_init_curr.clone();
    let mut v = q_init_prev.clone();
    let mut y = q_init_curr.clone();
    if n0 > 1 && y.is_zero() {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "normalized initial denominator Q_{n0-1} is zero".to_string(),
        ));
    }
    for n in n0..=(tb.depth as usize) {
        let an = a_hat.eval_i64(n as i64).to_integer();
        let bn = b_hat.eval_i64(n as i64).to_integer();
        let next_x = &x * &bn + &u * &an;
        let next_y = &y * &bn + &v * &an;
        u = x;
        x = next_x;
        v = y;
        y = next_y;
        if y.is_zero() {
            return Err(IrrationalityVerifyError::InvalidErrorBound(format!(
                "normalized denominator Q_{n} vanished"
            )));
        }
        if n == tb.start as usize {
            if v.is_zero() {
                return Err(IrrationalityVerifyError::InvalidErrorBound(
                    "normalized denominator Q_{start-1} vanished".to_string(),
                ));
            }
            let ratio = BigRational::new(&y * i64::from(tb.sign), v.clone());
            if ratio < l.eval_i64(k) {
                return Err(IrrationalityVerifyError::InvalidErrorBound(
                    "normalized TailBound base case sign*Q_start/Q_{start-1} >= lower(start) failed"
                        .to_string(),
                ));
            }
        }
    }

    let scale = BigInt::from(10).pow(128);
    let center = &x * &scale / &y;
    let gap = (&x * &v - &y * &u).abs();
    let denom = (&y * &v).abs() * (tb.rho.denom() - tb.rho.numer());
    let radius = gap * &scale * tb.rho.numer() / denom + BigInt::from(2);
    Interval::new(
        BigRational::new(&center - &radius, scale.clone()),
        BigRational::new(center + radius, scale),
    )
    .map_err(|e| IrrationalityVerifyError::InvalidErrorBound(e.to_string()))
}

fn check_four_sign_growth_bound(
    c_q_lhs: &UniPoly,
    b_scaled: &UniPoly,
    a_scaled: &UniPoly,
    start_n: i64,
) -> Result<(), IrrationalityVerifyError> {
    // Check C_Q_lhs >= |b_scaled| + |a_scaled| for all n >= start_n via all 4 sign combinations.
    let checks = [
        c_q_lhs.sub(b_scaled).sub(a_scaled),
        c_q_lhs.sub(b_scaled).add(a_scaled),
        c_q_lhs.add(b_scaled).sub(a_scaled),
        c_q_lhs.add(b_scaled).add(a_scaled),
    ];
    if checks.iter().all(|p| p.is_nonneg_from(start_n)) {
        Ok(())
    } else {
        Err(IrrationalityVerifyError::InvalidMeasureBound(format!(
            "growth bound C_Q failed for n >= {start_n}"
        )))
    }
}

fn verify_measure_power_bound(
    c_q: &BigRational,
    c_err: &BigRational,
    p: u32,
    q: u32,
) -> Result<BigRational, IrrationalityVerifyError> {
    if c_q <= &BigRational::one() {
        return Err(IrrationalityVerifyError::InvalidMeasureBound(
            "C_Q must be strictly greater than 1".to_string(),
        ));
    }
    if p == 0 || q == 0 || p > MAX_MEASURE_EXPONENT || q > MAX_MEASURE_EXPONENT {
        return Err(IrrationalityVerifyError::InvalidMeasureBound(format!(
            "measure exponents p, q must be in 1..={MAX_MEASURE_EXPONENT}"
        )));
    }
    // mu(x) <= 1 - ln(C_Q)/ln(C_err) < 1 + p/q  <==>  C_Q^q * C_err^p < 1.
    let prod = pow_rat(c_q, q) * pow_rat(c_err, p);
    if prod >= BigRational::one() {
        return Err(IrrationalityVerifyError::InvalidMeasureBound(
            "exact power bound C_Q^q * C_err^p < 1 failed".to_string(),
        ));
    }
    Ok(BigRational::one() + BigRational::new(BigInt::from(p), BigInt::from(q)))
}

fn verify_tail_contraction_lower(
    a_eff: &UniPoly,
    b_eff: &UniPoly,
    sign: i8,
    tail_lower: &UniPoly,
    start: i64,
    min_start: i64,
) -> Result<(), IrrationalityVerifyError> {
    if start < min_start || start > 1024 {
        return Err(IrrationalityVerifyError::InvalidErrorBound(format!(
            "TailContraction start must be in {min_start}..=1024"
        )));
    }
    if !tail_lower.is_positive_from(start) {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "tail_lower(n) must be strictly positive for n >= start".to_string(),
        ));
    }
    let b_signed = b_eff.scale(&rat_from_i64(i64::from(sign)));
    let diff = b_signed.sub(tail_lower);
    if !diff.is_nonneg_from(start) {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "sign*b(n) - tail_lower(n) >= 0 failed for n >= start".to_string(),
        ));
    }
    let lower_next = tail_lower.shift(1)?;
    let a_next = a_eff.shift(1)?;
    if !diff.mul(&lower_next)?.add(&a_next).is_nonneg_from(start) {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "(sign*b(n) - tail_lower(n))*tail_lower(n+1) + a(n+1) >= 0 failed".to_string(),
        ));
    }
    Ok(())
}

/// Independently verifies a `PcfIrrationalityCert` using 100% exact rational/polynomial arithmetic.
pub fn verify_pcf_irrationality(
    cert: &PcfIrrationalityCert,
) -> Result<IrrationalityReport, IrrationalityVerifyError> {
    check_pcf_pole_safety(&cert.pcf, cert.n0)?;

    let c_err = match &cert.error_decay {
        ErrorDecayCert::TailBoundDecay { c_err, .. }
        | ErrorDecayCert::TailContraction { c_err, .. } => c_err,
    };
    if !c_err.is_positive() || c_err >= &BigRational::one() {
        return Err(IrrationalityVerifyError::InvalidErrorBound(
            "C_err must satisfy 0 < C_err < 1".to_string(),
        ));
    }

    let n0_i = cert.n0 as i64;

    match &cert.integrality {
        IntegralityCert::PolyDivisibility { g } => {
            if g.is_zero() || !g.is_positive_from(n0_i - 1) {
                return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                    "normalization polynomial g(n) must be positive for n >= {}",
                    n0_i - 1
                )));
            }
            let (b_hat, b_rem) = cert.pcf.b.div_rem(g).ok_or_else(|| {
                IrrationalityVerifyError::InvalidIntegrality("division by zero g(n)".to_string())
            })?;
            if !b_rem.is_zero() || !b_hat.is_integer_poly() {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "g(n) does not divide b(n) with quotient in Z[n]".to_string(),
                ));
            }
            let g_prev = g.shift(-1)?;
            let gg = g.mul(&g_prev)?;
            let (a_hat, a_rem) = cert.pcf.a.div_rem(&gg).ok_or_else(|| {
                IrrationalityVerifyError::InvalidIntegrality(
                    "division by zero g(n)*g(n-1)".to_string(),
                )
            })?;
            if !a_rem.is_zero() || !a_hat.is_integer_poly() {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "g(n)*g(n-1) does not divide a(n) with quotient in Z[n]".to_string(),
                ));
            }
            if !a_hat.is_nonzero_from(n0_i) {
                return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
                    "normalized a_hat(n) may vanish for n >= {n0_i}"
                )));
            }

            // Compute prefix continuants P_k, Q_k up to k = n0 - 1 and check non-vanishing Q_k.
            let mut p_prev = BigRational::one();
            let mut q_prev = BigRational::zero();
            let mut p_curr = cert.pcf.b0.clone();
            let mut q_curr = BigRational::one();
            for k in 1..cert.n0 {
                let ak = cert.pcf.eval_a(k);
                let bk = cert.pcf.eval_b(k);
                let p_next = &bk * &p_curr + &ak * &p_prev;
                let q_next = &bk * &q_curr + &ak * &q_prev;
                if q_next.is_zero() {
                    return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
                        "prefix denominator Q_{k} is zero"
                    )));
                }
                p_prev = p_curr;
                q_prev = q_curr;
                p_curr = p_next;
                q_curr = q_next;
            }

            // Normalize: G_{n0-2} = 1, G_{n0-1} = g(n0 - 1), and clear denominators by exact LCM D0.
            let g_init = g.eval_i64(n0_i - 1);
            if !g_init.is_positive() {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "g(n0 - 1) must be strictly positive".to_string(),
                ));
            }
            let p_curr_div = &p_curr / &g_init;
            let q_curr_div = &q_curr / &g_init;
            let mut d0 = BigInt::one();
            for r in [&p_prev, &q_prev, &p_curr_div, &q_curr_div] {
                d0 = bigint_lcm(&d0, r.denom());
            }
            let d0_rat = BigRational::from_integer(d0);
            let p_init_prev = (&p_prev * &d0_rat).to_integer();
            let q_init_prev = (&q_prev * &d0_rat).to_integer();
            let p_init_curr = (&p_curr_div * &d0_rat).to_integer();
            let q_init_curr = (&q_curr_div * &d0_rat).to_integer();
            let init_det = &p_init_curr * &q_init_prev - &p_init_prev * &q_init_curr;
            if init_det.is_zero() {
                return Err(IrrationalityVerifyError::InvalidDomainOrPole(
                    "degenerate continuant determinant at n0 - 1".to_string(),
                ));
            }

            // Verify TailBound on the normalized integer recurrence.
            let (tb, enclosure) = match &cert.error_decay {
                ErrorDecayCert::TailBoundDecay { tail_bound, .. } => {
                    let iv = enclose_normalized_integer_recurrence(
                        &a_hat,
                        &b_hat,
                        cert.n0,
                        &p_init_prev,
                        &q_init_prev,
                        &p_init_curr,
                        &q_init_curr,
                        tail_bound,
                    )?;
                    let k = i64::from(tail_bound.start);
                    let a_next = a_hat.shift(1)?;
                    let l_next = tail_bound.lower.shift(1)?;
                    let lhs = l_next.scale(c_err);
                    if !lhs.sub(&a_next).is_nonneg_from(k) || !lhs.add(&a_next).is_nonneg_from(k) {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "C_err * L(n + 1) >= |a_hat(n + 1)| failed on tail".to_string(),
                        ));
                    }
                    (tail_bound, iv)
                }
                ErrorDecayCert::TailContraction {
                    tail_bound,
                    tail_lower,
                    start,
                    ..
                } => {
                    let iv = enclose_normalized_integer_recurrence(
                        &a_hat,
                        &b_hat,
                        cert.n0,
                        &p_init_prev,
                        &q_init_prev,
                        &p_init_curr,
                        &q_init_curr,
                        tail_bound,
                    )?;
                    let min_start = i64::from(tail_bound.start).max(n0_i);
                    verify_tail_contraction_lower(
                        &a_hat,
                        &b_hat,
                        tail_bound.sign,
                        tail_lower,
                        *start,
                        min_start,
                    )?;
                    let a_next = a_hat.shift(1)?;
                    let m_next = tail_lower.shift(1)?;
                    let lhs = m_next.scale(c_err);
                    if !lhs.sub(&a_next).is_nonneg_from(*start)
                        || !lhs.add(&a_next).is_nonneg_from(*start)
                    {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "C_err * tail_lower(n + 1) >= |a_hat(n + 1)| failed".to_string(),
                        ));
                    }
                    (tail_bound, iv)
                }
            };

            let certified_mu_upper = if let Some(ms) = &cert.measure {
                let k = i64::from(tb.start);
                let l_prev = tb.lower.shift(-1)?;
                let c_q_lhs = l_prev.scale(&ms.c_q);
                let b_scaled = b_hat.mul(&l_prev)?;
                check_four_sign_growth_bound(&c_q_lhs, &b_scaled, &a_hat, k + 1)?;
                Some(verify_measure_power_bound(&ms.c_q, c_err, ms.p, ms.q)?)
            } else {
                None
            };

            Ok(IrrationalityReport {
                evidence: EvidenceLevel::Proved,
                enclosure,
                c_err: c_err.clone(),
                certified_mu_upper,
                checked_mu_upper: None,
            })
        }
        IntegralityCert::AperyLcmCleared {
            g,
            lcm_power,
            lcm_base,
            prefix_denom,
            check_depth,
        } => {
            if *lcm_power == 0 || *lcm_power > MAX_LCM_POWER {
                return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                    "lcm_power must be in 1..={MAX_LCM_POWER}"
                )));
            }
            if lcm_base < &rat_from_i64(3) {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "lcm_base must be >= 3 (Hanson's theorem lcm(1..n) <= 3^n)".to_string(),
                ));
            }
            if !prefix_denom.is_positive() {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "prefix_denom must be strictly positive".to_string(),
                ));
            }
            let min_depth = cert.n0.max(MIN_LCM_CHECK_DEPTH);
            if *check_depth < min_depth || *check_depth > MAX_LCM_CHECK_DEPTH {
                return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                    "check_depth must be in {min_depth}..={MAX_LCM_CHECK_DEPTH}"
                )));
            }
            if g.is_zero() || !g.is_positive_from(n0_i - 1) {
                return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                    "normalization polynomial g(n) must be positive for n >= {}",
                    n0_i - 1
                )));
            }
            let g_prev = g.shift(-1)?;
            let (a_red, a_rem) = cert.pcf.a.div_rem(&g_prev).ok_or_else(|| {
                IrrationalityVerifyError::InvalidIntegrality("division by zero g(n-1)".to_string())
            })?;
            if !a_rem.is_zero() || !a_red.is_integer_poly() {
                return Err(IrrationalityVerifyError::InvalidIntegrality(
                    "g(n - 1) must divide a(n) with quotient in Z[n]".to_string(),
                ));
            }

            // Exact finite-depth integrality check of prefix_denom * d_n^lcm_power * (P_n / G_n, Q_n / G_n).
            let mut p_prev = BigRational::one();
            let mut q_prev = BigRational::zero();
            let mut p_curr = cert.pcf.b0.clone();
            let mut q_curr = BigRational::one();
            let mut g_prod = BigRational::one();
            let mut d_n = BigInt::one();
            for n in 1..=*check_depth {
                d_n = bigint_lcm(&d_n, &BigInt::from(n));
                let an = cert.pcf.eval_a(n);
                let bn = cert.pcf.eval_b(n);
                let p_next = &bn * &p_curr + &an * &p_prev;
                let q_next = &bn * &q_curr + &an * &q_prev;
                if q_next.is_zero() {
                    return Err(IrrationalityVerifyError::InvalidDomainOrPole(format!(
                        "denominator Q_{n} vanished"
                    )));
                }
                p_prev = p_curr;
                q_prev = q_curr;
                p_curr = p_next;
                q_curr = q_next;

                if n >= cert.n0 {
                    let gn = g.eval_i64(n as i64);
                    if !gn.is_positive() {
                        return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                            "g({n}) is not positive"
                        )));
                    }
                    g_prod *= gn;
                    let d_pow = d_n.pow(*lcm_power);
                    let scale = BigRational::from_integer(prefix_denom * d_pow);
                    let p_scaled = &scale * (&p_curr / &g_prod);
                    let q_scaled = &scale * (&q_curr / &g_prod);
                    if !p_scaled.is_integer() || !q_scaled.is_integer() {
                        return Err(IrrationalityVerifyError::InvalidIntegrality(format!(
                            "LCM-cleared continuants are not integers at n = {n}"
                        )));
                    }
                }
            }

            let l_lcm = pow_rat(lcm_base, *lcm_power);
            let (tb, enclosure) = match &cert.error_decay {
                ErrorDecayCert::TailBoundDecay { tail_bound, .. } => {
                    if (tail_bound.start as usize) < cert.n0 {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "TailBound start must be >= n0".to_string(),
                        ));
                    }
                    let iv = tail::enclose(&cert.pcf, tail_bound).ok_or_else(|| {
                        IrrationalityVerifyError::InvalidErrorBound(
                            "TailBound::enclose rejected PCF".to_string(),
                        )
                    })?;
                    let k = i64::from(tail_bound.start);
                    let l_next = tail_bound.lower.shift(1)?;
                    let a_next = cert.pcf.a.shift(1)?;
                    let lhs = g.mul(&l_next)?.scale(c_err);
                    let rhs = a_next.scale(&l_lcm);
                    if !lhs.sub(&rhs).is_nonneg_from(k) || !lhs.add(&rhs).is_nonneg_from(k) {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "C_err * g(n) * L(n+1) >= lcm_base^lcm_power * |a(n+1)| failed"
                                .to_string(),
                        ));
                    }
                    (tail_bound, iv)
                }
                ErrorDecayCert::TailContraction {
                    tail_bound,
                    tail_lower,
                    start,
                    ..
                } => {
                    if (tail_bound.start as usize) < cert.n0 {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "TailBound start must be >= n0".to_string(),
                        ));
                    }
                    let iv = tail::enclose(&cert.pcf, tail_bound).ok_or_else(|| {
                        IrrationalityVerifyError::InvalidErrorBound(
                            "TailBound::enclose rejected PCF".to_string(),
                        )
                    })?;
                    let min_start = i64::from(tail_bound.start).max(n0_i);
                    verify_tail_contraction_lower(
                        &cert.pcf.a,
                        &cert.pcf.b,
                        tail_bound.sign,
                        tail_lower,
                        *start,
                        min_start,
                    )?;
                    let m_next = tail_lower.shift(1)?;
                    let a_next = cert.pcf.a.shift(1)?;
                    let lhs = g.mul(&m_next)?.scale(c_err);
                    let rhs = a_next.scale(&l_lcm);
                    if !lhs.sub(&rhs).is_nonneg_from(*start)
                        || !lhs.add(&rhs).is_nonneg_from(*start)
                    {
                        return Err(IrrationalityVerifyError::InvalidErrorBound(
                            "C_err * g(n) * tail_lower(n+1) >= lcm_base^lcm_power * |a(n+1)| failed"
                                .to_string(),
                        ));
                    }
                    (tail_bound, iv)
                }
            };

            let checked_mu_upper = if let Some(ms) = &cert.measure {
                let k = i64::from(tb.start);
                let l_prev = tb.lower.shift(-1)?;
                let c_q_lhs = g.mul(&l_prev)?.scale(&ms.c_q);
                let b_scaled = cert.pcf.b.mul(&l_prev)?.scale(&l_lcm);
                let a_scaled = cert.pcf.a.scale(&l_lcm);
                check_four_sign_growth_bound(&c_q_lhs, &b_scaled, &a_scaled, k + 1)?;
                Some(verify_measure_power_bound(&ms.c_q, c_err, ms.p, ms.q)?)
            } else {
                None
            };

            Ok(IrrationalityReport {
                evidence: EvidenceLevel::Checked,
                enclosure,
                c_err: c_err.clone(),
                certified_mu_upper: None,
                checked_mu_upper,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn e_scaled_cert() -> PcfIrrationalityCert {
        // (e + 1)/(e - 1) = [2; 6, 10, 14, ...] scaled by g(n) = n for n >= 2:
        // a(n) = n*(n - 1), b(n) = n*(4n + 2) = 4n^2 + 2n, with a1 = 1, b1 = 6, b0 = 2.
        PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(2, 1),
                a1: Some(rat(1, 1)),
                b1: Some(rat(6, 1)),
                a: UniPoly::from_i64(&[0, -1, 1]),
                b: UniPoly::from_i64(&[0, 2, 4]),
            },
            n0: 2,
            integrality: IntegralityCert::PolyDivisibility {
                g: UniPoly::from_i64(&[0, 1]),
            },
            error_decay: ErrorDecayCert::TailBoundDecay {
                tail_bound: TailBound {
                    lower: UniPoly::from_i64(&[0, 4]),
                    sign: 1,
                    start: 2,
                    depth: 24,
                    rho: rat(1, 16),
                },
                c_err: rat(1, 8),
            },
            measure: None,
        }
    }

    fn sqrt2_measure_cert() -> PcfIrrationalityCert {
        // sqrt(2) = [1; 2, 2, 2, ...] scaled by g(n) = n + 1 (so g(1) = 2):
        // b0 = 1, a1 = 1*g(1) = 2, b1 = 2*g(1) = 4, a(n) = n*(n + 1), b(n) = 2*(n + 1).
        PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(1, 1),
                a1: Some(rat(2, 1)),
                b1: Some(rat(4, 1)),
                a: UniPoly::from_i64(&[0, 1, 1]),
                b: UniPoly::from_i64(&[2, 2]),
            },
            n0: 2,
            integrality: IntegralityCert::PolyDivisibility {
                g: UniPoly::from_i64(&[1, 1]),
            },
            error_decay: ErrorDecayCert::TailContraction {
                tail_bound: TailBound {
                    lower: UniPoly::constant(rat(19, 10)),
                    sign: 1,
                    start: 2,
                    depth: 32,
                    rho: rat(1, 3),
                },
                tail_lower: UniPoly::constant(rat(2, 1)),
                start: 2,
                c_err: rat(1, 2),
            },
            // Normalized: |b_hat| + |a_hat|/L = 2 + 10/19 = 48/19.
            // Check (48/19)^2 * (1/2)^3 = 2304 / 2888 < 1 => mu(sqrt(2)) <= 1 + 3/2 = 5/2.
            measure: Some(IrrationalityMeasureSpec {
                c_q: rat(48, 19),
                p: 3,
                q: 2,
            }),
        }
    }

    fn apery_zeta3_cert() -> PcfIrrationalityCert {
        // Apéry PCF for zeta(3): b0 = 0, a1 = 6, b1 = 5,
        // a(n) = -(n - 1)^6, b(n) = 34n^3 - 51n^2 + 27n - 5, g(n) = n^3.
        PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(0, 1),
                a1: Some(rat(6, 1)),
                b1: Some(rat(5, 1)),
                a: UniPoly::from_i64(&[-1, 6, -15, 20, -15, 6, -1]),
                b: UniPoly::from_i64(&[-5, 27, -51, 34]),
            },
            n0: 2,
            integrality: IntegralityCert::AperyLcmCleared {
                g: UniPoly::from_i64(&[0, 0, 0, 1]),
                lcm_power: 3,
                lcm_base: rat(3, 1),
                prefix_denom: BigInt::from(1),
                check_depth: 16,
            },
            error_decay: ErrorDecayCert::TailBoundDecay {
                tail_bound: TailBound {
                    lower: UniPoly::from_i64(&[0, 0, 0, 33]),
                    sign: 1,
                    start: 54,
                    depth: 64,
                    rho: rat(1, 1000),
                },
                c_err: rat(9, 11),
            },
            // C_Q = 27 * 35 = 945, C_err = 9/11: 945^1 * (9/11)^35 < 1 => mu(zeta(3)) <= 36.
            measure: Some(IrrationalityMeasureSpec {
                c_q: rat(945, 1),
                p: 35,
                q: 1,
            }),
        }
    }

    fn apery_zeta2_cert() -> PcfIrrationalityCert {
        // Apéry PCF for zeta(2): b0 = 0, a1 = 5, b1 = 3,
        // a(n) = (n - 1)^4, b(n) = 11n^2 - 11n + 3, g(n) = n^2.
        PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(0, 1),
                a1: Some(rat(5, 1)),
                b1: Some(rat(3, 1)),
                a: UniPoly::from_i64(&[1, -4, 6, -4, 1]),
                b: UniPoly::from_i64(&[3, -11, 11]),
            },
            n0: 2,
            integrality: IntegralityCert::AperyLcmCleared {
                g: UniPoly::from_i64(&[0, 0, 1]),
                lcm_power: 2,
                lcm_base: rat(3, 1),
                prefix_denom: BigInt::from(1),
                check_depth: 16,
            },
            error_decay: ErrorDecayCert::TailContraction {
                tail_bound: TailBound {
                    lower: UniPoly::from_i64(&[0, 0, 10]),
                    sign: 1,
                    start: 12,
                    depth: 32,
                    rho: rat(1, 50),
                },
                tail_lower: UniPoly::from_i64(&[3, -11, 11]),
                start: 12,
                c_err: rat(9, 11),
            },
            // C_Q = 9 * 12 = 108, C_err = 9/11: 108 * (9/11)^24 < 1 => mu(zeta(2)) <= 25.
            measure: Some(IrrationalityMeasureSpec {
                c_q: rat(108, 1),
                p: 24,
                q: 1,
            }),
        }
    }

    fn legendre_ln2_cert() -> PcfIrrationalityCert {
        // Lambert/Legendre PCF for ln(2): b0 = 0, a1 = 2, b1 = 3,
        // a(n) = -(n - 1)^2, b(n) = 6n - 3, g(n) = n.
        PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(0, 1),
                a1: Some(rat(2, 1)),
                b1: Some(rat(3, 1)),
                a: UniPoly::from_i64(&[-1, 2, -1]),
                b: UniPoly::from_i64(&[-3, 6]),
            },
            n0: 2,
            integrality: IntegralityCert::AperyLcmCleared {
                g: UniPoly::from_i64(&[0, 1]),
                lcm_power: 1,
                lcm_base: rat(3, 1),
                prefix_denom: BigInt::from(1),
                check_depth: 16,
            },
            error_decay: ErrorDecayCert::TailBoundDecay {
                tail_bound: TailBound {
                    lower: UniPoly::from_i64(&[0, 5]),
                    sign: 1,
                    start: 5,
                    depth: 32,
                    rho: rat(1, 10),
                },
                c_err: rat(3, 5),
            },
            // C_Q = 93/5, C_err = 3/5: (93/5) * (3/5)^6 = 67797/78125 < 1 => mu(ln 2) <= 7.
            measure: Some(IrrationalityMeasureSpec {
                c_q: rat(93, 5),
                p: 6,
                q: 1,
            }),
        }
    }

    #[test]
    fn prove_e_irrationality_with_poly_divisibility() -> Result<(), Box<dyn std::error::Error>> {
        let report = verify_pcf_irrationality(&e_scaled_cert())?;
        assert_eq!(report.evidence, EvidenceLevel::Proved);
        assert!(report.enclosure.lo() > &rat(216, 100));
        assert!(report.enclosure.hi() < &rat(217, 100));
        assert_eq!(report.certified_mu_upper, None);
        assert_eq!(report.checked_mu_upper, None);
        Ok(())
    }

    #[test]
    fn prove_sqrt2_irrationality_and_measure_bound() -> Result<(), Box<dyn std::error::Error>> {
        let report = verify_pcf_irrationality(&sqrt2_measure_cert())?;
        assert_eq!(report.evidence, EvidenceLevel::Proved);
        let two = rat(2, 1);
        assert!(report.enclosure.lo() * report.enclosure.lo() < two);
        assert!(report.enclosure.hi() * report.enclosure.hi() > two);
        assert_eq!(report.certified_mu_upper, Some(rat(5, 2)));
        assert_eq!(report.checked_mu_upper, None);
        Ok(())
    }

    #[test]
    fn verify_apery_zeta3_irrationality_certificate() -> Result<(), Box<dyn std::error::Error>> {
        let report = verify_pcf_irrationality(&apery_zeta3_cert())?;
        assert_eq!(report.evidence, EvidenceLevel::Checked);
        assert!(report.enclosure.lo() > &rat(1202056, 1000000));
        assert!(report.enclosure.hi() < &rat(1202057, 1000000));
        assert_eq!(report.certified_mu_upper, None);
        assert_eq!(report.checked_mu_upper, Some(rat(36, 1)));
        Ok(())
    }

    #[test]
    fn verify_apery_zeta2_and_ln2_irrationality_certificates()
    -> Result<(), Box<dyn std::error::Error>> {
        let z2 = verify_pcf_irrationality(&apery_zeta2_cert())?;
        assert_eq!(z2.evidence, EvidenceLevel::Checked);
        assert!(z2.enclosure.lo() > &rat(1644933, 1000000));
        assert!(z2.enclosure.hi() < &rat(1644935, 1000000));
        assert_eq!(z2.certified_mu_upper, None);
        assert_eq!(z2.checked_mu_upper, Some(rat(25, 1)));

        let ln2 = verify_pcf_irrationality(&legendre_ln2_cert())?;
        assert_eq!(ln2.evidence, EvidenceLevel::Checked);
        assert!(ln2.enclosure.lo() > &rat(693147, 1000000));
        assert!(ln2.enclosure.hi() < &rat(693148, 1000000));
        assert_eq!(ln2.certified_mu_upper, None);
        assert_eq!(ln2.checked_mu_upper, Some(rat(7, 1)));
        Ok(())
    }

    #[test]
    fn reject_invalid_poly_divisibility_g_not_dividing_b_or_a() {
        // Mutation 1: g(n) = n does not divide b(n) = 4n^2 + 2n + 1.
        let mut bad_b = e_scaled_cert();
        bad_b.pcf.b = UniPoly::from_i64(&[1, 2, 4]);
        assert!(matches!(
            verify_pcf_irrationality(&bad_b),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));

        // Mutation 2: g(n) = 2*n gives non-integer quotient b_hat(n) = 2n + 1/2 (not in Z[n]).
        let mut non_int_b = e_scaled_cert();
        non_int_b.pcf.b = UniPoly::from_i64(&[0, 1, 4]); // n*(4n + 1)
        non_int_b.integrality = IntegralityCert::PolyDivisibility {
            g: UniPoly::from_i64(&[0, 2]),
        };
        assert!(matches!(
            verify_pcf_irrationality(&non_int_b),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));

        // Mutation 3: g(n)*g(n-1) = n*(n-1) does not divide a(n) = n^2.
        let mut bad_a = e_scaled_cert();
        bad_a.pcf.a = UniPoly::from_i64(&[0, 0, 1]);
        assert!(matches!(
            verify_pcf_irrationality(&bad_a),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));
    }

    #[test]
    fn reject_wrong_c_q_or_c_err_or_power_bound() {
        // Mutation 1: C_err >= 1.
        let mut bad_cerr_ge1 = e_scaled_cert();
        bad_cerr_ge1.error_decay = ErrorDecayCert::TailBoundDecay {
            tail_bound: TailBound {
                lower: UniPoly::from_i64(&[0, 4]),
                sign: 1,
                start: 2,
                depth: 24,
                rho: rat(1, 16),
            },
            c_err: rat(1, 1),
        };
        assert!(matches!(
            verify_pcf_irrationality(&bad_cerr_ge1),
            Err(IrrationalityVerifyError::InvalidErrorBound(_))
        ));

        // Mutation 2: C_err too small to dominate |a_hat(n+1)| / tail_lower(n+1) = 1/2.
        let mut bad_cerr_small = sqrt2_measure_cert();
        if let ErrorDecayCert::TailContraction { ref mut c_err, .. } = bad_cerr_small.error_decay {
            *c_err = rat(1, 3);
        }
        assert!(matches!(
            verify_pcf_irrationality(&bad_cerr_small),
            Err(IrrationalityVerifyError::InvalidErrorBound(_))
        ));

        // Mutation 3: C_Q too small to bound |Q_n / Q_{n-1}| (needs >= 48/19).
        let mut bad_cq = sqrt2_measure_cert();
        bad_cq.measure = Some(IrrationalityMeasureSpec {
            c_q: rat(2, 1),
            p: 3,
            q: 2,
        });
        assert!(matches!(
            verify_pcf_irrationality(&bad_cq),
            Err(IrrationalityVerifyError::InvalidMeasureBound(_))
        ));

        // Mutation 4: C_Q^q * C_err^p >= 1 (e.g. p = 1, q = 1 gives (48/19)*(1/2) = 24/19 > 1).
        let mut bad_power = sqrt2_measure_cert();
        bad_power.measure = Some(IrrationalityMeasureSpec {
            c_q: rat(48, 19),
            p: 1,
            q: 1,
        });
        assert!(matches!(
            verify_pcf_irrationality(&bad_power),
            Err(IrrationalityVerifyError::InvalidMeasureBound(_))
        ));
    }

    #[test]
    fn prove_e_irrationality_with_rational_scaled_g() -> Result<(), Box<dyn std::error::Error>> {
        // (e + 1)/(e - 1) = [2; 6, 10, 14, ...] scaled by rational constant g(n) = 1/2:
        // a(n) = 1/4, b(n) = 2n + 1, with b0 = 2, a1 = 1/2, b1 = 3.
        let cert = PcfIrrationalityCert {
            pcf: Pcf {
                b0: rat(2, 1),
                a1: Some(rat(1, 2)),
                b1: Some(rat(3, 1)),
                a: UniPoly::constant(rat(1, 4)),
                b: UniPoly::from_i64(&[1, 2]),
            },
            n0: 2,
            integrality: IntegralityCert::PolyDivisibility {
                g: UniPoly::constant(rat(1, 2)),
            },
            error_decay: ErrorDecayCert::TailBoundDecay {
                tail_bound: TailBound {
                    lower: UniPoly::from_i64(&[0, 4]),
                    sign: 1,
                    start: 2,
                    depth: 24,
                    rho: rat(1, 16),
                },
                c_err: rat(1, 8),
            },
            measure: None,
        };
        let report = verify_pcf_irrationality(&cert)?;
        assert_eq!(report.evidence, EvidenceLevel::Proved);
        assert!(report.enclosure.lo() > &rat(216, 100));
        assert!(report.enclosure.hi() < &rat(217, 100));
        Ok(())
    }

    #[test]
    fn reject_a_zero_pole_and_invalid_lcm_base() {
        // Mutation 1: a(n) = 0 pole at n = 2.
        let mut pole = e_scaled_cert();
        pole.pcf.a = UniPoly::from_i64(&[0, 2, -3, 1]); // n*(n-1)*(n-2) vanishes at n = 2
        assert!(matches!(
            verify_pcf_irrationality(&pole),
            Err(IrrationalityVerifyError::InvalidDomainOrPole(_))
        ));

        // Mutation 2: a1 == 0 pole on prefix.
        let mut pole_a1 = e_scaled_cert();
        pole_a1.pcf.a1 = Some(rat(0, 1));
        assert!(matches!(
            verify_pcf_irrationality(&pole_a1),
            Err(IrrationalityVerifyError::InvalidDomainOrPole(_))
        ));

        // Mutation 3: lcm_base < 3 (violates Hanson's theorem bound).
        let mut bad_lcm_base = apery_zeta3_cert();
        if let IntegralityCert::AperyLcmCleared {
            ref mut lcm_base, ..
        } = bad_lcm_base.integrality
        {
            *lcm_base = rat(5, 2);
        }
        assert!(matches!(
            verify_pcf_irrationality(&bad_lcm_base),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));

        // Mutation 4: perturbed Apéry b(n) breaks LCM-cleared integrality.
        let mut bad_apery = apery_zeta2_cert();
        bad_apery.pcf.b = UniPoly::from_i64(&[4, -11, 11]);
        assert!(matches!(
            verify_pcf_irrationality(&bad_apery),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));
    }

    #[test]
    fn unnormalized_unipoly_trailing_zeros_never_panic() -> Result<(), Box<dyn std::error::Error>> {
        // Direct UniPoly::div_rem checks with uncanonicalized trailing zeros.
        let g_const_trailing = UniPoly {
            coeffs: vec![rat(1, 1), rat(0, 1)],
        };
        let g_zero_trailing = UniPoly {
            coeffs: vec![rat(0, 1), rat(0, 1)],
        };
        assert!(!g_const_trailing.is_zero());
        assert_eq!(g_const_trailing.degree(), 0);
        assert_eq!(g_const_trailing.as_constant(), Some(rat(1, 1)));
        assert!(g_zero_trailing.is_zero());
        assert_eq!(g_zero_trailing.degree(), 0);
        assert_eq!(g_zero_trailing.as_constant(), Some(rat(0, 1)));

        let dividend = UniPoly {
            coeffs: vec![rat(2, 1), rat(3, 1), rat(0, 1)],
        };
        let (q, r) = dividend
            .div_rem(&g_const_trailing)
            .ok_or("expected clean division by [1, 0]")?;
        assert_eq!(q, UniPoly::from_i64(&[2, 3]));
        assert!(r.is_zero());
        assert_eq!(dividend.div_rem(&g_zero_trailing), None);

        // Edge case 1: g = [1, 0] in PolyDivisibility must not panic and must reject cleanly
        // because the unnormalized tail bound no longer dominates a_hat = n*(n - 1).
        let mut cert_const_g = e_scaled_cert();
        cert_const_g.integrality = IntegralityCert::PolyDivisibility {
            g: g_const_trailing,
        };
        assert!(matches!(
            verify_pcf_irrationality(&cert_const_g),
            Err(IrrationalityVerifyError::InvalidErrorBound(_))
        ));

        // Edge case 2: g = [0, 0] in PolyDivisibility must not panic and must reject cleanly.
        let mut cert_zero_g = e_scaled_cert();
        cert_zero_g.integrality = IntegralityCert::PolyDivisibility { g: g_zero_trailing };
        assert!(matches!(
            verify_pcf_irrationality(&cert_zero_g),
            Err(IrrationalityVerifyError::InvalidIntegrality(_))
        ));

        // Edge case 3: g = [0, 1, 0] (equivalent to g(n) = n with a trailing zero) must verify cleanly.
        let mut cert_valid_trailing = e_scaled_cert();
        cert_valid_trailing.integrality = IntegralityCert::PolyDivisibility {
            g: UniPoly {
                coeffs: vec![rat(0, 1), rat(1, 1), rat(0, 1)],
            },
        };
        let report = verify_pcf_irrationality(&cert_valid_trailing)?;
        assert_eq!(report.evidence, EvidenceLevel::Proved);
        Ok(())
    }
}
