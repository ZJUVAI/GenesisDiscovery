//! Verify Fuss-Catalan generating-function identities and multi-shift iterated
//! integral lifts for denominator powers `p` in `2..=5`.
//!
//! For integers `j >= 2` and `m >= 1`, let `t = r^m`, `z(r) = t * (1 - t)^(j - 1)`,
//! `x(r) = r * (1 - t)^((j - 1) / m)`, and `D(r) = 1 / (1 - j * t)`. On the small
//! branch `0 < r^m < 1 / j`, the contraction ratio
//! `rho = z(r) * j^j / (j - 1)^(j - 1)` satisfies `0 < rho < 1`, and the generating
//! function `D(r)` equals `sum_{n >= 0} C(j * n, n) * z(r)^n`.
//!
//! For each shift `d >= 1` such that `b = (j - 1) * d / m` is a positive integer,
//! `x(r)^d = r^d * (1 - t)^b` is a polynomial in `r`. Define the order-`s` iterated
//! integral:
//!
//! `K_s^(d)(r) = x(r)^d * sum_{n >= 0} C(j * n, n) * z(r)^n / (m * n + d)^s`.
//!
//! All shifts sharing the same residue `a = 1 + (d - 1) % m` obey the same linear
//! differential recurrence:
//!
//! - `K_1^(d)'(r) = r^(d - 1) * (1 - t)^(b - 1)`, with `K_1^(d)(0) = 0`.
//! - `(1 - t) * K_s^(d)'(r) = ((1 - j * t) / r) * K_{s - 1}^(d)(r)`, with `K_s^(d)(0) = 0`.
//!
//! A linear combination `K_s(r) = sum_i w_i * K_s^(d_i)(r)` therefore satisfies the
//! same recurrence. When intermediate logarithm coefficients `C_2, ..., C_{p - 2}`
//! cancel to zero across the shifts, `K_p(r)` evaluates to:
//!
//! `K_p(r) = r^a * V_p(t) + C_p * L_a(r) + C_{p - 1} * L_{a, 2}(r)`,
//!
//! where `L_a(r) = int_0^r v^(a - 1) / (1 - v^m) dv` and
//! `L_{a, 2}(r) = int_0^r ((1 - j * v^m) / (v * (1 - v^m))) * L_a(v) dv`.
//! When `C_{p - 1} == 0`, the `L_{a, 2}(r)` term vanishes and `K_p(r)` reduces to a
//! polynomial plus `L_a(r)` closed form.
//!
//! Symbolic certificates verified by this module carry [`crate::EvidenceLevel::Checked`],
//! because the Lagrange-Fuss-Catalan series expansion and integral definitions of
//! `L_a(r)` and `L_{a, 2}(r)` remain external analytic hypotheses outside the algebraic
//! derivative identities. Rational-point interval checks provide consistency and
//! disproof guards only; they are never standalone proofs of equality.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use thiserror::Error;

/// Maximum supported Fuss-Catalan multiplier `j`.
pub const MAX_J: usize = 25;
/// Maximum supported stride `m`.
pub const MAX_M: usize = 6;
/// Maximum supported shift `d`.
pub const MAX_SHIFT_D: usize = 15;
/// Maximum supported exponent `b = (j - 1) * d / m`.
pub const MAX_EXPONENT_B: usize = 72;
/// Minimum supported denominator power `p`.
pub const MIN_POWER: usize = 2;
/// Maximum supported denominator power `p`.
pub const MAX_POWER: usize = 5;
/// Maximum evaluation points in a [`GeneratingFunctionCert`].
pub const MAX_EVAL_POINTS: usize = 64;

const MAX_CERT_BITS: u64 = 8192;
const MAX_INTERVAL_LOG10_TOL: u32 = 64;
const MAX_INTERVAL_ITERS: u32 = 4096;
const MAX_INTERVAL_R_BITS: u64 = 24;
const MAX_INTERVAL_ACCUM_BITS: u64 = 65_536;

/// Error returned when a Fuss-Catalan or multi-shift lift certificate is invalid.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FussCatalanError {
    #[error("invalid parameters: {0}")]
    InvalidParameters(String),
    #[error("rational value has non-positive denominator or exceeds bit limit")]
    InvalidRational,
    #[error("generating-function polynomial ODE identity failed")]
    GeneratingFunctionOdeMismatch,
    #[error("evaluation point is outside the small branch 0 < r^m < 1/j")]
    OutOfSmallBranch,
    #[error("shift {shift} has residue {got}, expected {expected}")]
    ResidueMismatch {
        expected: usize,
        got: usize,
        shift: usize,
    },
    #[error("duplicate shift d = {0}")]
    DuplicateShift(usize),
    #[error("step {step} polynomial length {got} does not match expected {expected}")]
    WitnessLengthMismatch {
        step: usize,
        expected: usize,
        got: usize,
    },
    #[error("step {step} derivative identity failed")]
    StepIdentityMismatch { step: usize },
    #[error("step {step} has non-zero logarithm residue that blocks higher lift")]
    UncanceledLogResidue { step: usize },
    #[error("closed-form summary does not match verified step chain")]
    ClosedFormMismatch,
    #[error("interval consistency check failed: {0}")]
    IntervalCheckFailed(String),
}

/// Certificate for the algebraic Fuss-Catalan generating function `z(r) = r^m (1 - r^m)^(j - 1)`
/// and its small-branch contraction points `0 < r < j^(-1/m)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GeneratingFunctionCert {
    pub j: usize,
    pub m: usize,
    pub eval_points: Vec<BigRational>,
}

/// One weighted shift term `(d, weight)` in a multi-shift lift combination.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShiftTerm {
    pub d: usize,
    pub weight: BigRational,
}

/// Witness polynomial `V_s(t)` and logarithm coefficient `C_s` for lift order `s`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LiftStepWitness {
    pub poly: Vec<BigRational>,
    pub log_coeff: BigRational,
}

/// Multi-shift iterated-integral lift certificate for denominator power `power` in `2..=5`.
///
/// Certifies that the weighted combination `sum_i weight_i * K_power^(d_i)(r)` satisfies
/// the exact chain `K_1 -> K_2 -> ... -> K_power` and equals:
///
/// `r^a * rat_poly(r^m) + log_coeff * L_a(r) + dilog_coeff * L_{a, 2}(r)`,
///
/// where `a = 1 + (d_i - 1) % m` is common to all shifts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MultiShiftLiftCert {
    pub j: usize,
    pub m: usize,
    pub power: usize,
    pub terms: Vec<ShiftTerm>,
    /// Witnesses for orders `s = 2, 3, ..., power` (length `power - 1`).
    pub steps: Vec<LiftStepWitness>,
    /// Final polynomial `V_power(t)` multiplying `r^a`.
    pub rat_poly: Vec<BigRational>,
    /// Final coefficient `C_power` of `L_a(r)`.
    pub log_coeff: BigRational,
    /// Final coefficient `C_{power - 1}` of `L_{a, 2}(r)` (zero when `power == 2` or canceled).
    pub dilog_coeff: BigRational,
}

fn int(v: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn within_bits(q: &BigRational, max_bits: u64) -> bool {
    q.denom().is_positive() && q.numer().bits().max(q.denom().bits()) <= max_bits
}

fn validate_jm(j: usize, m: usize) -> Result<(), FussCatalanError> {
    if !(2..=MAX_J).contains(&j) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "j = {j} must be in 2..={MAX_J}"
        )));
    }
    if !(1..=MAX_M).contains(&m) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "m = {m} must be in 1..={MAX_M}"
        )));
    }
    Ok(())
}

fn shift_exponent_b(j: usize, m: usize, d: usize) -> Result<usize, FussCatalanError> {
    if !(1..=MAX_SHIFT_D).contains(&d) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "shift d = {d} must be in 1..={MAX_SHIFT_D}"
        )));
    }
    let Some(prod) = (j - 1).checked_mul(d) else {
        return Err(FussCatalanError::InvalidParameters(
            "overflow computing (j - 1) * d".into(),
        ));
    };
    if !prod.is_multiple_of(m) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "(j - 1) * d = {prod} is not divisible by m = {m}"
        )));
    }
    let b = prod / m;
    if !(1..=MAX_EXPONENT_B).contains(&b) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "exponent b = {b} must be in 1..={MAX_EXPONENT_B}"
        )));
    }
    Ok(b)
}

fn poly_trim(mut p: Vec<BigRational>) -> Vec<BigRational> {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

fn poly_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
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
    poly_trim(out)
}

fn poly_pow(base: &[BigRational], exp: usize) -> Vec<BigRational> {
    let mut acc = vec![BigRational::one()];
    let mut cur = poly_trim(base.to_vec());
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc = poly_mul(&acc, &cur);
        }
        e >>= 1;
        if e > 0 {
            cur = poly_mul(&cur, &cur);
        }
    }
    acc
}

fn poly_deriv(p: &[BigRational]) -> Vec<BigRational> {
    if p.len() <= 1 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        out.push(c * int(i));
    }
    poly_trim(out)
}

fn monomial_r(deg: usize, coeff: BigRational) -> Vec<BigRational> {
    if coeff.is_zero() {
        return Vec::new();
    }
    let mut out = vec![BigRational::zero(); deg + 1];
    out[deg] = coeff;
    out
}

fn one_minus_c_rm(m: usize, c: usize) -> Vec<BigRational> {
    let mut out = vec![BigRational::zero(); m + 1];
    out[0] = BigRational::one();
    out[m] = -int(c);
    poly_trim(out)
}

/// Compute the exact Fuss-Catalan contraction ratio `rho = z(r) * j^j / (j - 1)^(j - 1)`
/// at a rational point `r` on the small branch `0 < r^m < 1 / j`.
///
/// Returns an error when `(j, m)` is out of bounds, `r` is invalid, `r^m` falls outside
/// `(0, 1 / j)`, or `rho` falls outside `(0, 1)`.
pub fn contraction_ratio(
    j: usize,
    m: usize,
    r: &BigRational,
) -> Result<BigRational, FussCatalanError> {
    validate_jm(j, m)?;
    if !within_bits(r, MAX_CERT_BITS) {
        return Err(FussCatalanError::InvalidRational);
    }
    if !r.is_positive() {
        return Err(FussCatalanError::OutOfSmallBranch);
    }
    let t = r.pow(m as i32);
    let denom_d = BigRational::one() - int(j) * &t;
    if !denom_d.is_positive() {
        return Err(FussCatalanError::OutOfSmallBranch);
    }
    let one_minus_t = BigRational::one() - &t;
    let z = &t * one_minus_t.pow((j - 1) as i32);
    let scale = BigRational::new(
        BigInt::from(j).pow(j as u32),
        BigInt::from(j - 1).pow((j - 1) as u32),
    );
    let rho = z * scale;
    if !rho.is_positive() || rho >= BigRational::one() {
        return Err(FussCatalanError::OutOfSmallBranch);
    }
    Ok(rho)
}

/// Verify the algebraic Fuss-Catalan generating-function ODE in `Q[r]` and the small-branch
/// contraction ratio `rho < 1` at every rational evaluation point.
///
/// Checks two exact polynomial identities in `Q[r]` for `t = r^m` and
/// `z(r) = t * (1 - t)^(j - 1)`:
/// 1. `z'(r) == m * r^(m - 1) * (1 - t)^(j - 2) * (1 - j * t)`, which clears `D(r) = 1 / (1 - j * t)`
///    from `D(r) * z'(r) == m * r^(m - 1) * (1 - t)^(j - 2)`.
/// 2. `r * (1 - t) * z'(r) == m * z(r) * (1 - j * t)`, giving `x'(r) / x(r) = (1 - j * t) / (r * (1 - t))`.
pub fn check_generating_function(cert: &GeneratingFunctionCert) -> Result<(), FussCatalanError> {
    validate_jm(cert.j, cert.m)?;
    if cert.eval_points.len() > MAX_EVAL_POINTS {
        return Err(FussCatalanError::InvalidParameters(format!(
            "eval_points count {} exceeds limit {MAX_EVAL_POINTS}",
            cert.eval_points.len()
        )));
    }

    let t = monomial_r(cert.m, BigRational::one());
    let one_minus_t = one_minus_c_rm(cert.m, 1);
    let one_minus_jt = one_minus_c_rm(cert.m, cert.j);
    let one_minus_t_jm2 = poly_pow(&one_minus_t, cert.j - 2);
    let one_minus_t_jm1 = poly_mul(&one_minus_t_jm2, &one_minus_t);
    let z = poly_mul(&t, &one_minus_t_jm1);
    let dz = poly_deriv(&z);

    // Identity 1: z'(r) == m * r^(m - 1) * (1 - t)^(j - 2) * (1 - j * t).
    let m_rm1 = monomial_r(cert.m - 1, int(cert.m));
    let rhs1 = poly_mul(&poly_mul(&m_rm1, &one_minus_t_jm2), &one_minus_jt);
    if dz != rhs1 {
        return Err(FussCatalanError::GeneratingFunctionOdeMismatch);
    }

    // Identity 2: r * (1 - t) * z'(r) == m * z(r) * (1 - j * t).
    let r_poly = monomial_r(1, BigRational::one());
    let lhs2 = poly_mul(&poly_mul(&r_poly, &one_minus_t), &dz);
    let rhs2 = poly_mul(&poly_mul(&[int(cert.m)], &z), &one_minus_jt);
    if lhs2 != rhs2 {
        return Err(FussCatalanError::GeneratingFunctionOdeMismatch);
    }

    // Check small-branch condition and contraction ratio at each rational point.
    for r in &cert.eval_points {
        let _ = contraction_ratio(cert.j, cert.m, r)?;
    }

    Ok(())
}

/// Verify a [`MultiShiftLiftCert`] for denominator power `p` in `2..=5`.
///
/// Rebuilds `U_1(t)` from the weighted shifts `(d_i, weight_i)`, checks the exact
/// derivative identity `(1 - t) * d/dr[r^a * V_s(t)] + C_s * r^(a - 1) == r^(a - 1) * (1 - j * t) * V_{s - 1}(t)`
/// for every order `s = 2..=power`, enforces zero intermediate logarithm residue `C_s == 0`
/// for `s <= power - 2`, and checks consistency with `rat_poly`, `log_coeff`, and `dilog_coeff`.
pub fn check_multi_shift_lift(cert: &MultiShiftLiftCert) -> Result<(), FussCatalanError> {
    validate_jm(cert.j, cert.m)?;
    if !(MIN_POWER..=MAX_POWER).contains(&cert.power) {
        return Err(FussCatalanError::InvalidParameters(format!(
            "power = {} must be in {MIN_POWER}..={MAX_POWER}",
            cert.power
        )));
    }
    if cert.terms.is_empty() || cert.terms.len() > MAX_SHIFT_D {
        return Err(FussCatalanError::InvalidParameters(format!(
            "terms count {} must be in 1..={MAX_SHIFT_D}",
            cert.terms.len()
        )));
    }

    // Verify the underlying Fuss-Catalan generating-function ODE in Q[r].
    check_generating_function(&GeneratingFunctionCert {
        j: cert.j,
        m: cert.m,
        eval_points: Vec::new(),
    })?;

    let mut seen_d = BTreeSet::new();
    let mut common_a: Option<usize> = None;
    let mut max_size: usize = 0;
    let mut parsed_terms: Vec<(usize, usize, &BigRational)> = Vec::with_capacity(cert.terms.len());

    for term in &cert.terms {
        if !within_bits(&term.weight, MAX_CERT_BITS) {
            return Err(FussCatalanError::InvalidRational);
        }
        if term.weight.is_zero() {
            return Err(FussCatalanError::InvalidParameters(
                "shift weight must be non-zero".into(),
            ));
        }
        if !seen_d.insert(term.d) {
            return Err(FussCatalanError::DuplicateShift(term.d));
        }
        let b = shift_exponent_b(cert.j, cert.m, term.d)?;
        let a = 1 + (term.d - 1) % cert.m;
        if let Some(expected) = common_a {
            if a != expected {
                return Err(FussCatalanError::ResidueMismatch {
                    expected,
                    got: a,
                    shift: term.d,
                });
            }
        } else {
            common_a = Some(a);
        }
        let size = b + (term.d - 1) / cert.m;
        if size > max_size {
            max_size = size;
        }
        parsed_terms.push((term.d, b, &term.weight));
    }

    let Some(a) = common_a else {
        return Err(FussCatalanError::InvalidParameters(
            "terms list cannot be empty".into(),
        ));
    };

    // Build K_1'(r) = r^(a - 1) * P(t) where P(t) = sum_i w_i * t^((d_i - 1) / m) * (1 - t)^(b_i - 1).
    let mut p_poly = vec![BigRational::zero(); max_size];
    for &(d, b, weight) in &parsed_terms {
        let q_shift = (d - 1) / cert.m;
        let term_size = q_shift + b;
        let mut branch = vec![BigRational::zero(); term_size];
        branch[q_shift] = BigRational::one();
        for _ in 1..b {
            for i in (1..term_size).rev() {
                let prev = branch[i - 1].clone();
                branch[i] -= prev;
            }
        }
        for (i, coeff) in branch.into_iter().enumerate() {
            if !coeff.is_zero() {
                p_poly[i] += weight * coeff;
            }
        }
    }

    // Integrate K_1'(r) term by term to obtain V_1(t) = U_1(t) with K_1(r) = r^a * V_1(t).
    let mut prev_poly: Vec<BigRational> = p_poly
        .into_iter()
        .enumerate()
        .map(|(i, coeff)| coeff / int(a + cert.m * i))
        .collect();

    if cert.steps.len() != cert.power - 1 {
        return Err(FussCatalanError::InvalidParameters(format!(
            "expected {} lift steps for power {}, got {}",
            cert.power - 1,
            cert.power,
            cert.steps.len()
        )));
    }

    let j_rat = int(cert.j);
    for (idx, step) in cert.steps.iter().enumerate() {
        let order = idx + 2;
        if step.poly.len() != max_size {
            return Err(FussCatalanError::WitnessLengthMismatch {
                step: order,
                expected: max_size,
                got: step.poly.len(),
            });
        }
        if !within_bits(&step.log_coeff, MAX_CERT_BITS)
            || step.poly.iter().any(|c| !within_bits(c, MAX_CERT_BITS))
        {
            return Err(FussCatalanError::InvalidRational);
        }

        // Check (1 - t) * d/dr[r^a * V_s(t)] + C_s * r^(a - 1) == r^(a - 1) * (1 - j * t) * V_{s - 1}(t).
        // Cancel common r^(a - 1) and verify coefficients of t^0 .. t^max_size.
        let mut residual = vec![BigRational::zero(); max_size + 1];
        residual[0] = step.log_coeff.clone();
        for i in 0..max_size {
            let deg = int(a + cert.m * i);
            let deriv_coeff = &step.poly[i] * &deg;
            let rhs_coeff = &prev_poly[i];
            residual[i] += &deriv_coeff - rhs_coeff;
            residual[i + 1] += &j_rat * rhs_coeff - deriv_coeff;
        }
        if !residual.iter().all(Zero::is_zero) {
            return Err(FussCatalanError::StepIdentityMismatch { step: order });
        }

        // Any non-zero logarithm residue strictly before step `power - 1` produces a third-order
        // iterated integral outside `{rational, L_a, L_{a, 2}}` and must cancel to zero.
        if order + 2 <= cert.power && !step.log_coeff.is_zero() {
            return Err(FussCatalanError::UncanceledLogResidue { step: order });
        }

        prev_poly = step.poly.clone();
    }

    if !within_bits(&cert.log_coeff, MAX_CERT_BITS)
        || !within_bits(&cert.dilog_coeff, MAX_CERT_BITS)
        || cert.rat_poly.iter().any(|c| !within_bits(c, MAX_CERT_BITS))
    {
        return Err(FussCatalanError::InvalidRational);
    }

    let Some(final_step) = cert.steps.last() else {
        return Err(FussCatalanError::ClosedFormMismatch);
    };
    let expected_dilog = if cert.power == 2 {
        BigRational::zero()
    } else {
        cert.steps[cert.power - 3].log_coeff.clone()
    };

    if cert.rat_poly != final_step.poly
        || cert.log_coeff != final_step.log_coeff
        || cert.dilog_coeff != expected_dilog
    {
        return Err(FussCatalanError::ClosedFormMismatch);
    }

    Ok(())
}

/// Cross-check a verified [`MultiShiftLiftCert`] at a rational point `r` with `0 < r^m < 1 / j`
/// using exact `BigRational` partial sums and rigorous geometric tail bounds.
///
/// Compares the Fuss-Catalan series
/// `sum_{n >= 0} C(j * n, n) * z(r)^n * sum_i (w_i * r^(d_i) * (1 - r^m)^(b_i) / (m * n + d_i)^p)`
/// against the closed form
/// `r^a * rat_poly(r^m) + log_coeff * L_a(r) + dilog_coeff * L_{a, 2}(r)`
/// until every tail bound is at most `10^(-log10_tol)`.
///
/// Interval overlap is a consistency and disproof guard only; it is never a standalone
/// proof of equality.
pub fn check_multi_shift_interval_consistency(
    cert: &MultiShiftLiftCert,
    r: &BigRational,
    log10_tol: u32,
) -> Result<(), FussCatalanError> {
    check_multi_shift_lift(cert)?;
    if log10_tol > MAX_INTERVAL_LOG10_TOL {
        return Err(FussCatalanError::IntervalCheckFailed(format!(
            "log10_tol = {log10_tol} exceeds limit {MAX_INTERVAL_LOG10_TOL}"
        )));
    }
    if !within_bits(r, MAX_INTERVAL_R_BITS) {
        return Err(FussCatalanError::InvalidRational);
    }

    let rho = contraction_ratio(cert.j, cert.m, r)?;
    let t = r.pow(cert.m as i32);
    let one_minus_t = BigRational::one() - &t;
    let z = &t * one_minus_t.pow((cert.j - 1) as i32);
    let eps = BigRational::new(BigInt::one(), BigInt::from(10u32).pow(log10_tol));
    let power_u32 = cert.power as u32;
    let m_u32 = cert.m as u32;
    let j_u32 = cert.j as u32;

    // Precompute exact point weights `scale_i = w_i * r^(d_i) * (1 - t)^(b_i)`.
    let mut scales: Vec<(u32, BigRational)> = Vec::with_capacity(cert.terms.len());
    let mut weight_abs_sum = BigRational::zero();
    let mut min_d: u32 = u32::MAX;
    for term in &cert.terms {
        let b = shift_exponent_b(cert.j, cert.m, term.d)?;
        let scale = &term.weight * r.pow(term.d as i32) * one_minus_t.pow(b as i32);
        if !within_bits(&scale, MAX_INTERVAL_ACCUM_BITS) {
            return Err(FussCatalanError::IntervalCheckFailed(
                "point scale exceeds bit limit".into(),
            ));
        }
        weight_abs_sum += scale.abs();
        let d_u32 = term.d as u32;
        if d_u32 < min_d {
            min_d = d_u32;
        }
        scales.push((d_u32, scale));
    }
    let a = 1 + (cert.terms[0].d - 1) % cert.m;

    // Sum the Fuss-Catalan series from n = 0 until geometric tail bound <= eps.
    let one_minus_rho = BigRational::one() - &rho;
    let mut lhs_partial = BigRational::zero();
    let mut z_pow = BigRational::one();
    let mut rho_pow = BigRational::one();
    let mut binom = BigInt::one();
    let mut n: u32 = 0;

    let lhs_tail = loop {
        let mut term_sum = BigRational::zero();
        for (d_u32, scale) in &scales {
            let Some(lin) = m_u32.checked_mul(n).and_then(|v| v.checked_add(*d_u32)) else {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "denominator overflow".into(),
                ));
            };
            let den = BigInt::from(lin).pow(power_u32);
            term_sum += scale / BigRational::from_integer(den);
        }
        lhs_partial += BigRational::from_integer(binom.clone()) * &z_pow * term_sum;
        rho_pow *= &rho;

        let Some(next_n) = n.checked_add(1) else {
            return Err(FussCatalanError::IntervalCheckFailed(
                "iteration counter overflow".into(),
            ));
        };
        let Some(next_lin_min) = m_u32.checked_mul(next_n).and_then(|v| v.checked_add(min_d))
        else {
            return Err(FussCatalanError::IntervalCheckFailed(
                "tail denominator overflow".into(),
            ));
        };
        let tail_den = BigRational::from_integer(BigInt::from(next_lin_min).pow(power_u32));
        let tail = (&weight_abs_sum * &rho_pow) / (&tail_den * &one_minus_rho);
        if !within_bits(&lhs_partial, MAX_INTERVAL_ACCUM_BITS)
            || !within_bits(&tail, MAX_INTERVAL_ACCUM_BITS)
        {
            return Err(FussCatalanError::IntervalCheckFailed(
                "series partial sum exceeds bit limit".into(),
            ));
        }
        if tail <= eps {
            break tail;
        }
        if next_n >= MAX_INTERVAL_ITERS {
            return Err(FussCatalanError::IntervalCheckFailed(
                "series exceeded maximum iteration count".into(),
            ));
        }

        // Advance binom = C(j * n, n) -> C(j * (n + 1), n + 1).
        let Some(j_n) = j_u32.checked_mul(n) else {
            return Err(FussCatalanError::IntervalCheckFailed(
                "binomial index overflow".into(),
            ));
        };
        for k in 1..=j_u32 {
            let Some(fac) = j_n.checked_add(k) else {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "binomial numerator overflow".into(),
                ));
            };
            binom *= BigInt::from(fac);
        }
        let mut denom_step = BigInt::from(next_n);
        let Some(jm1_n) = (j_u32 - 1).checked_mul(n) else {
            return Err(FussCatalanError::IntervalCheckFailed(
                "binomial denominator overflow".into(),
            ));
        };
        for k in 1..j_u32 {
            let Some(fac) = jm1_n.checked_add(k) else {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "binomial denominator factor overflow".into(),
                ));
            };
            denom_step *= BigInt::from(fac);
        }
        binom /= denom_step;
        z_pow *= &z;
        n = next_n;
    };

    // Evaluate polynomial part r^a * V_p(t) exactly.
    let r_pow_a = r.pow(a as i32);
    let mut rhs_partial = BigRational::zero();
    let mut t_pow = BigRational::one();
    for coeff in &cert.rat_poly {
        rhs_partial += coeff * &t_pow;
        t_pow *= &t;
    }
    rhs_partial *= &r_pow_a;

    // Evaluate C_p * L_a(r) where L_a(r) = sum_{k >= 0} r^(m * k + a) / (m * k + a).
    let log_tail = if cert.log_coeff.is_zero() {
        BigRational::zero()
    } else {
        let c_abs = cert.log_coeff.abs();
        let mut r_term = r_pow_a.clone();
        let mut k: u32 = 0;
        loop {
            let Some(den_u32) = m_u32.checked_mul(k).and_then(|v| v.checked_add(a as u32)) else {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_a denominator overflow".into(),
                ));
            };
            let tail = (&c_abs * &r_term)
                / (BigRational::from_integer(BigInt::from(den_u32)) * &one_minus_t);
            if tail <= eps {
                break tail;
            }
            if k >= MAX_INTERVAL_ITERS {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_a exceeded maximum iteration count".into(),
                ));
            }
            rhs_partial +=
                &cert.log_coeff * &r_term / BigRational::from_integer(BigInt::from(den_u32));
            r_term *= &t;
            if !within_bits(&rhs_partial, MAX_INTERVAL_ACCUM_BITS)
                || !within_bits(&r_term, MAX_INTERVAL_ACCUM_BITS)
            {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_a accumulation exceeds bit limit".into(),
                ));
            }
            k = k.checked_add(1).ok_or_else(|| {
                FussCatalanError::IntervalCheckFailed("L_a counter overflow".into())
            })?;
        }
    };

    // Evaluate C_{p - 1} * L_{a, 2}(r) using the exact series:
    // L_{a, 2}(r) = sum_{k >= 0} (1 / (m * k + a)) * (1 / (m * k + a) - (j - 1) * H_k) * r^(m * k + a),
    // where H_k = sum_{i = 0}^{k - 1} 1 / (m * i + a), and |c_k| <= j for all k >= 0.
    let dilog_tail = if cert.dilog_coeff.is_zero() {
        BigRational::zero()
    } else {
        let d_abs = cert.dilog_coeff.abs();
        let j_rat = int(cert.j);
        let jm1_rat = int(cert.j - 1);
        let mut r_term = r_pow_a;
        let mut h_sum = BigRational::zero();
        let mut k: u32 = 0;
        loop {
            let tail = (&d_abs * &j_rat * &r_term) / &one_minus_t;
            if tail <= eps {
                break tail;
            }
            if k >= MAX_INTERVAL_ITERS {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_{a,2} exceeded maximum iteration count".into(),
                ));
            }
            let Some(den_u32) = m_u32.checked_mul(k).and_then(|v| v.checked_add(a as u32)) else {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_{a,2} denominator overflow".into(),
                ));
            };
            let inv_den = BigRational::new(BigInt::one(), BigInt::from(den_u32));
            let c_k = &inv_den * (&inv_den - &jm1_rat * &h_sum);
            rhs_partial += &cert.dilog_coeff * c_k * &r_term;
            h_sum += inv_den;
            r_term *= &t;
            if !within_bits(&rhs_partial, MAX_INTERVAL_ACCUM_BITS)
                || !within_bits(&h_sum, MAX_INTERVAL_ACCUM_BITS)
                || !within_bits(&r_term, MAX_INTERVAL_ACCUM_BITS)
            {
                return Err(FussCatalanError::IntervalCheckFailed(
                    "L_{a,2} accumulation exceeds bit limit".into(),
                ));
            }
            k = k.checked_add(1).ok_or_else(|| {
                FussCatalanError::IntervalCheckFailed("L_{a,2} counter overflow".into())
            })?;
        }
    };

    let diff = (lhs_partial - rhs_partial).abs();
    let total_bound = lhs_tail + log_tail + dilog_tail;
    if diff <= total_bound {
        Ok(())
    } else {
        Err(FussCatalanError::IntervalCheckFailed(
            "partial sums disagree beyond exact tail bound".into(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn p3_multishift_cert() -> MultiShiftLiftCert {
        // j = 2, m = 1, shifts (d = 1, w = 1) and (d = 2, w = -6):
        // K_2^(1)(r) = 2r - L_1(r) and K_2^(2)(r) = r(1/6 + t/3 - 2t^2/9) - (1/6) L_1(r).
        // Therefore K_2 = K_2^(1) - 6 K_2^(2) = r(1 - 2t + (4/3)t^2) has C_2 = 0,
        // and K_3 = r(4/3 - (4/3)t + (8/9)t^2) - (1/3) L_1(r) with dilog_coeff = 0.
        MultiShiftLiftCert {
            j: 2,
            m: 1,
            power: 3,
            terms: vec![
                ShiftTerm {
                    d: 1,
                    weight: rat(1, 1),
                },
                ShiftTerm {
                    d: 2,
                    weight: rat(-6, 1),
                },
            ],
            steps: vec![
                LiftStepWitness {
                    poly: vec![rat(1, 1), rat(-2, 1), rat(4, 3)],
                    log_coeff: rat(0, 1),
                },
                LiftStepWitness {
                    poly: vec![rat(4, 3), rat(-4, 3), rat(8, 9)],
                    log_coeff: rat(-1, 3),
                },
            ],
            rat_poly: vec![rat(4, 3), rat(-4, 3), rat(8, 9)],
            log_coeff: rat(-1, 3),
            dilog_coeff: rat(0, 1),
        }
    }

    #[test]
    fn verifies_generating_function_ode_and_branch_contraction()
    -> Result<(), Box<dyn std::error::Error>> {
        let cert = GeneratingFunctionCert {
            j: 3,
            m: 2,
            eval_points: vec![rat(1, 3), rat(1, 2)],
        };
        check_generating_function(&cert)?;

        // Check rho = z * 3^3 / 2^2 = (64/729) * (27/4) = 16/27 at r = 1/3.
        let rho = contraction_ratio(3, 2, &rat(1, 3))?;
        assert_eq!(rho, rat(16, 27));

        // r = 3/5 has r^2 = 9/25 > 1/3, outside the small branch.
        let outside = GeneratingFunctionCert {
            j: 3,
            m: 2,
            eval_points: vec![rat(3, 5)],
        };
        assert_eq!(
            check_generating_function(&outside),
            Err(FussCatalanError::OutOfSmallBranch)
        );
        assert_eq!(
            contraction_ratio(3, 2, &rat(0, 1)),
            Err(FussCatalanError::OutOfSmallBranch)
        );
        Ok(())
    }

    #[test]
    fn verifies_p2_regression_and_interval_consistency() -> Result<(), Box<dyn std::error::Error>> {
        // Study 542-543 regression: j = 3, m = 2, d = 1, p = 2 => V_2(t) = 3, C_2 = -2.
        let cert = MultiShiftLiftCert {
            j: 3,
            m: 2,
            power: 2,
            terms: vec![ShiftTerm {
                d: 1,
                weight: rat(1, 1),
            }],
            steps: vec![LiftStepWitness {
                poly: vec![rat(3, 1)],
                log_coeff: rat(-2, 1),
            }],
            rat_poly: vec![rat(3, 1)],
            log_coeff: rat(-2, 1),
            dilog_coeff: rat(0, 1),
        };
        check_multi_shift_lift(&cert)?;
        check_multi_shift_interval_consistency(&cert, &rat(1, 3), 24)?;
        Ok(())
    }

    #[test]
    fn verifies_p3_multishift_log_cancellation_to_rational_plus_log()
    -> Result<(), Box<dyn std::error::Error>> {
        let cert = p3_multishift_cert();
        check_multi_shift_lift(&cert)?;
        check_multi_shift_interval_consistency(&cert, &rat(1, 3), 20)?;
        Ok(())
    }

    #[test]
    fn verifies_p3_single_shift_with_dilog_term() -> Result<(), Box<dyn std::error::Error>> {
        // j = 2, m = 1, d = 1, p = 3:
        // K_2(r) = 2r - L_1(r) (C_2 = -1), K_3(r) = 4r - 2 L_1(r) - L_{1,2}(r).
        let cert = MultiShiftLiftCert {
            j: 2,
            m: 1,
            power: 3,
            terms: vec![ShiftTerm {
                d: 1,
                weight: rat(1, 1),
            }],
            steps: vec![
                LiftStepWitness {
                    poly: vec![rat(2, 1)],
                    log_coeff: rat(-1, 1),
                },
                LiftStepWitness {
                    poly: vec![rat(4, 1)],
                    log_coeff: rat(-2, 1),
                },
            ],
            rat_poly: vec![rat(4, 1)],
            log_coeff: rat(-2, 1),
            dilog_coeff: rat(-1, 1),
        };
        check_multi_shift_lift(&cert)?;
        check_multi_shift_interval_consistency(&cert, &rat(1, 4), 16)?;
        Ok(())
    }

    #[test]
    fn verifies_p4_three_shift_double_cancellation() -> Result<(), Box<dyn std::error::Error>> {
        // j = 2, m = 1, shifts (1, 1), (2, -26), (3, 100):
        // Both C_2 = 0 and C_3 = 0, so K_4(r) = r * V_4(t) + C_4 * L_1(r) with dilog_coeff = 0.
        // Build exact V_2, V_3, V_4 for the verified weights (1, -26, 100):
        // V_2(t) = 1 - (7/1) t + (54/3 = 18) t^2 - 20 t^3 + 8 t^4.
        // Check:
        //   V_2 = 1*(2) - 26*(1/6 + t/3 - 2t^2/9) + 100*(1/30 + t/60 + 11t^2/90 - t^3/5 + 2t^4/25)
        //       = (2 - 13/3 + 10/3) + (-26/3 + 5/3) t + (52/9 + 110/9) t^2 - 20 t^3 + 8 t^4
        //       = 1 - 7 t + 18 t^2 - 20 t^3 + 8 t^4.
        // Note V_2(1) = 1 - 7 + 18 - 20 + 8 = 0 => C_3 = 0.
        // (1 - 2t) V_2(t) = 1 - 9 t + 32 t^2 - 56 t^3 + 48 t^4 - 16 t^5
        //                 = (1 - t) * (1 - 8 t + 24 t^2 - 32 t^3 + 16 t^4)
        // => V_3(t) = 1 - 4 t + 8 t^2 - 8 t^3 + (16/5) t^4.
        // V_3(1) = 1 - 4 + 8 - 8 + 16/5 = 1/5 => C_4 = -1/5.
        // (1 - 2t) V_3(t) + 1/5 = 6/5 - 6 t + 16 t^2 - 24 t^3 + (96/5) t^4 - (32/5) t^5
        //                       = (1 - t) * (6/5 - (24/5) t + (56/5) t^2 - (64/5) t^3 + (32/5) t^4)
        // => V_4(t) = 6/5 - (12/5) t + (56/15) t^2 - (16/5) t^3 + (32/25) t^4.
        let v2 = vec![rat(1, 1), rat(-7, 1), rat(18, 1), rat(-20, 1), rat(8, 1)];
        let v3 = vec![rat(1, 1), rat(-4, 1), rat(8, 1), rat(-8, 1), rat(16, 5)];
        let v4 = vec![
            rat(6, 5),
            rat(-12, 5),
            rat(56, 15),
            rat(-16, 5),
            rat(32, 25),
        ];
        let cert = MultiShiftLiftCert {
            j: 2,
            m: 1,
            power: 4,
            terms: vec![
                ShiftTerm {
                    d: 1,
                    weight: rat(1, 1),
                },
                ShiftTerm {
                    d: 2,
                    weight: rat(-26, 1),
                },
                ShiftTerm {
                    d: 3,
                    weight: rat(100, 1),
                },
            ],
            steps: vec![
                LiftStepWitness {
                    poly: v2,
                    log_coeff: rat(0, 1),
                },
                LiftStepWitness {
                    poly: v3,
                    log_coeff: rat(0, 1),
                },
                LiftStepWitness {
                    poly: v4.clone(),
                    log_coeff: rat(-1, 5),
                },
            ],
            rat_poly: v4,
            log_coeff: rat(-1, 5),
            dilog_coeff: rat(0, 1),
        };
        check_multi_shift_lift(&cert)?;
        check_multi_shift_interval_consistency(&cert, &rat(1, 3), 20)?;
        Ok(())
    }

    #[test]
    fn rejects_mutated_witnesses_uncanceled_log_and_branch_violations() {
        let base = p3_multishift_cert();

        // Mutated V polynomial.
        let mut bad_v = base.clone();
        bad_v.steps[1].poly[0] += rat(1, 1);
        bad_v.rat_poly[0] += rat(1, 1);
        assert_eq!(
            check_multi_shift_lift(&bad_v),
            Err(FussCatalanError::StepIdentityMismatch { step: 3 })
        );

        // Mutated C logarithm coefficient.
        let mut bad_c = base.clone();
        bad_c.steps[1].log_coeff += rat(1, 3);
        bad_c.log_coeff += rat(1, 3);
        assert_eq!(
            check_multi_shift_lift(&bad_c),
            Err(FussCatalanError::StepIdentityMismatch { step: 3 })
        );

        // Non-canceling L(r) at s = 2 claimed as dilog_coeff = 0 for p = 3.
        let bad_dilog = MultiShiftLiftCert {
            j: 2,
            m: 1,
            power: 3,
            terms: vec![ShiftTerm {
                d: 1,
                weight: rat(1, 1),
            }],
            steps: vec![
                LiftStepWitness {
                    poly: vec![rat(2, 1)],
                    log_coeff: rat(-1, 1),
                },
                LiftStepWitness {
                    poly: vec![rat(4, 1)],
                    log_coeff: rat(-2, 1),
                },
            ],
            rat_poly: vec![rat(4, 1)],
            log_coeff: rat(-2, 1),
            dilog_coeff: rat(0, 1),
        };
        assert_eq!(
            check_multi_shift_lift(&bad_dilog),
            Err(FussCatalanError::ClosedFormMismatch)
        );

        // Non-canceling L(r) at s = 2 inside a p = 4 chain must be rejected as UncanceledLogResidue.
        let uncanceled_p4 = MultiShiftLiftCert {
            j: 2,
            m: 1,
            power: 4,
            terms: vec![ShiftTerm {
                d: 1,
                weight: rat(1, 1),
            }],
            steps: vec![
                LiftStepWitness {
                    poly: vec![rat(2, 1)],
                    log_coeff: rat(-1, 1),
                },
                LiftStepWitness {
                    poly: vec![rat(4, 1)],
                    log_coeff: rat(-2, 1),
                },
                LiftStepWitness {
                    poly: vec![rat(8, 1)],
                    log_coeff: rat(-4, 1),
                },
            ],
            rat_poly: vec![rat(8, 1)],
            log_coeff: rat(-4, 1),
            dilog_coeff: rat(-2, 1),
        };
        assert_eq!(
            check_multi_shift_lift(&uncanceled_p4),
            Err(FussCatalanError::UncanceledLogResidue { step: 2 })
        );

        // Evaluation point r = 1/2 is on the branch boundary r^1 == 1/2 (not strictly inside).
        assert_eq!(
            check_multi_shift_interval_consistency(&base, &rat(1, 2), 16),
            Err(FussCatalanError::OutOfSmallBranch)
        );

        // Residue mismatch: for j = 3, m = 2, shifts d = 1 (a = 1) and d = 2 (a = 2) cannot mix.
        let mixed_residue = MultiShiftLiftCert {
            j: 3,
            m: 2,
            power: 2,
            terms: vec![
                ShiftTerm {
                    d: 1,
                    weight: rat(1, 1),
                },
                ShiftTerm {
                    d: 2,
                    weight: rat(1, 1),
                },
            ],
            steps: vec![LiftStepWitness {
                poly: vec![rat(0, 1), rat(0, 1)],
                log_coeff: rat(0, 1),
            }],
            rat_poly: vec![rat(0, 1), rat(0, 1)],
            log_coeff: rat(0, 1),
            dilog_coeff: rat(0, 1),
        };
        assert_eq!(
            check_multi_shift_lift(&mixed_residue),
            Err(FussCatalanError::ResidueMismatch {
                expected: 1,
                got: 2,
                shift: 2,
            })
        );
    }
}
