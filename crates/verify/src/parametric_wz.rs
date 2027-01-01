//! Exact pure-Rust verifier for parametric Wilf-Zeilberger (WZ) certificates.
//!
//! A parametric WZ certificate proves a telescoping identity
//! `F(n + 1, k; a) - F(n, k; a) = G(n, k + 1; a) - G(n, k; a)`
//! over the infinite grid `n >= n_start`, `k >= k_start` and the continuous
//! parameter orthant `a_i >= a_{i,min}` (or `a_i > a_{i,min}` when `strict_pos`
//! is set), together with uniform vertical geometric contraction and horizontal
//! boundary decay so that
//! `sum_{k >= k_start} F(n_start, k; a) = sum_{n >= n_start} G(n, k_start; a)`.
//!
//! All checks use exact multivariate rational polynomial arithmetic over
//! `Q[n, k, a_1, ..., a_s]` (`1 <= s <= 6`) with hard degree and monomial caps.

use expr::{Expr, Monomial, Poly, PolyError, PolyLimits};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

/// Maximum number of symbolic parameters allowed in a parametric WZ certificate.
pub const MAX_PARAMS: usize = 6;

/// Default polynomial degree cap for parametric WZ verification.
pub const DEFAULT_MAX_DEGREE: u32 = 36;

/// Default polynomial monomial cap for parametric WZ verification.
pub const DEFAULT_MAX_MONOMIALS: usize = 50_000;

/// Maximum bit width accepted for rational scalar parameters (`param_mins`, `rho`, `rho_k`).
const MAX_SCALAR_BITS: u64 = 256;

/// Default `PolyLimits` used by [`verify_parametric_wz`] and [`verify_coupled_parametric_wz`].
pub const fn default_wz_poly_limits() -> PolyLimits {
    PolyLimits {
        max_degree: DEFAULT_MAX_DEGREE,
        max_monomials: DEFAULT_MAX_MONOMIALS,
    }
}

/// Strategy certifying that `G(n, K; a) -> 0` as `K -> infinity` and that
/// `sum_{k >= k_start} |F(n, k; a)| < infinity` for all `n >= n_start`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HorizontalDecay {
    /// Uniform geometric decay `|R_k(n, k; a)| <= rho_k < 1` for all `n >= n_start`, `k >= k0`.
    Geometric { k0: usize, rho_k: BigRational },
    /// Polynomial/Raabe decay in `k` of order at least `min_deg_gap >= 1` for `G(n, k; a)`
    /// and at least `2` for `F(n, k; a)`.
    Polynomial { k0: usize, min_deg_gap: u32 },
}

/// Certificate for a parametric hypergeometric WZ pair `(F, G)` with kernel `H(n, k; a)`:
/// - `H(n + 1, k; a) / H(n, k; a) = rn_num / rn_den`
/// - `H(n, k + 1; a) / H(n, k; a) = rk_num / rk_den`
/// - `F(n, k; a) = H(n, k; a) * f_mult_num / f_mult_den`
/// - `G(n, k; a) = H(n, k; a) * g_mult_num / g_mult_den`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParametricWzCert {
    pub params: Vec<String>,
    pub param_mins: Vec<BigRational>,
    pub strict_pos: bool,
    pub rn_num: Expr,
    pub rn_den: Expr,
    pub rk_num: Expr,
    pub rk_den: Expr,
    pub f_mult_num: Expr,
    pub f_mult_den: Expr,
    pub g_mult_num: Expr,
    pub g_mult_den: Expr,
    pub n_start: usize,
    pub k_start: usize,
    pub n_contraction_start: usize,
    pub rho: BigRational,
    pub horizontal_decay: HorizontalDecay,
    pub seed_label: String,
    pub f0_num: Option<Expr>,
    pub f0_den: Option<Expr>,
    pub g0_num: Option<Expr>,
    pub g0_den: Option<Expr>,
}

/// Finite-rank (`r in 1..=3`) coupled parametric WZ certificate where
/// `F(n, k; a) = H(n, k; a) * (sum_{j=0}^{r-1} p_j(n; a) * k^j) / f_mult_den(n, k; a)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoupledParametricWzCert {
    pub params: Vec<String>,
    pub param_mins: Vec<BigRational>,
    pub strict_pos: bool,
    pub rn_num: Expr,
    pub rn_den: Expr,
    pub rk_num: Expr,
    pub rk_den: Expr,
    pub state_polys: Vec<Expr>,
    pub f_mult_den: Expr,
    pub g_mult_num: Expr,
    pub g_mult_den: Expr,
    pub n_start: usize,
    pub k_start: usize,
    pub n_contraction_start: usize,
    pub rho: BigRational,
    pub horizontal_decay: HorizontalDecay,
    pub seed_label: String,
    pub f0_num: Option<Expr>,
    pub f0_den: Option<Expr>,
    pub g0_num: Option<Expr>,
    pub g0_den: Option<Expr>,
}

/// Certified sign of a polynomial over the entire parameter and index domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DomainSign {
    Positive,
    Negative,
}

/// Summary of the verified horizontal decay mechanism.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifiedHorizontalDecay {
    Geometric {
        k0: usize,
        rho_k: BigRational,
    },
    SuperExponential {
        k0: usize,
        rk_deg_gap: u32,
    },
    LeadingRatioGeometric {
        k0: usize,
    },
    Polynomial {
        k0: usize,
        min_deg_gap: u32,
        g_gap: i64,
        f_gap: i64,
    },
}

/// Structured output returned when a parametric WZ certificate passes all guards.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParametricWzVerdict {
    pub seed_label: String,
    pub params: Vec<String>,
    pub param_mins: Vec<BigRational>,
    pub strict_pos: bool,
    pub n_start: usize,
    pub k_start: usize,
    pub n_contraction_start: usize,
    pub rho: BigRational,
    pub rank: usize,
    pub horizontal_decay: VerifiedHorizontalDecay,
    pub boundary_f0_checked: bool,
    pub boundary_g0_checked: bool,
}

/// Failure modes for parametric WZ certificate verification.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum ParametricWzError {
    #[error("invalid parameter list: {0}")]
    InvalidParams(String),
    #[error("invalid parameter lower bound for '{param}': {reason}")]
    InvalidParamMin { param: String, reason: String },
    #[error("undeclared or disallowed variable '{var}' in {field}")]
    DisallowedVariable { field: &'static str, var: String },
    #[error("polynomial conversion error in {field}: {source}")]
    Poly {
        field: &'static str,
        #[source]
        source: PolyError,
    },
    #[error("hypergeometric kernel compatibility R_n(n,k)*R_k(n+1,k) = R_k(n,k)*R_n(n,k+1) failed")]
    IncompatibleKernelRatios,
    #[error("exact WZ telescoping identity failed to vanish identically in Q[n, k, a]")]
    TelescopingIdentityFailed,
    #[error("denominator '{field}' is not certified pole-free on the domain")]
    DomainPositivityFailed { field: &'static str },
    #[error("invalid contraction parameters: {0}")]
    InvalidContraction(String),
    #[error("uniform vertical contraction |R_n| <= rho failed on n >= {n0}, k >= {k0}")]
    VerticalContractionFailed { n0: usize, k0: usize },
    #[error("horizontal decay guard failed: {0}")]
    HorizontalDecayFailed(String),
    #[error("boundary specialization check failed for {field}: {reason}")]
    BoundarySpecializationFailed { field: &'static str, reason: String },
    #[error("invalid coupled rank {0}: expected 1..=3")]
    InvalidCoupledRank(usize),
}

// ---------------------------------------------------------------------------
// Exact multivariate polynomial helpers over Q[n, k, a_1, ..., a_s]
// ---------------------------------------------------------------------------

fn rat_from_usize(v: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn rat_from_i64(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn scalar_bits_ok(q: &BigRational) -> bool {
    q.denom().is_positive() && q.numer().bits().max(q.denom().bits()) <= MAX_SCALAR_BITS
}

/// Substitute variables in `poly` according to `subs` under strict DoS limits.
/// Variables absent from `subs` remain unchanged.
pub fn poly_substitute(
    poly: &Poly,
    subs: &BTreeMap<String, Poly>,
    limits: PolyLimits,
) -> Result<Poly, PolyError> {
    if poly.is_zero() || subs.is_empty() {
        return Ok(poly.clone());
    }

    // Precompute powers of each substituted variable up to its max exponent in `poly`.
    let mut max_exp: BTreeMap<&str, u32> = BTreeMap::new();
    for m in poly.terms().keys() {
        for (var, &exp) in m.powers() {
            if subs.contains_key(var) {
                let entry = max_exp.entry(var.as_str()).or_insert(0);
                if exp > *entry {
                    *entry = exp;
                }
            }
        }
    }

    let mut pow_cache: BTreeMap<&str, Vec<Poly>> = BTreeMap::new();
    for (var, max_e) in max_exp {
        let Some(base) = subs.get(var) else {
            continue;
        };
        let mut powers = Vec::with_capacity(usize::try_from(max_e).unwrap_or(0).saturating_add(1));
        powers.push(Poly::one());
        if max_e >= 1 {
            powers.push(base.clone());
            for _ in 2..=max_e {
                let Some(prev) = powers.last() else {
                    break;
                };
                let next = prev.mul(base, limits)?;
                powers.push(next);
            }
        }
        pow_cache.insert(var, powers);
    }

    let mut acc = Poly::zero();
    for (m, coeff) in poly.terms() {
        let mut term = Poly::constant(coeff.clone());
        for (var, &exp) in m.powers() {
            let factor = if let Some(powers) = pow_cache.get(var.as_str()) {
                let idx = usize::try_from(exp)
                    .map_err(|_| PolyError::DegreeLimitExceeded(exp, limits.max_degree))?;
                powers
                    .get(idx)
                    .cloned()
                    .ok_or(PolyError::DegreeLimitExceeded(exp, limits.max_degree))?
            } else {
                Poly::var(var.clone()).pow(exp, limits)?
            };
            term = term.mul(&factor, limits)?;
        }
        acc = acc.add(&term, limits)?;
    }
    Ok(acc)
}

/// Shift a single variable `var -> var + delta`.
pub fn poly_shift_var(
    poly: &Poly,
    var: &str,
    delta: &BigRational,
    limits: PolyLimits,
) -> Result<Poly, PolyError> {
    if delta.is_zero() || poly.is_zero() {
        return Ok(poly.clone());
    }
    let shifted = Poly::var(var).add(&Poly::constant(delta.clone()), limits)?;
    let mut subs = BTreeMap::new();
    subs.insert(var.to_string(), shifted);
    poly_substitute(poly, &subs, limits)
}

/// Substitute `n -> n + n_base`, `k -> k + k_base`, and `a_i -> a_i + param_mins[i]`.
fn poly_shift_domain(
    poly: &Poly,
    n_base: usize,
    k_base: usize,
    params: &[String],
    param_mins: &[BigRational],
    limits: PolyLimits,
) -> Result<Poly, PolyError> {
    let mut subs = BTreeMap::new();
    if n_base > 0 {
        subs.insert(
            "n".to_string(),
            Poly::var("n").add(&Poly::constant(rat_from_usize(n_base)), limits)?,
        );
    }
    if k_base > 0 {
        subs.insert(
            "k".to_string(),
            Poly::var("k").add(&Poly::constant(rat_from_usize(k_base)), limits)?,
        );
    }
    for (p, min_val) in params.iter().zip(param_mins.iter()) {
        if !min_val.is_zero() {
            subs.insert(
                p.clone(),
                Poly::var(p.clone()).add(&Poly::constant(min_val.clone()), limits)?,
            );
        }
    }
    poly_substitute(poly, &subs, limits)
}

/// Degree of `poly` in a single variable `var`, or `None` if `poly` is identically zero.
pub fn poly_degree_in(poly: &Poly, var: &str) -> Option<u32> {
    if poly.is_zero() {
        return None;
    }
    let max_d = poly
        .terms()
        .keys()
        .map(|m| m.powers().get(var).copied().unwrap_or(0))
        .max()
        .unwrap_or(0);
    Some(max_d)
}

/// Extract the coefficient polynomial of `var^deg` in `poly` (in the remaining variables).
pub fn poly_coeff_in(poly: &Poly, var: &str, deg: u32) -> Poly {
    let mut out = BTreeMap::new();
    for (m, c) in poly.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0);
        if e == deg {
            let mut rest = m.powers().clone();
            rest.remove(var);
            let stripped = Monomial::from_powers(rest);
            let entry = out.entry(stripped).or_insert_with(BigRational::zero);
            *entry += c;
        }
    }
    Poly::from_terms(out)
}

/// Extract the leading coefficient polynomial with respect to `var`.
pub fn poly_leading_coeff_in(poly: &Poly, var: &str) -> Poly {
    match poly_degree_in(poly, var) {
        Some(d) => poly_coeff_in(poly, var, d),
        None => Poly::zero(),
    }
}

/// Return the constant term of `poly`.
fn poly_constant_term(poly: &Poly) -> BigRational {
    poly.terms()
        .get(&Monomial::one())
        .cloned()
        .unwrap_or_else(BigRational::zero)
}

/// Return `true` iff every coefficient of `poly` is nonnegative.
fn poly_all_coeffs_nonneg(poly: &Poly) -> bool {
    poly.terms().values().all(|c| !c.is_negative())
}

/// Certify that `shifted_poly(u_n, u_k, u_1, ..., u_s)` has a strict constant sign
/// over `u_n >= 0`, `u_k >= 0`, and `u_i >= 0` (or `u_i > 0` when `strict_pos` is true).
///
/// Soundness:
/// - If all coefficients are `>= 0` and the constant term is `> 0`, then `P > 0` on the
///   entire closed orthant `u >= 0`.
/// - When `strict_pos` is true (`u_i > 0` for every parameter `a_i`), any positive term
///   whose monomial contains neither `"n"` nor `"k"` is strictly positive even at `u_n = u_k = 0`.
/// - Symmetrically for strictly negative polynomials.
fn strict_domain_sign(shifted_poly: &Poly, strict_pos: bool) -> Option<DomainSign> {
    if shifted_poly.is_zero() {
        return None;
    }
    let all_pos = shifted_poly.terms().values().all(Signed::is_positive);
    let all_neg = shifted_poly.terms().values().all(Signed::is_negative);
    let const_term = poly_constant_term(shifted_poly);

    if all_pos {
        if const_term.is_positive() {
            return Some(DomainSign::Positive);
        }
        if strict_pos
            && shifted_poly.terms().iter().any(|(m, c)| {
                c.is_positive() && !m.powers().contains_key("n") && !m.powers().contains_key("k")
            })
        {
            return Some(DomainSign::Positive);
        }
        return None;
    }

    if all_neg {
        if const_term.is_negative() {
            return Some(DomainSign::Negative);
        }
        if strict_pos
            && shifted_poly.terms().iter().any(|(m, c)| {
                c.is_negative() && !m.powers().contains_key("n") && !m.powers().contains_key("k")
            })
        {
            return Some(DomainSign::Negative);
        }
        return None;
    }

    None
}

fn check_expr_vars(
    expr: &Expr,
    allowed: &BTreeSet<String>,
    field: &'static str,
) -> Result<(), ParametricWzError> {
    for v in expr.free_vars() {
        if !allowed.contains(&v) {
            return Err(ParametricWzError::DisallowedVariable { field, var: v });
        }
    }
    Ok(())
}

fn expr_to_poly_checked(
    expr: &Expr,
    allowed: &BTreeSet<String>,
    field: &'static str,
    limits: PolyLimits,
) -> Result<Poly, ParametricWzError> {
    check_expr_vars(expr, allowed, field)?;
    Poly::from_expr(expr, limits).map_err(|source| ParametricWzError::Poly { field, source })
}

// ---------------------------------------------------------------------------
// Core verification engine
// ---------------------------------------------------------------------------

struct CoreInput<'a> {
    params: &'a [String],
    param_mins: &'a [BigRational],
    strict_pos: bool,
    rn_num: &'a Expr,
    rn_den: &'a Expr,
    rk_num: &'a Expr,
    rk_den: &'a Expr,
    f_mult_num_poly: Poly,
    f_mult_den: &'a Expr,
    g_mult_num: &'a Expr,
    g_mult_den: &'a Expr,
    n_start: usize,
    k_start: usize,
    n_contraction_start: usize,
    rho: &'a BigRational,
    horizontal_decay: &'a HorizontalDecay,
    seed_label: &'a str,
    f0_num: Option<&'a Expr>,
    f0_den: Option<&'a Expr>,
    g0_num: Option<&'a Expr>,
    g0_den: Option<&'a Expr>,
    rank: usize,
}

fn validate_params(
    params: &[String],
    param_mins: &[BigRational],
) -> Result<BTreeSet<String>, ParametricWzError> {
    if params.is_empty() {
        return Err(ParametricWzError::InvalidParams(
            "at least one symbolic parameter is required".to_string(),
        ));
    }
    if params.len() > MAX_PARAMS {
        return Err(ParametricWzError::InvalidParams(format!(
            "parameter count {} exceeds maximum {}",
            params.len(),
            MAX_PARAMS
        )));
    }
    if params.len() != param_mins.len() {
        return Err(ParametricWzError::InvalidParams(format!(
            "params length {} does not match param_mins length {}",
            params.len(),
            param_mins.len()
        )));
    }

    let mut seen = BTreeSet::new();
    for (p, min_val) in params.iter().zip(param_mins.iter()) {
        if p.is_empty() {
            return Err(ParametricWzError::InvalidParams(
                "parameter name cannot be empty".to_string(),
            ));
        }
        if p == "n" || p == "k" {
            return Err(ParametricWzError::InvalidParams(format!(
                "variable '{p}' is reserved for summation indices"
            )));
        }
        if !seen.insert(p.clone()) {
            return Err(ParametricWzError::InvalidParams(format!(
                "duplicate parameter name '{p}'"
            )));
        }
        if !scalar_bits_ok(min_val) {
            return Err(ParametricWzError::InvalidParamMin {
                param: p.clone(),
                reason: "rational exceeds bit-size limit".to_string(),
            });
        }
        if min_val.is_negative() {
            return Err(ParametricWzError::InvalidParamMin {
                param: p.clone(),
                reason: format!("lower bound {min_val} must be >= 0"),
            });
        }
    }
    Ok(seen)
}

fn verify_core(
    input: CoreInput<'_>,
    param_set: &BTreeSet<String>,
    limits: PolyLimits,
) -> Result<ParametricWzVerdict, ParametricWzError> {
    let mut allowed_all = param_set.clone();
    allowed_all.insert("n".to_string());
    allowed_all.insert("k".to_string());

    // (a) Variable hygiene and exact polynomial conversion.
    let rn_num = expr_to_poly_checked(input.rn_num, &allowed_all, "rn_num", limits)?;
    let rn_den = expr_to_poly_checked(input.rn_den, &allowed_all, "rn_den", limits)?;
    let rk_num = expr_to_poly_checked(input.rk_num, &allowed_all, "rk_num", limits)?;
    let rk_den = expr_to_poly_checked(input.rk_den, &allowed_all, "rk_den", limits)?;
    let f_num = input.f_mult_num_poly;
    let f_den = expr_to_poly_checked(input.f_mult_den, &allowed_all, "f_mult_den", limits)?;
    let g_num = expr_to_poly_checked(input.g_mult_num, &allowed_all, "g_mult_num", limits)?;
    let g_den = expr_to_poly_checked(input.g_mult_den, &allowed_all, "g_mult_den", limits)?;

    let one = BigRational::one();

    // Precompute shifted polynomials needed for guards (b) and (c).
    let f_num_n1 =
        poly_shift_var(&f_num, "n", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "f_mult_num(n+1,k)",
            source,
        })?;
    let f_den_n1 =
        poly_shift_var(&f_den, "n", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "f_mult_den(n+1,k)",
            source,
        })?;
    let g_num_k1 =
        poly_shift_var(&g_num, "k", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "g_mult_num(n,k+1)",
            source,
        })?;
    let g_den_k1 =
        poly_shift_var(&g_den, "k", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "g_mult_den(n,k+1)",
            source,
        })?;

    // (c) Domain positivity guard on all denominators over n >= n_start, k >= k_start, a >=/> a_min.
    let rn_den_sign = check_denom_pole_free(
        &rn_den,
        "rn_den",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;
    let rk_den_sign = check_denom_pole_free(
        &rk_den,
        "rk_den",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;
    let _f_den_sign = check_denom_pole_free(
        &f_den,
        "f_mult_den",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;
    let _f_den_n1_sign = check_denom_pole_free(
        &f_den_n1,
        "f_mult_den(n+1,k)",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;
    let _g_den_sign = check_denom_pole_free(
        &g_den,
        "g_mult_den",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;
    let _g_den_k1_sign = check_denom_pole_free(
        &g_den_k1,
        "g_mult_den(n,k+1)",
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;

    // (b1) Hypergeometric kernel compatibility: R_n(n, k) * R_k(n+1, k) = R_k(n, k) * R_n(n, k+1).
    verify_kernel_compatibility(&rn_num, &rn_den, &rk_num, &rk_den, limits)?;

    // (b2) Exact telescoping identity:
    // R_n(n, k) * f(n+1, k) - f(n, k) - (R_k(n, k) * g(n, k+1) - g(n, k)) == 0 in Q[n, k, a].
    verify_telescoping_identity(
        &rn_num, &rn_den, &rk_num, &rk_den, &f_num, &f_den, &f_num_n1, &f_den_n1, &g_num, &g_den,
        &g_num_k1, &g_den_k1, limits,
    )?;

    // (d) Uniform vertical geometric contraction: |R_n(n, k; a)| <= rho < 1 for n >= N_0, k >= k_start.
    verify_vertical_contraction(
        &rn_num,
        &rn_den,
        rn_den_sign,
        input.n_start,
        input.k_start,
        input.n_contraction_start,
        input.rho,
        input.params,
        input.param_mins,
        limits,
    )?;

    // (e) Horizontal decay guard: G(n, K; a) -> 0 as K -> inf and F(n, k; a) summable in k.
    let verified_decay = verify_horizontal_decay(
        input.horizontal_decay,
        &rk_num,
        &rk_den,
        rk_den_sign,
        &f_num,
        &f_den,
        &g_num,
        &g_den,
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        limits,
    )?;

    // Optional exact boundary specialization checks at n = n_start and k = k_start.
    let boundary_f0_checked = verify_boundary_f0(
        input.f0_num,
        input.f0_den,
        &f_num,
        &f_den,
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        param_set,
        limits,
    )?;
    let boundary_g0_checked = verify_boundary_g0(
        input.g0_num,
        input.g0_den,
        &g_num,
        &g_den,
        input.n_start,
        input.k_start,
        input.params,
        input.param_mins,
        input.strict_pos,
        param_set,
        limits,
    )?;

    Ok(ParametricWzVerdict {
        seed_label: input.seed_label.to_string(),
        params: input.params.to_vec(),
        param_mins: input.param_mins.to_vec(),
        strict_pos: input.strict_pos,
        n_start: input.n_start,
        k_start: input.k_start,
        n_contraction_start: input.n_contraction_start,
        rho: input.rho.clone(),
        rank: input.rank,
        horizontal_decay: verified_decay,
        boundary_f0_checked,
        boundary_g0_checked,
    })
}

#[allow(clippy::too_many_arguments)]
fn check_denom_pole_free(
    poly: &Poly,
    field: &'static str,
    n_base: usize,
    k_base: usize,
    params: &[String],
    param_mins: &[BigRational],
    strict_pos: bool,
    limits: PolyLimits,
) -> Result<DomainSign, ParametricWzError> {
    let shifted = poly_shift_domain(poly, n_base, k_base, params, param_mins, limits)
        .map_err(|source| ParametricWzError::Poly { field, source })?;
    strict_domain_sign(&shifted, strict_pos)
        .ok_or(ParametricWzError::DomainPositivityFailed { field })
}

fn verify_kernel_compatibility(
    rn_num: &Poly,
    rn_den: &Poly,
    rk_num: &Poly,
    rk_den: &Poly,
    limits: PolyLimits,
) -> Result<(), ParametricWzError> {
    let one = BigRational::one();
    let rk_num_n1 =
        poly_shift_var(rk_num, "n", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "rk_num(n+1,k)",
            source,
        })?;
    let rk_den_n1 =
        poly_shift_var(rk_den, "n", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "rk_den(n+1,k)",
            source,
        })?;
    let rn_num_k1 =
        poly_shift_var(rn_num, "k", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "rn_num(n,k+1)",
            source,
        })?;
    let rn_den_k1 =
        poly_shift_var(rn_den, "k", &one, limits).map_err(|source| ParametricWzError::Poly {
            field: "rn_den(n,k+1)",
            source,
        })?;

    let lhs = rn_num
        .mul(&rk_num_n1, limits)
        .and_then(|p| p.mul(rk_den, limits))
        .and_then(|p| p.mul(&rn_den_k1, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "kernel_compatibility_lhs",
            source,
        })?;
    let rhs = rk_num
        .mul(&rn_num_k1, limits)
        .and_then(|p| p.mul(rn_den, limits))
        .and_then(|p| p.mul(&rk_den_n1, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "kernel_compatibility_rhs",
            source,
        })?;
    let diff = lhs
        .sub(&rhs, limits)
        .map_err(|source| ParametricWzError::Poly {
            field: "kernel_compatibility_diff",
            source,
        })?;
    if !diff.is_zero() {
        return Err(ParametricWzError::IncompatibleKernelRatios);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_telescoping_identity(
    rn_num: &Poly,
    rn_den: &Poly,
    rk_num: &Poly,
    rk_den: &Poly,
    f_num: &Poly,
    f_den: &Poly,
    f_num_n1: &Poly,
    f_den_n1: &Poly,
    g_num: &Poly,
    g_den: &Poly,
    g_num_k1: &Poly,
    g_den_k1: &Poly,
    limits: PolyLimits,
) -> Result<(), ParametricWzError> {
    // LHS = R_n * f(n+1, k) - f(n, k) = a_num / a_den
    let a_term1 = rn_num
        .mul(f_num_n1, limits)
        .and_then(|p| p.mul(f_den, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_lhs_term1",
            source,
        })?;
    let a_term2 = f_num
        .mul(rn_den, limits)
        .and_then(|p| p.mul(f_den_n1, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_lhs_term2",
            source,
        })?;
    let a_num = a_term1
        .sub(&a_term2, limits)
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_lhs_num",
            source,
        })?;
    let a_den = rn_den
        .mul(f_den_n1, limits)
        .and_then(|p| p.mul(f_den, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_lhs_den",
            source,
        })?;

    // RHS = R_k * g(n, k+1) - g(n, k) = b_num / b_den
    let b_term1 = rk_num
        .mul(g_num_k1, limits)
        .and_then(|p| p.mul(g_den, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_rhs_term1",
            source,
        })?;
    let b_term2 = g_num
        .mul(rk_den, limits)
        .and_then(|p| p.mul(g_den_k1, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_rhs_term2",
            source,
        })?;
    let b_num = b_term1
        .sub(&b_term2, limits)
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_rhs_num",
            source,
        })?;
    let b_den = rk_den
        .mul(g_den_k1, limits)
        .and_then(|p| p.mul(g_den, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_rhs_den",
            source,
        })?;

    let cleared = a_num
        .mul(&b_den, limits)
        .and_then(|p| p.sub(&b_num.mul(&a_den, limits)?, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "telescoping_cleared",
            source,
        })?;

    if !cleared.is_zero() {
        return Err(ParametricWzError::TelescopingIdentityFailed);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_vertical_contraction(
    rn_num: &Poly,
    rn_den: &Poly,
    rn_den_sign: DomainSign,
    n_start: usize,
    k_start: usize,
    n_contraction_start: usize,
    rho: &BigRational,
    params: &[String],
    param_mins: &[BigRational],
    limits: PolyLimits,
) -> Result<(), ParametricWzError> {
    if n_contraction_start < n_start {
        return Err(ParametricWzError::InvalidContraction(format!(
            "n_contraction_start ({n_contraction_start}) must be >= n_start ({n_start})"
        )));
    }
    if !scalar_bits_ok(rho) {
        return Err(ParametricWzError::InvalidContraction(
            "rho exceeds rational bit-size limit".to_string(),
        ));
    }
    if !rho.is_positive() || *rho >= BigRational::one() {
        return Err(ParametricWzError::InvalidContraction(format!(
            "rho ({rho}) must satisfy 0 < rho < 1"
        )));
    }

    let signed_den = match rn_den_sign {
        DomainSign::Positive => rn_den.clone(),
        DomainSign::Negative => rn_den.neg(),
    };
    let scaled_den = signed_den.scale(rho);
    let upper = scaled_den
        .sub(rn_num, limits)
        .map_err(|source| ParametricWzError::Poly {
            field: "vertical_contraction_upper",
            source,
        })?;
    let lower = scaled_den
        .add(rn_num, limits)
        .map_err(|source| ParametricWzError::Poly {
            field: "vertical_contraction_lower",
            source,
        })?;

    let upper_shifted = poly_shift_domain(
        &upper,
        n_contraction_start,
        k_start,
        params,
        param_mins,
        limits,
    )
    .map_err(|source| ParametricWzError::Poly {
        field: "vertical_contraction_upper_shifted",
        source,
    })?;
    let lower_shifted = poly_shift_domain(
        &lower,
        n_contraction_start,
        k_start,
        params,
        param_mins,
        limits,
    )
    .map_err(|source| ParametricWzError::Poly {
        field: "vertical_contraction_lower_shifted",
        source,
    })?;

    if !poly_all_coeffs_nonneg(&upper_shifted) || !poly_all_coeffs_nonneg(&lower_shifted) {
        return Err(ParametricWzError::VerticalContractionFailed {
            n0: n_contraction_start,
            k0: k_start,
        });
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_horizontal_decay(
    decay: &HorizontalDecay,
    rk_num: &Poly,
    rk_den: &Poly,
    rk_den_sign: DomainSign,
    f_num: &Poly,
    f_den: &Poly,
    g_num: &Poly,
    g_den: &Poly,
    n_start: usize,
    k_start: usize,
    params: &[String],
    param_mins: &[BigRational],
    strict_pos: bool,
    limits: PolyLimits,
) -> Result<VerifiedHorizontalDecay, ParametricWzError> {
    match decay {
        HorizontalDecay::Geometric { k0, rho_k } => {
            if *k0 < k_start {
                return Err(ParametricWzError::HorizontalDecayFailed(format!(
                    "geometric k0 ({k0}) must be >= k_start ({k_start})"
                )));
            }
            if !scalar_bits_ok(rho_k) || !rho_k.is_positive() || *rho_k >= BigRational::one() {
                return Err(ParametricWzError::HorizontalDecayFailed(format!(
                    "rho_k ({rho_k}) must satisfy 0 < rho_k < 1"
                )));
            }
            let signed_rk_den = match rk_den_sign {
                DomainSign::Positive => rk_den.clone(),
                DomainSign::Negative => rk_den.neg(),
            };
            let scaled_den = signed_rk_den.scale(rho_k);
            let upper =
                scaled_den
                    .sub(rk_num, limits)
                    .map_err(|source| ParametricWzError::Poly {
                        field: "horizontal_contraction_upper",
                        source,
                    })?;
            let lower =
                scaled_den
                    .add(rk_num, limits)
                    .map_err(|source| ParametricWzError::Poly {
                        field: "horizontal_contraction_lower",
                        source,
                    })?;
            let upper_shifted = poly_shift_domain(&upper, n_start, *k0, params, param_mins, limits)
                .map_err(|source| ParametricWzError::Poly {
                    field: "horizontal_contraction_upper_shifted",
                    source,
                })?;
            let lower_shifted = poly_shift_domain(&lower, n_start, *k0, params, param_mins, limits)
                .map_err(|source| ParametricWzError::Poly {
                    field: "horizontal_contraction_lower_shifted",
                    source,
                })?;
            if !poly_all_coeffs_nonneg(&upper_shifted) || !poly_all_coeffs_nonneg(&lower_shifted) {
                return Err(ParametricWzError::HorizontalDecayFailed(format!(
                    "uniform horizontal contraction |R_k| <= {rho_k} failed for n >= {n_start}, k >= {k0}"
                )));
            }
            Ok(VerifiedHorizontalDecay::Geometric {
                k0: *k0,
                rho_k: rho_k.clone(),
            })
        }
        HorizontalDecay::Polynomial { k0, min_deg_gap } => {
            if *k0 < k_start {
                return Err(ParametricWzError::HorizontalDecayFailed(format!(
                    "polynomial k0 ({k0}) must be >= k_start ({k_start})"
                )));
            }
            if *min_deg_gap < 1 {
                return Err(ParametricWzError::HorizontalDecayFailed(
                    "min_deg_gap must be >= 1".to_string(),
                ));
            }
            let Some(d_den) = poly_degree_in(rk_den, "k") else {
                return Err(ParametricWzError::HorizontalDecayFailed(
                    "rk_den is zero".to_string(),
                ));
            };
            let l_den = poly_leading_coeff_in(rk_den, "k");
            let l_den_shifted = poly_shift_domain(&l_den, n_start, 0, params, param_mins, limits)
                .map_err(|source| ParametricWzError::Poly {
                field: "lc_k(rk_den)",
                source,
            })?;
            let Some(l_den_sign) = strict_domain_sign(&l_den_shifted, strict_pos) else {
                return Err(ParametricWzError::HorizontalDecayFailed(
                    "leading k-coefficient of rk_den is not certified nonzero on domain"
                        .to_string(),
                ));
            };

            let Some(d_num) = poly_degree_in(rk_num, "k") else {
                // R_k == 0 identically => H(n, k) == 0 for all k > k_start.
                return Ok(VerifiedHorizontalDecay::SuperExponential {
                    k0: *k0,
                    rk_deg_gap: d_den.saturating_add(1),
                });
            };
            if d_num > d_den {
                return Err(ParametricWzError::HorizontalDecayFailed(format!(
                    "deg_k(rk_num) = {d_num} exceeds deg_k(rk_den) = {d_den}"
                )));
            }
            if d_num < d_den {
                return Ok(VerifiedHorizontalDecay::SuperExponential {
                    k0: *k0,
                    rk_deg_gap: d_den - d_num,
                });
            }

            // Equal k-degree: inspect leading ratio and exact Raabe exponent alpha(n; a).
            let l_num = poly_leading_coeff_in(rk_num, "k");
            let signed_l_den = match l_den_sign {
                DomainSign::Positive => l_den.clone(),
                DomainSign::Negative => l_den.neg(),
            };

            // Case 1: Leading coefficient ratio has exact magnitude 1 (l_num == +- l_den).
            let unit_sign: Option<i64> = if l_num == l_den {
                Some(1)
            } else if l_num == l_den.neg() {
                Some(-1)
            } else {
                None
            };

            if let Some(s) = unit_sign {
                // R_k(n, k; a) = s * (1 - alpha(n; a) / k + O(k^-2)),
                // where alpha(n; a) = (c_den - s * c_num) / l_den = signed_raabe_num / signed_l_den.
                let signed_raabe_num = if d_den == 0 {
                    Poly::zero()
                } else {
                    let c_den = poly_coeff_in(rk_den, "k", d_den - 1);
                    let c_num = poly_coeff_in(rk_num, "k", d_den - 1);
                    let raw = if s == 1 {
                        c_den.sub(&c_num, limits)
                    } else {
                        c_den.add(&c_num, limits)
                    }
                    .map_err(|source| ParametricWzError::Poly {
                        field: "raabe_exponent_num",
                        source,
                    })?;
                    match l_den_sign {
                        DomainSign::Positive => raw,
                        DomainSign::Negative => raw.neg(),
                    }
                };

                // Check G(n, k; a) -> 0 as k -> inf: alpha(n; a) + g_gap >= min_deg_gap.
                let g_gap = if g_num.is_zero() {
                    i64::from(*min_deg_gap)
                } else {
                    let g_den_deg = poly_degree_in(g_den, "k").unwrap_or(0);
                    let g_num_deg = poly_degree_in(g_num, "k").unwrap_or(0);
                    let lc_g_den = poly_leading_coeff_in(g_den, "k");
                    let lc_g_den_shifted =
                        poly_shift_domain(&lc_g_den, n_start, 0, params, param_mins, limits)
                            .map_err(|source| ParametricWzError::Poly {
                                field: "lc_k(g_mult_den)",
                                source,
                            })?;
                    if strict_domain_sign(&lc_g_den_shifted, strict_pos).is_none() {
                        return Err(ParametricWzError::HorizontalDecayFailed(
                            "leading k-coefficient of g_mult_den is not certified nonzero on domain"
                                .to_string(),
                        ));
                    }
                    let gap = i64::from(g_den_deg) - i64::from(g_num_deg);
                    let req_alpha_g = i64::from(*min_deg_gap) - gap;
                    let margin_g = signed_raabe_num
                        .sub(&signed_l_den.scale(&rat_from_i64(req_alpha_g)), limits)
                        .map_err(|source| ParametricWzError::Poly {
                            field: "horizontal_g_decay_margin",
                            source,
                        })?;
                    let margin_g_shifted =
                        poly_shift_domain(&margin_g, n_start, 0, params, param_mins, limits)
                            .map_err(|source| ParametricWzError::Poly {
                                field: "horizontal_g_decay_margin_shifted",
                                source,
                            })?;
                    if !poly_all_coeffs_nonneg(&margin_g_shifted) {
                        return Err(ParametricWzError::HorizontalDecayFailed(format!(
                            "G(n, k; a) k-decay does not meet min_deg_gap = {min_deg_gap} (g_gap = {gap})"
                        )));
                    }
                    gap
                };

                // Check F(n, k; a) summability in k for all n >= n_start: alpha(n; a) + f_gap >= 2.
                let f_gap = if f_num.is_zero() {
                    2
                } else {
                    let f_den_deg = poly_degree_in(f_den, "k").unwrap_or(0);
                    let f_num_deg = poly_degree_in(f_num, "k").unwrap_or(0);
                    let lc_f_den = poly_leading_coeff_in(f_den, "k");
                    let lc_f_den_shifted =
                        poly_shift_domain(&lc_f_den, n_start, 0, params, param_mins, limits)
                            .map_err(|source| ParametricWzError::Poly {
                                field: "lc_k(f_mult_den)",
                                source,
                            })?;
                    if strict_domain_sign(&lc_f_den_shifted, strict_pos).is_none() {
                        return Err(ParametricWzError::HorizontalDecayFailed(
                            "leading k-coefficient of f_mult_den is not certified nonzero on domain"
                                .to_string(),
                        ));
                    }
                    let gap = i64::from(f_den_deg) - i64::from(f_num_deg);
                    let req_alpha_f = 2 - gap;
                    let margin_f = signed_raabe_num
                        .sub(&signed_l_den.scale(&rat_from_i64(req_alpha_f)), limits)
                        .map_err(|source| ParametricWzError::Poly {
                            field: "horizontal_f_summability_margin",
                            source,
                        })?;
                    let margin_f_shifted =
                        poly_shift_domain(&margin_f, n_start, 0, params, param_mins, limits)
                            .map_err(|source| ParametricWzError::Poly {
                                field: "horizontal_f_summability_margin_shifted",
                                source,
                            })?;
                    if !poly_all_coeffs_nonneg(&margin_f_shifted) {
                        return Err(ParametricWzError::HorizontalDecayFailed(format!(
                            "F(n, k; a) k-summability gap < 2 (f_gap = {gap})"
                        )));
                    }
                    gap
                };

                return Ok(VerifiedHorizontalDecay::Polynomial {
                    k0: *k0,
                    min_deg_gap: *min_deg_gap,
                    g_gap,
                    f_gap,
                });
            }

            // Case 2: Strictly sub-unit leading k-coefficient ratio |l_num| < |l_den| on domain,
            // implying asymptotic geometric decay in k for every (n, a) in domain.
            let upper =
                signed_l_den
                    .sub(&l_num, limits)
                    .map_err(|source| ParametricWzError::Poly {
                        field: "rk_leading_ratio_upper",
                        source,
                    })?;
            let lower =
                signed_l_den
                    .add(&l_num, limits)
                    .map_err(|source| ParametricWzError::Poly {
                        field: "rk_leading_ratio_lower",
                        source,
                    })?;
            let upper_shifted = poly_shift_domain(&upper, n_start, 0, params, param_mins, limits)
                .map_err(|source| ParametricWzError::Poly {
                field: "rk_leading_ratio_upper_shifted",
                source,
            })?;
            let lower_shifted = poly_shift_domain(&lower, n_start, 0, params, param_mins, limits)
                .map_err(|source| ParametricWzError::Poly {
                field: "rk_leading_ratio_lower_shifted",
                source,
            })?;
            if strict_domain_sign(&upper_shifted, strict_pos) == Some(DomainSign::Positive)
                && strict_domain_sign(&lower_shifted, strict_pos) == Some(DomainSign::Positive)
            {
                return Ok(VerifiedHorizontalDecay::LeadingRatioGeometric { k0: *k0 });
            }

            Err(ParametricWzError::HorizontalDecayFailed(
                "leading k-coefficient ratio of R_k is neither +-1 with sufficient Raabe decay nor strictly < 1".to_string(),
            ))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_boundary_f0(
    f0_num: Option<&Expr>,
    f0_den: Option<&Expr>,
    f_num: &Poly,
    f_den: &Poly,
    n_start: usize,
    k_start: usize,
    params: &[String],
    param_mins: &[BigRational],
    strict_pos: bool,
    param_set: &BTreeSet<String>,
    limits: PolyLimits,
) -> Result<bool, ParametricWzError> {
    let (Some(num_expr), Some(den_expr)) = (f0_num, f0_den) else {
        if f0_num.is_some() || f0_den.is_some() {
            return Err(ParametricWzError::BoundarySpecializationFailed {
                field: "f0",
                reason: "f0_num and f0_den must both be present or both be None".to_string(),
            });
        }
        return Ok(false);
    };

    let mut allowed_k = param_set.clone();
    allowed_k.insert("k".to_string());
    let f0_n = expr_to_poly_checked(num_expr, &allowed_k, "f0_num", limits)?;
    let f0_d = expr_to_poly_checked(den_expr, &allowed_k, "f0_den", limits)?;

    let f0_d_shifted =
        poly_shift_domain(&f0_d, 0, k_start, params, param_mins, limits).map_err(|source| {
            ParametricWzError::Poly {
                field: "f0_den",
                source,
            }
        })?;
    if strict_domain_sign(&f0_d_shifted, strict_pos).is_none() {
        return Err(ParametricWzError::DomainPositivityFailed { field: "f0_den" });
    }

    let mut sub_n = BTreeMap::new();
    sub_n.insert("n".to_string(), Poly::constant(rat_from_usize(n_start)));
    let fn_spec =
        poly_substitute(f_num, &sub_n, limits).map_err(|source| ParametricWzError::Poly {
            field: "f_mult_num(n_start,k)",
            source,
        })?;
    let fd_spec =
        poly_substitute(f_den, &sub_n, limits).map_err(|source| ParametricWzError::Poly {
            field: "f_mult_den(n_start,k)",
            source,
        })?;

    let diff = fn_spec
        .mul(&f0_d, limits)
        .and_then(|p| p.sub(&fd_spec.mul(&f0_n, limits)?, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "f0_specialization_diff",
            source,
        })?;
    if !diff.is_zero() {
        return Err(ParametricWzError::BoundarySpecializationFailed {
            field: "f0",
            reason: format!("f_mult({n_start}, k; a) != f0_num / f0_den identically in Q[k, a]"),
        });
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn verify_boundary_g0(
    g0_num: Option<&Expr>,
    g0_den: Option<&Expr>,
    g_num: &Poly,
    g_den: &Poly,
    n_start: usize,
    k_start: usize,
    params: &[String],
    param_mins: &[BigRational],
    strict_pos: bool,
    param_set: &BTreeSet<String>,
    limits: PolyLimits,
) -> Result<bool, ParametricWzError> {
    let (Some(num_expr), Some(den_expr)) = (g0_num, g0_den) else {
        if g0_num.is_some() || g0_den.is_some() {
            return Err(ParametricWzError::BoundarySpecializationFailed {
                field: "g0",
                reason: "g0_num and g0_den must both be present or both be None".to_string(),
            });
        }
        return Ok(false);
    };

    let mut allowed_n = param_set.clone();
    allowed_n.insert("n".to_string());
    let g0_n = expr_to_poly_checked(num_expr, &allowed_n, "g0_num", limits)?;
    let g0_d = expr_to_poly_checked(den_expr, &allowed_n, "g0_den", limits)?;

    let g0_d_shifted =
        poly_shift_domain(&g0_d, n_start, 0, params, param_mins, limits).map_err(|source| {
            ParametricWzError::Poly {
                field: "g0_den",
                source,
            }
        })?;
    if strict_domain_sign(&g0_d_shifted, strict_pos).is_none() {
        return Err(ParametricWzError::DomainPositivityFailed { field: "g0_den" });
    }

    let mut sub_k = BTreeMap::new();
    sub_k.insert("k".to_string(), Poly::constant(rat_from_usize(k_start)));
    let gn_spec =
        poly_substitute(g_num, &sub_k, limits).map_err(|source| ParametricWzError::Poly {
            field: "g_mult_num(n,k_start)",
            source,
        })?;
    let gd_spec =
        poly_substitute(g_den, &sub_k, limits).map_err(|source| ParametricWzError::Poly {
            field: "g_mult_den(n,k_start)",
            source,
        })?;

    let diff = gn_spec
        .mul(&g0_d, limits)
        .and_then(|p| p.sub(&gd_spec.mul(&g0_n, limits)?, limits))
        .map_err(|source| ParametricWzError::Poly {
            field: "g0_specialization_diff",
            source,
        })?;
    if !diff.is_zero() {
        return Err(ParametricWzError::BoundarySpecializationFailed {
            field: "g0",
            reason: format!("g_mult(n, {k_start}; a) != g0_num / g0_den identically in Q[n, a]"),
        });
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Public verification entry points
// ---------------------------------------------------------------------------

/// Verify a [`ParametricWzCert`] under default DoS limits.
pub fn verify_parametric_wz(
    cert: &ParametricWzCert,
) -> Result<ParametricWzVerdict, ParametricWzError> {
    verify_parametric_wz_with_limits(cert, default_wz_poly_limits())
}

/// Verify a [`ParametricWzCert`] with explicit polynomial degree and monomial limits.
pub fn verify_parametric_wz_with_limits(
    cert: &ParametricWzCert,
    limits: PolyLimits,
) -> Result<ParametricWzVerdict, ParametricWzError> {
    let param_set = validate_params(&cert.params, &cert.param_mins)?;
    let mut allowed_all = param_set.clone();
    allowed_all.insert("n".to_string());
    allowed_all.insert("k".to_string());
    let f_mult_num_poly =
        expr_to_poly_checked(&cert.f_mult_num, &allowed_all, "f_mult_num", limits)?;

    verify_core(
        CoreInput {
            params: &cert.params,
            param_mins: &cert.param_mins,
            strict_pos: cert.strict_pos,
            rn_num: &cert.rn_num,
            rn_den: &cert.rn_den,
            rk_num: &cert.rk_num,
            rk_den: &cert.rk_den,
            f_mult_num_poly,
            f_mult_den: &cert.f_mult_den,
            g_mult_num: &cert.g_mult_num,
            g_mult_den: &cert.g_mult_den,
            n_start: cert.n_start,
            k_start: cert.k_start,
            n_contraction_start: cert.n_contraction_start,
            rho: &cert.rho,
            horizontal_decay: &cert.horizontal_decay,
            seed_label: &cert.seed_label,
            f0_num: cert.f0_num.as_ref(),
            f0_den: cert.f0_den.as_ref(),
            g0_num: cert.g0_num.as_ref(),
            g0_den: cert.g0_den.as_ref(),
            rank: 1,
        },
        &param_set,
        limits,
    )
}

/// Verify a finite-rank (`r in 1..=3`) [`CoupledParametricWzCert`] under default DoS limits.
pub fn verify_coupled_parametric_wz(
    cert: &CoupledParametricWzCert,
) -> Result<ParametricWzVerdict, ParametricWzError> {
    verify_coupled_parametric_wz_with_limits(cert, default_wz_poly_limits())
}

/// Verify a finite-rank (`r in 1..=3`) [`CoupledParametricWzCert`] with explicit polynomial limits.
pub fn verify_coupled_parametric_wz_with_limits(
    cert: &CoupledParametricWzCert,
    limits: PolyLimits,
) -> Result<ParametricWzVerdict, ParametricWzError> {
    let rank = cert.state_polys.len();
    if !(1..=3).contains(&rank) {
        return Err(ParametricWzError::InvalidCoupledRank(rank));
    }
    let param_set = validate_params(&cert.params, &cert.param_mins)?;
    let mut allowed_state = param_set.clone();
    allowed_state.insert("n".to_string());

    let k_var = Poly::var("k");
    let mut k_pow = Poly::one();
    let mut f_mult_num_poly = Poly::zero();
    for state_expr in &cert.state_polys {
        let p_j = expr_to_poly_checked(state_expr, &allowed_state, "state_polys", limits)?;
        let term = p_j
            .mul(&k_pow, limits)
            .map_err(|source| ParametricWzError::Poly {
                field: "state_polys",
                source,
            })?;
        f_mult_num_poly =
            f_mult_num_poly
                .add(&term, limits)
                .map_err(|source| ParametricWzError::Poly {
                    field: "state_polys",
                    source,
                })?;
        k_pow = k_pow
            .mul(&k_var, limits)
            .map_err(|source| ParametricWzError::Poly {
                field: "state_polys",
                source,
            })?;
    }

    verify_core(
        CoreInput {
            params: &cert.params,
            param_mins: &cert.param_mins,
            strict_pos: cert.strict_pos,
            rn_num: &cert.rn_num,
            rn_den: &cert.rn_den,
            rk_num: &cert.rk_num,
            rk_den: &cert.rk_den,
            f_mult_num_poly,
            f_mult_den: &cert.f_mult_den,
            g_mult_num: &cert.g_mult_num,
            g_mult_den: &cert.g_mult_den,
            n_start: cert.n_start,
            k_start: cert.k_start,
            n_contraction_start: cert.n_contraction_start,
            rho: &cert.rho,
            horizontal_decay: &cert.horizontal_decay,
            seed_label: &cert.seed_label,
            f0_num: cert.f0_num.as_ref(),
            f0_den: cert.f0_den.as_ref(),
            g0_num: cert.g0_num.as_ref(),
            g0_den: cert.g0_den.as_ref(),
            rank,
        },
        &param_set,
        limits,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    /// Classical 1-parameter Hurwitz zeta(3, a) WZ pair (Amdeberhan-Zeilberger / Pilehrood).
    /// Kernel: H(n, k; a) = ((n - 1)!)^4 / ((a + k)_{2n - 1}^2 * (a + k + n - 1)), n >= 1, k >= 0.
    /// Initial row: F(1, k; a) = 1 / (a + k)^3, so sum_{k >= 0} F(1, k; a) = zeta(3, a).
    fn hurwitz_zeta3_cert(
        a_min: BigRational,
        strict_pos: bool,
    ) -> Result<ParametricWzCert, String> {
        let e = |s: &str| parse(s).map_err(|err| err.to_string());
        let g_num = concat!(
            "-4 + 23*n + 10*(a + k)",
            " - 45*n^2 - 37*n*(a + k) - 8*(a + k)^2",
            " + 30*n^3 + 34*n^2*(a + k) + 14*n*(a + k)^2 + 2*(a + k)^3"
        );
        let g0_num = concat!(
            "-4 + 23*n + 10*a",
            " - 45*n^2 - 37*n*a - 8*a^2",
            " + 30*n^3 + 34*n^2*a + 14*n*a^2 + 2*a^3"
        );
        Ok(ParametricWzCert {
            params: vec!["a".to_string()],
            param_mins: vec![a_min],
            strict_pos,
            rn_num: e("n^4 * (a + k + n - 1)")?,
            rn_den: e("(a + k + 2*n - 1)^2 * (a + k + 2*n)^2 * (a + k + n)")?,
            rk_num: e("(a + k)^2 * (a + k + n - 1)")?,
            rk_den: e("(a + k + 2*n - 1)^2 * (a + k + n)")?,
            f_mult_num: e("1")?,
            f_mult_den: e("1")?,
            g_mult_num: e(g_num)?,
            g_mult_den: e("(a + k + 2*n - 1)^2 * (8*n - 4)")?,
            n_start: 1,
            k_start: 0,
            n_contraction_start: 1,
            rho: rat(1, 16),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 2,
            },
            seed_label: "hurwitz_zeta3_apery".to_string(),
            f0_num: Some(e("1")?),
            f0_den: Some(e("1")?),
            g0_num: Some(e(g0_num)?),
            g0_den: Some(e("(a + 2*n - 1)^2 * (8*n - 4)")?),
        })
    }

    /// Classical 1-parameter alternating Hurwitz zeta(2, a) WZ pair.
    /// Kernel: H(n, k; a) = (-1)^(n-1) * ((n - 1)!)^2 / ((a + k)_{2n - 1} * (a + k + n - 1)).
    /// Initial row: F(1, k; a) = 1 / (a + k)^2, so sum_{k >= 0} F(1, k; a) = zeta(2, a).
    fn hurwitz_zeta2_cert() -> Result<ParametricWzCert, String> {
        let e = |s: &str| parse(s).map_err(|err| err.to_string());
        Ok(ParametricWzCert {
            params: vec!["a".to_string()],
            param_mins: vec![rat(1, 1)],
            strict_pos: false,
            rn_num: e("-n^2 * (a + k + n - 1)")?,
            rn_den: e("(a + k + 2*n - 1) * (a + k + 2*n) * (a + k + n)")?,
            rk_num: e("(a + k) * (a + k + n - 1)")?,
            rk_den: e("(a + k + 2*n - 1) * (a + k + n)")?,
            f_mult_num: e("1")?,
            f_mult_den: e("1")?,
            g_mult_num: e("2*(a + k)^2 + (8*n - 5)*(a + k) + 10*n^2 - 11*n + 3")?,
            g_mult_den: e("(a + k + 2*n - 1) * (4*n - 2)")?,
            n_start: 1,
            k_start: 0,
            n_contraction_start: 1,
            rho: rat(1, 4),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            seed_label: "hurwitz_zeta2_alt".to_string(),
            f0_num: Some(e("1")?),
            f0_den: Some(e("1")?),
            g0_num: Some(e("2*a^2 + (8*n - 5)*a + 10*n^2 - 11*n + 3")?),
            g0_den: Some(e("(a + 2*n - 1) * (4*n - 2)")?),
        })
    }

    /// 2-parameter geometric-in-both-directions hypergeometric WZ pair.
    /// Kernel: H(n, k; a, b) = (a)_n * (b)_k / (2^n * 3^k * (a + b)_{n + k}), n >= 0, k >= 0.
    fn two_param_geometric_cert(
        a_min: BigRational,
        b_min: BigRational,
        strict_pos: bool,
    ) -> Result<ParametricWzCert, String> {
        let e = |s: &str| parse(s).map_err(|err| err.to_string());
        Ok(ParametricWzCert {
            params: vec!["a".to_string(), "b".to_string()],
            param_mins: vec![a_min, b_min],
            strict_pos,
            rn_num: e("a + n")?,
            rn_den: e("2 * (a + b + n + k)")?,
            rk_num: e("b + k")?,
            rk_den: e("3 * (a + b + n + k)")?,
            f_mult_num: e("-3*a - 2*b - 3*n - 2*k")?,
            f_mult_den: e("3 * (a + b + n + k)")?,
            g_mult_num: e("-a - 2*b - n - 2*k")?,
            g_mult_den: e("2 * (a + b + n + k)")?,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 3),
            },
            seed_label: "two_param_pochhammer_geom".to_string(),
            f0_num: Some(e("-3*a - 2*b - 2*k")?),
            f0_den: Some(e("3 * (a + b + k)")?),
            g0_num: Some(e("-a - 2*b - n")?),
            g0_den: Some(e("2 * (a + b + n)")?),
        })
    }

    /// Rank-2 coupled parametric WZ certificate on H(n, k; a) = 1 / ((a + 1)^n * (a + 2)^k).
    /// Potential U(n, k; a) = H(n, k; a) * (a + 2) * ((a + 2*n) + (a + n)*k).
    /// Gives F(n, k; a) = H(n, k; a) * (p_0(n; a) + p_1(n; a) * k) with f_mult_den = 1.
    fn rank2_coupled_cert() -> Result<CoupledParametricWzCert, String> {
        let e = |s: &str| parse(s).map_err(|err| err.to_string());
        Ok(CoupledParametricWzCert {
            params: vec!["a".to_string()],
            param_mins: vec![rat(1, 1)],
            strict_pos: false,
            rn_num: e("1")?,
            rn_den: e("a + 1")?,
            rk_num: e("1")?,
            rk_den: e("a + 2")?,
            state_polys: vec![e("-a^2 - 2*a*n - n")?, e("-a^2 - a*n - a - n")?],
            f_mult_den: e("1")?,
            g_mult_num: e("(a + 2) * (2 - a^2 - 2*a*n + (1 - a^2 - a*n)*k)")?,
            g_mult_den: e("a + 1")?,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 3),
            },
            seed_label: "rank2_coupled_geometric".to_string(),
            f0_num: Some(e("-a^2 - (a^2 + a)*k")?),
            f0_den: Some(e("1")?),
            g0_num: Some(e("(a + 2) * (2 - a^2 - 2*a*n)")?),
            g0_den: Some(e("a + 1")?),
        })
    }

    #[test]
    fn verify_hurwitz_zeta3_closed_domain() -> Result<(), Box<dyn std::error::Error>> {
        let cert = hurwitz_zeta3_cert(rat(1, 1), false)?;
        let verdict = verify_parametric_wz(&cert)?;
        assert_eq!(verdict.seed_label, "hurwitz_zeta3_apery");
        assert_eq!(verdict.rank, 1);
        assert!(verdict.boundary_f0_checked);
        assert!(verdict.boundary_g0_checked);
        assert_eq!(
            verdict.horizontal_decay,
            VerifiedHorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 2,
                g_gap: -1,
                f_gap: 0,
            }
        );
        Ok(())
    }

    #[test]
    fn verify_hurwitz_zeta3_strict_positive_open_domain() -> Result<(), Box<dyn std::error::Error>>
    {
        let cert = hurwitz_zeta3_cert(rat(0, 1), true)?;
        let verdict = verify_parametric_wz(&cert)?;
        assert!(verdict.strict_pos);
        assert!(verdict.boundary_f0_checked);
        assert!(verdict.boundary_g0_checked);
        Ok(())
    }

    #[test]
    fn verify_hurwitz_zeta2_alternating() -> Result<(), Box<dyn std::error::Error>> {
        let cert = hurwitz_zeta2_cert()?;
        let verdict = verify_parametric_wz(&cert)?;
        assert_eq!(verdict.seed_label, "hurwitz_zeta2_alt");
        assert!(verdict.boundary_f0_checked);
        assert!(verdict.boundary_g0_checked);
        assert_eq!(
            verdict.horizontal_decay,
            VerifiedHorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
                g_gap: -1,
                f_gap: 0,
            }
        );
        Ok(())
    }

    #[test]
    fn verify_two_parameter_geometric_wz() -> Result<(), Box<dyn std::error::Error>> {
        let cert = two_param_geometric_cert(rat(1, 1), rat(1, 1), false)?;
        let verdict = verify_parametric_wz(&cert)?;
        assert_eq!(verdict.params, vec!["a".to_string(), "b".to_string()]);
        assert_eq!(
            verdict.horizontal_decay,
            VerifiedHorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 3),
            }
        );

        // Open positive orthant a > 0, b > 0 has zero constant term in denominators,
        // certified pole-free specifically because strict_pos = true.
        let open_cert = two_param_geometric_cert(rat(0, 1), rat(0, 1), true)?;
        let open_verdict = verify_parametric_wz(&open_cert)?;
        assert!(open_verdict.strict_pos);
        Ok(())
    }

    #[test]
    fn verify_rank2_coupled_wz() -> Result<(), Box<dyn std::error::Error>> {
        let cert = rank2_coupled_cert()?;
        let verdict = verify_coupled_parametric_wz(&cert)?;
        assert_eq!(verdict.rank, 2);
        assert!(verdict.boundary_f0_checked);
        assert!(verdict.boundary_g0_checked);
        Ok(())
    }

    #[test]
    fn reject_mutated_f_mult_coeff() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert.f_mult_num = parse("2")?;
        cert.f0_num = None;
        cert.f0_den = None;
        assert!(matches!(
            verify_parametric_wz(&cert),
            Err(ParametricWzError::TelescopingIdentityFailed)
        ));
        Ok(())
    }

    #[test]
    fn reject_mutated_rn_num() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert.rn_num = parse("n^4 * (a + k + n)")?;
        assert!(matches!(
            verify_parametric_wz(&cert),
            Err(ParametricWzError::IncompatibleKernelRatios)
        ));

        // Mutating rn_num by a constant factor preserves kernel compatibility but breaks telescoping.
        let mut cert2 = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert2.rn_num = parse("2 * n^4 * (a + k + n - 1)")?;
        assert!(matches!(
            verify_parametric_wz(&cert2),
            Err(ParametricWzError::TelescopingIdentityFailed)
        ));
        Ok(())
    }

    #[test]
    fn reject_pole_in_g_mult_den() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = hurwitz_zeta3_cert(rat(1, 1), false)?;
        // Multiplying both numerator and denominator of g_mult by (k - 2) preserves the
        // algebraic identity while introducing a pole at k = 2 inside the domain.
        cert.g_mult_num = Expr::mk_mul(cert.g_mult_num, parse("k - 2")?);
        cert.g_mult_den = Expr::mk_mul(cert.g_mult_den, parse("k - 2")?);
        cert.g0_num = None;
        cert.g0_den = None;
        assert!(matches!(
            verify_parametric_wz(&cert),
            Err(ParametricWzError::DomainPositivityFailed {
                field: "g_mult_den"
            })
        ));

        // Boundary pole at a = b = n = k = 0 when strict_pos = false must also be rejected.
        let bad_origin = two_param_geometric_cert(rat(0, 1), rat(0, 1), false)?;
        assert!(matches!(
            verify_parametric_wz(&bad_origin),
            Err(ParametricWzError::DomainPositivityFailed { field: "rn_den" })
        ));
        Ok(())
    }

    #[test]
    fn reject_rho_ge_one_and_unverified_contraction() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert_one = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_one.rho = rat(1, 1);
        assert!(matches!(
            verify_parametric_wz(&cert_one),
            Err(ParametricWzError::InvalidContraction(_))
        ));

        let mut cert_gt = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_gt.rho = rat(3, 2);
        assert!(matches!(
            verify_parametric_wz(&cert_gt),
            Err(ParametricWzError::InvalidContraction(_))
        ));

        // True contraction ratio approaches 1/16, so rho = 1/32 must fail.
        let mut cert_tight = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_tight.rho = rat(1, 32);
        assert!(matches!(
            verify_parametric_wz(&cert_tight),
            Err(ParametricWzError::VerticalContractionFailed { n0: 1, k0: 0 })
        ));
        Ok(())
    }

    #[test]
    fn reject_invalid_horizontal_decay() -> Result<(), Box<dyn std::error::Error>> {
        // Hurwitz zeta(3, a) has decay order 2 at n = 1, so claiming min_deg_gap = 3 must fail.
        let mut cert_overclaim = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_overclaim.horizontal_decay = HorizontalDecay::Polynomial {
            k0: 0,
            min_deg_gap: 3,
        };
        assert!(matches!(
            verify_parametric_wz(&cert_overclaim),
            Err(ParametricWzError::HorizontalDecayFailed(_))
        ));

        // Hurwitz zeta(3, a) has R_k -> 1 as k -> inf, so geometric horizontal decay must fail.
        let mut cert_bad_geom = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_bad_geom.horizontal_decay = HorizontalDecay::Geometric {
            k0: 0,
            rho_k: rat(1, 2),
        };
        assert!(matches!(
            verify_parametric_wz(&cert_bad_geom),
            Err(ParametricWzError::HorizontalDecayFailed(_))
        ));

        // Soundness trap: H(n, k; a) = (a + k) / 2^n grows linearly in k (Raabe alpha = -1),
        // while g_mult = 1 / (a + k) gives G(n, k; a) = 1 / 2^n -/-> 0!
        // Here U(n, k; a) = 1 / 2^n = H * (1 / (a + k)):
        // F = U(n, k+1) - U(n, k) = 0? Instead take U(n, k; a) = H(n, k; a) * (1 / (a + k)) * 1:
        // Use U(n, k; a) = (a + k) / (2^n * (a + k + 1)) -> approaches 1 / 2^n != 0 as k -> inf!
        // H(n, k; a) = (a + k) / 2^n => R_n = 1/2, R_k = (a + k + 1) / (a + k).
        // G(n, k) = U(n+1, k) - U(n, k) = -U(n, k) / 2 = H(n, k) * (-1 / (2 * (a + k + 1))).
        // F(n, k) = U(n, k+1) - U(n, k) = 1 / (2^n * (a + k + 1) * (a + k + 2))
        //         = H(n, k) * (1 / ((a + k) * (a + k + 1) * (a + k + 2))).
        // Telescoping holds identically, deg_k(rk_num) == deg_k(rk_den) == 1, lc ratio == 1,
        // g_gap == 1, f_gap == 3, YET G(n, k) -> -1/2^(n+1) != 0! Raabe alpha = -1 MUST reject!
        let trap = ParametricWzCert {
            params: vec!["a".to_string()],
            param_mins: vec![rat(1, 1)],
            strict_pos: false,
            rn_num: parse("1")?,
            rn_den: parse("2")?,
            rk_num: parse("a + k + 1")?,
            rk_den: parse("a + k")?,
            f_mult_num: parse("1")?,
            f_mult_den: parse("(a + k) * (a + k + 1) * (a + k + 2)")?,
            g_mult_num: parse("-1")?,
            g_mult_den: parse("2 * (a + k + 1)")?,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            seed_label: "raabe_growth_trap".to_string(),
            f0_num: None,
            f0_den: None,
            g0_num: None,
            g0_den: None,
        };
        assert!(matches!(
            verify_parametric_wz(&trap),
            Err(ParametricWzError::HorizontalDecayFailed(_))
        ));
        Ok(())
    }

    #[test]
    fn reject_undeclared_and_disallowed_variables() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = hurwitz_zeta3_cert(rat(1, 1), false)?;
        // Even 0 * z must be caught by AST variable hygiene before polynomial simplification.
        cert.f_mult_num = parse("1 + 0 * z")?;
        assert!(matches!(
            verify_parametric_wz(&cert),
            Err(ParametricWzError::DisallowedVariable {
                field: "f_mult_num",
                ..
            })
        ));

        // Reserved variable "n" in params.
        let mut cert_reserved = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_reserved.params = vec!["n".to_string()];
        assert!(matches!(
            verify_parametric_wz(&cert_reserved),
            Err(ParametricWzError::InvalidParams(_))
        ));

        // More than 6 params.
        let mut cert_many = hurwitz_zeta3_cert(rat(1, 1), false)?;
        cert_many.params = ["a", "b", "c", "d", "e", "f", "g"]
            .into_iter()
            .map(String::from)
            .collect();
        cert_many.param_mins = vec![rat(1, 1); 7];
        assert!(matches!(
            verify_parametric_wz(&cert_many),
            Err(ParametricWzError::InvalidParams(_))
        ));

        // Coupled state_polys cannot mention "k".
        let mut coupled = rank2_coupled_cert()?;
        coupled.state_polys[0] = parse("-a^2 - 2*a*n - n + 0*k")?;
        assert!(matches!(
            verify_coupled_parametric_wz(&coupled),
            Err(ParametricWzError::DisallowedVariable {
                field: "state_polys",
                ..
            })
        ));

        // Coupled rank outside 1..=3.
        let mut bad_rank = rank2_coupled_cert()?;
        bad_rank.state_polys.clear();
        assert!(matches!(
            verify_coupled_parametric_wz(&bad_rank),
            Err(ParametricWzError::InvalidCoupledRank(0))
        ));
        Ok(())
    }

    #[test]
    fn reject_mismatched_boundary_specialization() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = hurwitz_zeta2_cert()?;
        cert.g0_num = Some(parse("2*a^2 + (8*n - 5)*a + 10*n^2 - 11*n + 4")?);
        assert!(matches!(
            verify_parametric_wz(&cert),
            Err(ParametricWzError::BoundarySpecializationFailed { field: "g0", .. })
        ));
        Ok(())
    }
}
