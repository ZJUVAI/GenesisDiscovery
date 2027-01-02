//! Stage 11.2 — Track B Irreducible Discovery Campaign.
//!
//! Pure-Rust, leak-free discovery and independent verification across three Track B lanes
//! (zero benchmark access, zero panicking unwraps, at most 32 worker threads):
//!
//! - **Built-in Classical-Reduction Rejector** (structural inspection of actual certificates in Rust):
//!   1. Rejects any PCF with `stride > 1` (classical `k`-contraction via companion-step length).
//!   2. Rejects any `g(n)` equivalence scaling of Euler or any known `TrackBRegistry` (`800` tail
//!      keys) or Stage 4/6 `6C` (`8,800` tail keys) PCF.
//!   3. Rejects any telescoping `(c*n + d) / (c*n + d - c)` Euler factor (`gcd(u(n), v(n+1))`).
//!   4. Rejects any reducible block-triangular 3x3 CMF lift (invariant coordinate subspace check).
//!   5. Rejects any `${}_2F_1` or `(1 + 1/p)^alpha` anchor covered by Gauss's faster CF in Cohen
//!      `arXiv:2607.06581` (detected from reduced `(u, v)` degrees and `n | v(n)`).
//!   6. Rejects any PCF transform that does not strictly improve the asymptotic exponential
//!      convergence rate `rho_new(p) < rho_old(p)` per single step (exact `L(p) = lc(a)/lc(b)^2`
//!      comparison in `Q(p)` and exact `BigRational` `L^2 / (1 + 4L)` test, zero float64).
//!   7. Rejects any WZ certificate whose `n = n_start` boundary telescopes to a rational number
//!      (exact rational Gosper algorithm), any `m`-step regrouping `F(m*n, k)` (exact polynomial
//!      shift-GCD test), any unreduced bivariate factor reduction (`Dougall -> Dixon`), any
//!      `s -> -s` sign-flip symmetry duplicate against accepted certificates, and any
//!      `6A-1/6A-2/6A-3` or `Row 138` kernel fingerprint collision.
//!   8. Rejects weight-0 (`power <= 1`, `6B` Lambert log) and unit-ratio low-order (`Q = 1,
//!      power <= 5`, Stage 2/4 `FC-MS`) binomial laws, grouping order towers of the same `(P, Q)`
//!      curve as 1 independent family.
//!
//! - **Lane 11A — Non-`${}_2F_1$` Higher-Weight Polylog / Lerch & `${}_3F_2` `stride = 1` Cleared
//!   Bauer-Muir (`MatrixGauge`) PCFs (`verify_parametric_pcf`, `EvidenceLevel::Proved`)**:
//!   Breaks Stage 4's irreducible-Casoratian obstruction via exact `MatrixGauge` denominator
//!   clearing for all `6` degree-2 anchors (`-p*Li_2(-1/p)`, `(1/4)*Phi(-1/p, 2, 1/2)`,
//!   `(1/9)*Phi(-1/p, 2, 1/3)`, `(1/16)*Phi(-1/p, 2, 1/4)`, `${}_3F_2(1,1,1; 3/2,3/2; -1/(4p))`,
//!   `${}_3F_2(1,1/2,1/2; 2,3/2; -1/p)`), and logs the exact `MAX_BIV_DEGREE = 16` obstructions for
//!   degree `d in {3, 4}` anchors (`deg_n(a_tgt) = 6d`, `deg_n(a_tgt * U[1,1]) = 8d`: `18, 24` for
//!   `d = 3` and `24, 32` for `d = 4`). All `6` verified PCFs strictly accelerate finite-`N`
//!   convergence while preserving `L_new(p) == L_old(p)` identically in `Q(p)` (Exact Asymptotic
//!   Rate Invariance Theorem); the Built-in Classical-Reduction Rejector therefore honestly filters
//!   them from the exponential-rate headline count (`0` falsely claimed exponential-rate accelerators).
//!
//! - **Lane 11B — Non-Telescoping Asymmetric 2D Deformed & Shift-Deformed WZ Transcendental Series
//!   (`verify_two_index_deformed_sum` & `verify_shift_deformed_two_index_sum`,
//!   `EvidenceLevel::Proved`)**:
//!   Computes exact WZ certificates purely in Rust via exact `BigRational` linear algebra over
//!   `Q[s]/(s^5)` and verifies `5` primitive non-regrouping asymmetric kernels (`D4 (3,1)`,
//!   `D4 (1,3)`, `D5 (4,1)`, `D5 (3,2)`, `D6 (5,1)` at rates `-27/256`, `-256/3125`, `+108/3125`,
//!   `-3125/46656`) under BOTH `TwoIndexDeformedSumCert` (proving equality modulo `(s^5, t^4)`
//!   around `(s, t) = (0, 0)`) and `ShiftDeformedTwoIndexSumCert` (proving shifted coefficients at
//!   orders `a in 1..=4` with `a0 = 1`), grouped strictly as `5` independent families, plus exact
//!   search/obstruction diagnostics for `9D-019` (`2/27`) and `9C-077` (`4/27`).
//!
//! - **Lane 11C — Higher-Order `Proved` Multi-Shift Binomial Polynomial Beta-Differential Core &
//!   Obstruction Families (`verify::verify_proof` L0 `PolyIdentity`, `EvidenceLevel::Proved`)**:
//!   Verifies `80` L0 `PolyIdentity` certificates across `9` independent families (`11C-1..11C-9`)
//!   establishing exact polynomial differential recurrences for `(V_s, C_s)` with
//!   `(t * V_1(t))' = sum_j w_j * t^{Q*j - 1} * (1 - t)^{(P-Q)*j - 1}` and
//!   `Q*(1 - t)*(t * V_s(t))' - Q*C_s = (Q - P*t)*V_{s-1}(t)` (`C_s = ((P - Q)/Q)*V_{s-1}(1)`),
//!   plus the symbolic-`P` universal `Q = 2, p = 3` L0 law in `Q[P, t, u]` and exact degree-`<= 5`
//!   `BigRational` Lagrange non-polynomial obstruction for `Q = 2, p = 4`. Linking these polynomial
//!   differential cores to the infinite binomial series `sum C(Pn+j, Qn) z^n / n^p` relies on the
//!   classical Beta-integral / `ExactBinomialSeriesLiftCert` framework.

use clap::Parser;
use discover::registry::{PCF_SHIFT_WINDOW, TrackBRegistry};
use expr::{Poly, PolyLimits, parse, parse_relation};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Instant;
use verify::deform_series::{
    BivSeries, DeformedWzCert, NkBivPoly, NkTerm, NtScalarPoly, NtScalarTerm,
    ShiftDeformedTwoIndexSumCert, TScalarPoly, TailAxis, TailMajorant, TwoIndexDeformedSumCert,
    TwoIndexWzBoundaryCert, verify_shift_deformed_two_index_sum, verify_two_index_deformed_sum,
};
use verify::pcf::UniPoly;
use verify::pcf::parametric::{
    BivPoly, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert,
    verify_parametric_convergence, verify_parametric_pcf,
};
use verify::{EvidenceLevel, L0Rule, Problem, ProofCert, verify_proof};

const MAX_THREADS: usize = 32;

#[derive(Parser)]
#[command(about = "Stage 11.2 Track B Irreducible Discovery Campaign")]
struct Cli {
    /// Repository root containing TrackBRegistry reference archives.
    #[arg(long, default_value = ".")]
    root: PathBuf,

    /// Emit full JSON report (including exact polynomial coefficients and OEIS sequence terms).
    #[arg(long)]
    json: bool,

    /// Worker thread cap (clamped to 1..=32).
    #[arg(long, default_value_t = MAX_THREADS)]
    threads: usize,
}

// ============================================================================
// Common Exact Rational & Polynomial Utilities (zero unwrap/expect)
// ============================================================================

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn rat_i(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn rat_u(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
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

fn biv(rows: &[&[i64]]) -> discover::Result<BivPoly> {
    BivPoly::from_i64_grid(rows).map_err(|e| format!("biv: {e}").into())
}

fn uni_trim(mut p: Vec<BigRational>) -> Vec<BigRational> {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

fn uni_add(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let len = a.len().max(b.len());
    let mut out = vec![BigRational::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] += c;
    }
    uni_trim(out)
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

fn uni_scale(a: &[BigRational], s: &BigRational) -> Vec<BigRational> {
    if s.is_zero() {
        return Vec::new();
    }
    uni_trim(a.iter().map(|c| c * s).collect())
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

fn uni_eval(poly: &[BigRational], x: &BigRational) -> BigRational {
    let mut acc = BigRational::zero();
    for c in poly.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

fn uni_shift_rat(poly: &[BigRational], shift: &BigRational) -> Vec<BigRational> {
    if poly.is_empty() || shift.is_zero() {
        return uni_trim(poly.to_vec());
    }
    let mut acc: Vec<BigRational> = Vec::new();
    let x_plus_s = vec![shift.clone(), BigRational::one()];
    for c in poly.iter().rev() {
        acc = uni_mul(&acc, &x_plus_s);
        acc = uni_add(&acc, std::slice::from_ref(c));
    }
    uni_trim(acc)
}

fn uni_shift_plus_one(poly: &[BigRational]) -> Vec<BigRational> {
    uni_shift_rat(poly, &BigRational::one())
}

/// Solve an exact linear system `M * x = rhs` over `Q` (allowing free columns, set to 0)
/// and verify every equation in exact `BigRational` arithmetic.
fn solve_linear_rat_any(
    mut mat: Vec<Vec<BigRational>>,
    mut rhs: Vec<BigRational>,
    cols: usize,
) -> Option<Vec<BigRational>> {
    let rows = mat.len();
    let mut piv_col_for_row = vec![None; rows];
    let mut cur_row = 0usize;
    for col in 0..cols {
        let Some(piv) = (cur_row..rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(cur_row, piv);
        rhs.swap(cur_row, piv);
        let inv = mat[cur_row][col].recip();
        for cell in mat[cur_row].iter_mut().take(cols).skip(col) {
            *cell *= &inv;
        }
        rhs[cur_row] *= &inv;
        for r in 0..rows {
            if r == cur_row || mat[r][col].is_zero() {
                continue;
            }
            let f = mat[r][col].clone();
            for c in col..cols {
                let sub = &f * &mat[cur_row][c];
                mat[r][c] -= sub;
            }
            let sub_r = &f * &rhs[cur_row];
            rhs[r] -= sub_r;
        }
        piv_col_for_row[cur_row] = Some(col);
        cur_row += 1;
        if cur_row == rows {
            break;
        }
    }
    for val in rhs.iter().take(rows).skip(cur_row) {
        if !val.is_zero() {
            return None;
        }
    }
    let mut sol = vec![BigRational::zero(); cols];
    for r in 0..cur_row {
        if let Some(c) = piv_col_for_row[r] {
            sol[c] = rhs[r].clone();
        }
    }
    Some(sol)
}

fn uni_deriv(poly: &[BigRational]) -> Vec<BigRational> {
    if poly.len() <= 1 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(poly.len() - 1);
    for (i, c) in poly.iter().enumerate().skip(1) {
        out.push(c * rat_u(i));
    }
    uni_trim(out)
}

fn uni_integrate(poly: &[BigRational]) -> Vec<BigRational> {
    if poly.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigRational::zero(); poly.len() + 1];
    for (i, c) in poly.iter().enumerate() {
        out[i + 1] = c / rat_u(i + 1);
    }
    uni_trim(out)
}

fn format_unipoly_var(coeffs: &[BigRational], var: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (deg, c) in coeffs.iter().enumerate() {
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

fn biv_coeffs_json(poly: &BivPoly) -> Value {
    let rows: Vec<Vec<String>> = poly
        .coeffs
        .iter()
        .map(|row| row.iter().map(ToString::to_string).collect())
        .collect();
    json!(rows)
}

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

/// Asymptotic leading ratio `L(p) = lc_n(a(n, p)) / lc_n(b(n, p))^2` evaluated at `p`,
/// valid when `deg_n(a) == 2 * deg_n(b)`.
fn asymptotic_l_at(pcf: &ParametricPcf, p_val: &BigRational) -> Option<BigRational> {
    let da = pcf.a.deg_n();
    let db = pcf.b.deg_n();
    if da != 2 * db {
        return None;
    }
    let lc_a = uni_eval(pcf.a.coeffs.get(da)?, p_val);
    let lc_b = uni_eval(pcf.b.coeffs.get(db)?, p_val);
    if lc_b.is_zero() {
        return None;
    }
    Some(lc_a / (&lc_b * &lc_b))
}

/// Exact asymptotic Poincaré invariant `L(p) = lc_n(a(n, p)) / lc_n(b(n, p))^2` in `Q(p)`,
/// returned as `(num(p), den(p))` polynomials in `Q[p]` when `deg_n(a) == 2 * deg_n(b)`.
fn asymptotic_l_in_qp(pcf: &ParametricPcf) -> Option<(Vec<BigRational>, Vec<BigRational>)> {
    let da = pcf.a.deg_n();
    let db = pcf.b.deg_n();
    if da != 2 * db {
        return None;
    }
    let lc_a = uni_trim(pcf.a.coeffs.get(da)?.clone());
    let lc_b = uni_trim(pcf.b.coeffs.get(db)?.clone());
    if lc_b.is_empty() {
        return None;
    }
    let lc_b_sq = uni_mul(&lc_b, &lc_b);
    Some((lc_a, lc_b_sq))
}

/// Exact equality `L_1(p) == L_2(p)` in the function field `Q(p)` (zero float64).
fn rational_fn_eq(
    l1: &(Vec<BigRational>, Vec<BigRational>),
    l2: &(Vec<BigRational>, Vec<BigRational>),
) -> bool {
    uni_mul(&l1.0, &l2.1) == uni_mul(&l2.0, &l1.1)
}

/// Exact `BigRational` test for strict hyperbolic asymptotic exponential rate improvement:
/// for hyperbolic PCFs (`1 + 4*L > 0`), `rho(L) = |(1 - sqrt(1 + 4L)) / (1 + sqrt(1 + 4L))|`
/// satisfies `(s + 1/s)^2 - 4 = 16 * L^2 / (1 + 4L)` where `s = sqrt(1 + 4L)`.
/// Thus `rho(L_new) < rho(L_old)` holds iff `L_new^2 / (1 + 4 * L_new) < L_old^2 / (1 + 4 * L_old)`
/// in exact `Q` (zero floating-point comparison).
fn exact_hyperbolic_rate_strictly_improves(l_old: &BigRational, l_new: &BigRational) -> bool {
    let d_old = BigRational::one() + rat_i(4) * l_old;
    let d_new = BigRational::one() + rat_i(4) * l_new;
    if !d_old.is_positive() || !d_new.is_positive() {
        return false;
    }
    let h_old = (l_old * l_old) / d_old;
    let h_new = (l_new * l_new) / d_new;
    h_new < h_old
}

// ============================================================================
// Built-in Classical-Reduction Rejector (enforced in Rust before emitting)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum RejectReason {
    StrideGtOne { stride: usize },
    KnownScalingEquivalence { source: String },
    TelescopingEulerFactor { shared_factor: String },
    ReducibleBlockTriangular3x3,
    Classical2F1OrPowerAnchor { anchor_kind: String },
    NonImprovingExponentialRate { l_old: String, l_new: String },
    RationalGosperTelescope { boundary: String },
    RegroupingOrShiftDuplicate { reason: String },
    WeightZeroLambertLog,
    Stage2To4UnitLowOrder { p: usize, q: usize, power: usize },
    DuplicateIndependentFamilyKey { key: String },
}

impl std::fmt::Display for RejectReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StrideGtOne { stride } => {
                write!(f, "stride={stride} > 1 (classical contraction)")
            }
            Self::KnownScalingEquivalence { source } => {
                write!(f, "g(n) equivalence scaling of known PCF ({source})")
            }
            Self::TelescopingEulerFactor { shared_factor } => {
                write!(
                    f,
                    "telescoping Euler factor gcd(u(n), v(n+1)) = {shared_factor}"
                )
            }
            Self::ReducibleBlockTriangular3x3 => {
                write!(f, "reducible block-triangular 3x3 CMF lift")
            }
            Self::Classical2F1OrPowerAnchor { anchor_kind } => {
                write!(
                    f,
                    "classical {anchor_kind} anchor covered by Gauss CF in Cohen 2607.06581"
                )
            }
            Self::NonImprovingExponentialRate { l_old, l_new } => {
                write!(
                    f,
                    "non-improving asymptotic exponential rate: L_old(p)={l_old} == L_new(p)={l_new} (rho_new == rho_old)"
                )
            }
            Self::RationalGosperTelescope { boundary } => {
                write!(
                    f,
                    "rational-evaluating 1-line Gosper telescope ({boundary})"
                )
            }
            Self::RegroupingOrShiftDuplicate { reason } => {
                write!(f, "regrouping or parameter-shift duplicate ({reason})")
            }
            Self::WeightZeroLambertLog => {
                write!(f, "weight-0 Lambert log identity (6B classical corollary)")
            }
            Self::Stage2To4UnitLowOrder { p, q, power } => {
                write!(
                    f,
                    "unit-ratio C({p}n, {q}n) low order power={power} <= 5 already covered by Stage 2/4 FC-MS"
                )
            }
            Self::DuplicateIndependentFamilyKey { key } => {
                write!(f, "duplicate independent family key '{key}'")
            }
        }
    }
}

struct RejectorLogEntry {
    lane: &'static str,
    candidate: String,
    is_selftest: bool,
    reason: String,
}

/// Mathematical artifact submitted to the PCF Classical-Reduction Rejector (zero caller verdict hints).
enum PcfCandidateArtifact<'a> {
    /// Standard stride-1 parametric PCF paired with its independent `ParametricPcfCert`.
    Parametric {
        target: &'a ParametricPcf,
        cert: &'a ParametricPcfCert,
    },
    /// Multi-step contracted PCF represented by its explicit companion-step matrix sequence
    /// (stride is computed directly as `steps.len()`).
    ContractedSteps { steps: Vec<[[BivPoly; 2]; 2]> },
    /// 3x3 CMF recurrence matrix inspected directly for invariant coordinate subspaces
    /// (block-triangular reducibility).
    CmfLift3x3 { matrix: [[BivPoly; 3]; 3] },
}

/// Exact scaling-invariant `(s, t)`-deformed WZ kernel fingerprint: rational ratios
/// `(p_n / q_n, p_k / q_k)` evaluated in `BivSeries` on `(n_start + dn, k_start + dk)`
/// for `dn in 0..3, dk in 0..2`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct WzKernelFingerprint {
    ratios_n: Vec<BivSeries>,
    ratios_k: Vec<BivSeries>,
}

/// Exact `s = 0, t = 0` scalar WZ kernel fingerprint (`(p_n/q_n, p_k/q_k)` in `Q` on the 3x2 grid).
type WzScalarFingerprint = Vec<BigRational>;

fn cert_immediate_source(cert: &ParametricPcfCert) -> Option<&ParametricPcf> {
    match cert {
        ParametricPcfCert::EulerDirect { .. } => None,
        ParametricPcfCert::BauerMuir { source, .. }
        | ParametricPcfCert::MatrixGauge { source, .. } => Some(source),
    }
}

fn cert_root_euler(cert: &ParametricPcfCert) -> Option<(&BivPoly, &BivPoly)> {
    let mut cur = cert;
    loop {
        match cur {
            ParametricPcfCert::EulerDirect { u, v, .. } => return Some((u, v)),
            ParametricPcfCert::BauerMuir { source_cert, .. }
            | ParametricPcfCert::MatrixGauge { source_cert, .. } => cur = source_cert,
        }
    }
}

/// Detect whether a 3x3 `BivPoly` matrix has a proper invariant coordinate subspace
/// (block-triangular reducibility) by checking all 6 non-empty proper subsets of `{0, 1, 2}`.
fn detect_block_triangular_3x3(m: &[[BivPoly; 3]; 3]) -> Option<String> {
    for mask in 1u8..7u8 {
        let mut all_zero = true;
        for (i, row) in m.iter().enumerate() {
            if (mask & (1 << i)) == 0 {
                continue;
            }
            for (j, entry) in row.iter().enumerate() {
                if (mask & (1 << j)) == 0 && !entry.is_zero() {
                    all_zero = false;
                    break;
                }
            }
            if !all_zero {
                break;
            }
        }
        if all_zero {
            let idxs: Vec<String> = (0..3)
                .filter(|&i| (mask & (1 << i)) != 0)
                .map(|i| i.to_string())
                .collect();
            return Some(format!("invariant coordinate block {{{}}}", idxs.join(",")));
        }
    }
    None
}

/// Programmatically detect classical `${}_1F_0$` (`(1 + c/p)^alpha`) and `${}_2F_1(a, b; c; z/p)`
/// anchors directly from the root Euler ratio `u(n, p) / v(n, p)`:
/// after cancelling `gcd(u, v)` in `Q[n]`, a `${}_1F_0` or `${}_2F_1(1, b; c)` anchor has
/// `deg_n(u_red) <= 1 && deg_n(v_red) <= 1`, and a general `${}_2F_1(a, b; c)` anchor has
/// `deg_n(u_red) <= 2 && deg_n(v_red) <= 2` with `n | v_red(n)` (i.e. `v_red(0) == 0`).
fn detect_classical_2f1_or_power(
    u: &BivPoly,
    v: &BivPoly,
    p_sample: &BigRational,
) -> Option<String> {
    let u_n = uni_trim(u.eval_p(p_sample).coeffs);
    let v_n = uni_trim(v.eval_p(p_sample).coeffs);
    if u_n.is_empty() || v_n.is_empty() {
        return Some("degenerate zero Euler polynomial".to_string());
    }
    let g = uni_gcd(&u_n, &v_n);
    let u_red = uni_div_exact(&u_n, &g).unwrap_or(u_n);
    let v_red = uni_div_exact(&v_n, &g).unwrap_or(v_n);
    let du = u_red.len().saturating_sub(1);
    let dv = v_red.len().saturating_sub(1);
    if du <= 1 && dv <= 1 {
        return Some(format!(
            "reduced Euler ratio deg_n=({du},{dv}) <= 1 (1F0 power or 2F1(1,b;c))"
        ));
    }
    if du <= 2 && dv <= 2 && v_red.first().is_none_or(Zero::is_zero) {
        return Some(format!(
            "reduced Euler ratio deg_n=({du},{dv}) with n | v(n) (classical 2F1(a,b;c))"
        ));
    }
    None
}

/// Evaluate the `s = 0, t = 0` slice of `poly(n, k)` at fixed `n = n_val` as a polynomial in `Q[k]`.
fn nk_eval_s0_t0_fixed_n(poly: &NkBivPoly, n_val: usize) -> Vec<BigRational> {
    let max_k = poly.terms.iter().map(|t| t.deg_k).max().unwrap_or(0);
    let mut out = vec![BigRational::zero(); max_k + 1];
    let nb = BigInt::from(n_val);
    for t in &poly.terms {
        let c0 = &t.coeff.coeffs[0][0];
        if c0.is_zero() {
            continue;
        }
        let scale = BigRational::from_integer(nb.pow(t.deg_n as u32));
        out[t.deg_k] += c0 * scale;
    }
    uni_trim(out)
}

/// Evaluate the `s = 0, t = 0` slice of `poly(n, k)` at fixed `k = k_val` as a polynomial in `Q[n]`.
fn nk_eval_s0_t0_fixed_k(poly: &NkBivPoly, k_val: usize) -> Vec<BigRational> {
    let max_n = poly.terms.iter().map(|t| t.deg_n).max().unwrap_or(0);
    let mut out = vec![BigRational::zero(); max_n + 1];
    let kb = BigInt::from(k_val);
    for t in &poly.terms {
        let c0 = &t.coeff.coeffs[0][0];
        if c0.is_zero() {
            continue;
        }
        let scale = BigRational::from_integer(kb.pow(t.deg_k as u32));
        out[t.deg_n] += c0 * scale;
    }
    uni_trim(out)
}

/// Exact rational Gosper's algorithm in `Q[k]`: given `F(k + 1) / F(k) = p(k) / q(k)`,
/// finds a polynomial `x(k)` satisfying Gosper's equation `a(k)*x(k + 1) - b(k - 1)*x(k) = c(k)`
/// when `F(k)` has a rational-multiple hypergeometric antidifference (1-line Gosper telescope).
fn gosper_rational_antidifference(
    p: &[BigRational],
    q: &[BigRational],
) -> Option<Vec<BigRational>> {
    let p_t = uni_trim(p.to_vec());
    let q_t = uni_trim(q.to_vec());
    if p_t.is_empty() || q_t.is_empty() {
        return None;
    }
    let g0 = uni_gcd(&p_t, &q_t);
    let mut a = uni_div_exact(&p_t, &g0)?;
    let mut b = uni_div_exact(&q_t, &g0)?;
    let mut c = vec![BigRational::one()];

    for j in 1..=8usize {
        loop {
            let b_shift = uni_shift_rat(&b, &rat_u(j));
            let g = uni_gcd(&a, &b_shift);
            if g.len() <= 1 {
                break;
            }
            a = uni_div_exact(&a, &g)?;
            let g_back = uni_shift_rat(&g, &rat_i(-(j as i64)));
            b = uni_div_exact(&b, &g_back)?;
            for i in 1..=j {
                c = uni_mul(&c, &uni_shift_rat(&g, &rat_i(-(i as i64))));
            }
        }
    }

    let b_prev = uni_shift_rat(&b, &rat_i(-1));
    let da = a.len().saturating_sub(1);
    let dc = c.len().saturating_sub(1);
    let p_minus = uni_sub(&a, &b_prev);
    let p_plus = uni_add(&a, &b_prev);
    let dm = if p_minus.is_empty() {
        None
    } else {
        Some(p_minus.len() - 1)
    };
    let dp = if p_plus.is_empty() {
        None
    } else {
        Some(p_plus.len() - 1)
    };

    let deg_bound = if let Some(d) = dm
        && (dp.is_none() || dm >= dp)
    {
        if dc < d {
            return None;
        }
        dc - d
    } else if da == 0 {
        dc + 1
    } else {
        let a_prev_c = a.get(da - 1).cloned().unwrap_or_else(BigRational::zero);
        let b_prev_c = b_prev
            .get(da - 1)
            .cloned()
            .unwrap_or_else(BigRational::zero);
        let c_diff = a_prev_c - b_prev_c;
        let m0_rat = -c_diff / &a[da];
        let m0_opt = if m0_rat.denom().is_one() && !m0_rat.is_negative() {
            m0_rat.numer().to_usize()
        } else {
            None
        };
        let base_deg = if dc + 1 >= da {
            Some(dc + 1 - da)
        } else {
            None
        };
        match (base_deg, m0_opt) {
            (Some(b1), Some(b2)) => b1.max(b2),
            (Some(b1), None) => b1,
            (None, Some(b2)) => b2,
            (None, None) => return None,
        }
    };
    let deg_bound = deg_bound.min(12);
    let cols = deg_bound + 1;
    let mut basis_cols: Vec<Vec<BigRational>> = Vec::with_capacity(cols);
    let mut rows = c.len();
    for j in 0..cols {
        let mut xj = vec![BigRational::zero(); j + 1];
        xj[j] = BigRational::one();
        let xj1 = uni_shift_plus_one(&xj);
        let col_poly = uni_sub(&uni_mul(&a, &xj1), &uni_mul(&b_prev, &xj));
        rows = rows.max(col_poly.len());
        basis_cols.push(col_poly);
    }
    let mut mat = vec![vec![BigRational::zero(); cols]; rows];
    let mut rhs = vec![BigRational::zero(); rows];
    for (r, v) in c.iter().enumerate() {
        rhs[r] = v.clone();
    }
    for (col_idx, col_poly) in basis_cols.iter().enumerate() {
        for (r, v) in col_poly.iter().enumerate() {
            mat[r][col_idx] = v.clone();
        }
    }
    let x = uni_trim(solve_linear_rat_any(mat, rhs, cols)?);
    let check = uni_sub(&uni_mul(&a, &uni_shift_plus_one(&x)), &uni_mul(&b_prev, &x));
    if check == c { Some(x) } else { None }
}

/// Detect unreduced bivariate common polynomial factors in `(p_n, q_n)` or `(p_k, q_k)`
/// (such as Dougall `${}_5F_4(1)` with `db = da/2` reducing to Dixon `${}_3F_2(1)`).
fn detect_wz_common_factor(cert: &DeformedWzCert) -> Option<String> {
    let probe_offsets = [17usize, 19, 23, 29];
    let mut shared_n = Vec::new();
    for &dk in &probe_offsets {
        let kv = cert.k_start + dk;
        let pn = nk_eval_s0_t0_fixed_k(&cert.p_n, kv);
        let qn = nk_eval_s0_t0_fixed_k(&cert.q_n, kv);
        let g = uni_gcd(&pn, &qn);
        if g.len() <= 1 {
            shared_n.clear();
            break;
        }
        shared_n.push(format_unipoly_var(&g, "n"));
    }
    if shared_n.len() == probe_offsets.len() {
        return Some(format!(
            "unreduced bivariate factor in p_n/q_n (at k={}: gcd={}) — classical hypergeometric reduction",
            cert.k_start + probe_offsets[0],
            shared_n[0]
        ));
    }

    let mut shared_k = Vec::new();
    for &dn in &probe_offsets {
        let nv = cert.n_start + dn;
        let pk = nk_eval_s0_t0_fixed_n(&cert.p_k, nv);
        let qk = nk_eval_s0_t0_fixed_n(&cert.q_k, nv);
        let g = uni_gcd(&pk, &qk);
        if g.len() <= 1 {
            shared_k.clear();
            break;
        }
        shared_k.push(format_unipoly_var(&g, "k"));
    }
    if shared_k.len() == probe_offsets.len() {
        return Some(format!(
            "unreduced bivariate factor in p_k/q_k (at n={}: gcd={}) — classical hypergeometric reduction",
            cert.n_start + probe_offsets[0],
            shared_k[0]
        ));
    }
    None
}

/// Strip common and 1-step telescoping factors from `(P(n), Q(n))` at a fixed `k`,
/// then check whether `(P_red(n), Q_red(n))` is an exact `m`-step regrouping (`m in 2..=4`)
/// via exact `gcd(P_red(n), P_red(n + 1/m))` and `gcd(Q_red(n), Q_red(n + 1/m))`.
fn regrouping_steps_at_k(cert: &DeformedWzCert, k_val: usize) -> Vec<usize> {
    let mut p = nk_eval_s0_t0_fixed_k(&cert.p_n, k_val);
    let mut q = nk_eval_s0_t0_fixed_k(&cert.q_n, k_val);
    let g0 = uni_gcd(&p, &q);
    if g0.len() > 1 {
        p = uni_div_exact(&p, &g0).unwrap_or(p);
        q = uni_div_exact(&q, &g0).unwrap_or(q);
    }
    for _ in 0..8 {
        let g_dn = uni_gcd(&p, &uni_shift_rat(&q, &rat_i(-1)));
        if g_dn.len() > 1 {
            p = uni_div_exact(&p, &g_dn).unwrap_or(p);
            q = uni_div_exact(&q, &uni_shift_plus_one(&g_dn)).unwrap_or(q);
            continue;
        }
        let g_up = uni_gcd(&uni_shift_rat(&p, &rat_i(-1)), &q);
        if g_up.len() > 1 {
            p = uni_div_exact(&p, &uni_shift_plus_one(&g_up)).unwrap_or(p);
            q = uni_div_exact(&q, &g_up).unwrap_or(q);
            continue;
        }
        break;
    }
    let dp = p.len().saturating_sub(1);
    let dq = q.len().saturating_sub(1);
    let mut matches = Vec::new();
    for m in 2..=4usize {
        if dp < m || dq < m || !dp.is_multiple_of(m) || !dq.is_multiple_of(m) {
            continue;
        }
        let step = rat(1, m as i64);
        let gp = uni_gcd(&p, &uni_shift_rat(&p, &step));
        let gq = uni_gcd(&q, &uni_shift_rat(&q, &step));
        let dgp = gp.len().saturating_sub(1);
        let dgq = gq.len().saturating_sub(1);
        if dgp * m >= (m - 1) * dp && dgq * m >= (m - 1) * dq {
            matches.push(m);
        }
    }
    matches
}

fn detect_wz_regrouping_step(cert: &DeformedWzCert) -> Option<String> {
    let m1 = regrouping_steps_at_k(cert, cert.k_start + 17);
    let m2 = regrouping_steps_at_k(cert, cert.k_start + 19);
    for m in m1 {
        if m2.contains(&m) {
            return Some(format!(
                "exact {m}-step regrouping F({m}*n, k) detected via P(n+1/{m}) & Q(n+1/{m}) polynomial GCD"
            ));
        }
    }
    None
}

fn compute_wz_fingerprints(
    cert: &DeformedWzCert,
) -> Option<(WzKernelFingerprint, WzScalarFingerprint)> {
    let mut ratios_n = Vec::with_capacity(6);
    let mut ratios_k = Vec::with_capacity(6);
    let mut scalar = Vec::with_capacity(12);
    for dn in 0..3usize {
        for dk in 0..2usize {
            let nv = (cert.n_start + dn) as i64;
            let kv = (cert.k_start + dk) as i64;
            let pn = cert.p_n.eval(nv, kv).ok()?;
            let qn = cert.q_n.eval(nv, kv).ok()?;
            let rn = pn.div(&qn).ok()?;
            let pk = cert.p_k.eval(nv, kv).ok()?;
            let qk = cert.q_k.eval(nv, kv).ok()?;
            let rk = pk.div(&qk).ok()?;
            scalar.push(rn.coeffs[0][0].clone());
            scalar.push(rk.coeffs[0][0].clone());
            ratios_n.push(rn);
            ratios_k.push(rk);
        }
    }
    Some((WzKernelFingerprint { ratios_n, ratios_k }, scalar))
}

fn flip_s_biv_series(s: &BivSeries) -> BivSeries {
    let mut out = s.clone();
    for (a, row) in out.coeffs.iter_mut().enumerate() {
        if a % 2 == 1 {
            for c in row.iter_mut() {
                *c = -c.clone();
            }
        }
    }
    out
}

fn flip_s_fingerprint(fp: &WzKernelFingerprint) -> WzKernelFingerprint {
    WzKernelFingerprint {
        ratios_n: fp.ratios_n.iter().map(flip_s_biv_series).collect(),
        ratios_k: fp.ratios_k.iter().map(flip_s_biv_series).collect(),
    }
}

fn flip_s_nk_poly(poly: &NkBivPoly) -> NkBivPoly {
    NkBivPoly {
        max_s: poly.max_s,
        max_t: poly.max_t,
        terms: poly
            .terms
            .iter()
            .map(|t| NkTerm {
                deg_n: t.deg_n,
                deg_k: t.deg_k,
                coeff: flip_s_biv_series(&t.coeff),
            })
            .collect(),
    }
}

/// Apply the exact `s -> -s` automorphism to a `TwoIndexDeformedSumCert`.
fn flip_s_wz_cert(cert: &TwoIndexDeformedSumCert) -> TwoIndexDeformedSumCert {
    let mut out = cert.clone();
    out.wz_cert.p_n = flip_s_nk_poly(&cert.wz_cert.p_n);
    out.wz_cert.q_n = flip_s_nk_poly(&cert.wz_cert.q_n);
    out.wz_cert.p_k = flip_s_nk_poly(&cert.wz_cert.p_k);
    out.wz_cert.q_k = flip_s_nk_poly(&cert.wz_cert.q_k);
    out.wz_cert.cert_num = flip_s_nk_poly(&cert.wz_cert.cert_num);
    out.wz_cert.cert_den = flip_s_nk_poly(&cert.wz_cert.cert_den);
    out
}

/// Build the exact `s = 0, t = 0` scalar `(r_n, r_k)` fingerprint for an asymmetric `(c1, c2)`
/// kernel (used to index Stage 6 `6A-1`, `6A-2`, `6A-3` in the Rejector).
fn asymmetric_scalar_fingerprint(c1: usize, c2: usize) -> Option<WzScalarFingerprint> {
    let d_sum = c1 + c2;
    let sign_n = if c2 % 2 == 1 { rat_i(-1) } else { rat_i(1) };
    let mut scalar = Vec::with_capacity(12);
    for dn in 0..3usize {
        for dk in 0..2usize {
            let n = dn as i64;
            let u = (dk + 1) as i64;
            let mut pn = sign_n.clone() * rat_i(u + (c2 as i64) * n);
            for j in 0..c1 {
                pn *= rat_i((c1 as i64) * n + 1 + (j as i64));
            }
            for j in 0..c2 {
                pn *= rat_i((c2 as i64) * n + 1 + (j as i64));
            }
            let mut qn = rat_i(u + (c2 as i64) * (n + 1));
            for j in 1..=d_sum {
                qn *= rat_i((d_sum as i64) * n + u + (j as i64));
            }
            let pk = rat_i(u) * rat_i(u + (c2 as i64) * n);
            let qk = rat_i(u + (d_sum as i64) * n + 1) * rat_i(u + (c2 as i64) * n + 1);
            if qn.is_zero() || qk.is_zero() {
                return None;
            }
            scalar.push(pn / qn);
            scalar.push(pk / qk);
        }
    }
    Some(scalar)
}

/// Build the exact `s = 0, t = 0` scalar `(r_n, r_k)` fingerprint for Stage 8 `Row 138`.
fn row138_scalar_fingerprint() -> WzScalarFingerprint {
    let mut scalar = Vec::with_capacity(12);
    for dn in 0..3usize {
        for dk in 0..2usize {
            let n = dn as i64;
            let t = dk as i64;
            let pn = rat_i((n + 1) * (2 * t + n + 1) * (2 * t + 2 * n + 1));
            let qn = rat_i((2 * n + 1) * (2 * t + 2 * n + 3) * (2 * t + 2 * n + 3));
            let pk = rat_i((2 * t + 2 * n + 1) * (2 * t + n + 1) * (2 * t + n + 2));
            let qk = rat_i(2 * (t + 1) * (2 * t + 2 * n + 3) * (2 * t + 2 * n + 3));
            scalar.push(pn / qn);
            scalar.push(pk / qk);
        }
    }
    scalar
}

struct ClassicalReductionRejector {
    known_pcf_ratios: BTreeSet<[BigRational; 13]>,
    known_wz_s0_fingerprints: BTreeMap<WzScalarFingerprint, String>,
    accepted_wz_fingerprints: Vec<(String, WzKernelFingerprint)>,
    accepted_family_keys: BTreeSet<String>,
    rejections: Vec<RejectorLogEntry>,
}

impl ClassicalReductionRejector {
    fn build(registry: &TrackBRegistry) -> discover::Result<Self> {
        // 1. Index ALL 800 exact 13-ratio tail vectors from TrackBRegistry (32 reference classes).
        let mut known_pcf_ratios: BTreeSet<[BigRational; 13]> = registry
            .pcf_index()
            .keys()
            .map(|k| k.ratios.clone())
            .collect();

        // 2. Index Stage 4/6 `6C-1..3` tail ratios across p in {2, 3, 4, 5, 6, 7, 8, 10}.
        let p_grid = [2i64, 3, 4, 5, 6, 7, 8, 10];
        let mut add_tail = |a: &BivPoly, b: &BivPoly| {
            let pcf = ParametricPcf {
                param: "p".to_string(),
                p_min: rat_i(2),
                b0: BivPoly::one(),
                a1: None,
                b1: None,
                a2: None,
                b2: None,
                a_overrides: Vec::new(),
                b_overrides: Vec::new(),
                a: a.clone(),
                b: b.clone(),
            };
            for &pv in &p_grid {
                let pr = rat_i(pv);
                for off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
                    if let Some(v) = exact_tail_ratios(&pcf, &pr, off) {
                        known_pcf_ratios.insert(v);
                    }
                }
            }
        };

        // 6C-1: 2F1(1, 1; r+1/2; -1/(4p)) depths 0..=4
        let n_p = BivPoly::var_n();
        let p_p = BivPoly::var_p();
        for r in 1..=4i64 {
            for k in 0..=4i64 {
                let a = n_p
                    .scale(&rat_i(2))
                    .mul(&p_p)
                    .and_then(|x| x.mul(&n_p.sub(&BivPoly::one())))
                    .and_then(|x| x.mul(&n_p.sub(&BivPoly::from_i64(k))))
                    .and_then(|x| {
                        x.mul(
                            &n_p.scale(&rat_i(2))
                                .add(&BivPoly::from_i64(2 * r - 2 * k - 3)),
                        )
                    })
                    .map_err(|e| format!("6C-1 index: {e}"))?;
                let b = p_p
                    .scale(&rat_i(4))
                    .sub(&BivPoly::one())
                    .mul(&n_p)
                    .and_then(|x| x.mul(&n_p))
                    .map_err(|e| format!("6C-1 index b: {e}"))?
                    .add(
                        &p_p.scale(&rat_i(4 * r - 2))
                            .add(&BivPoly::from_i64(2 * k))
                            .mul(&n_p)
                            .map_err(|e| format!("6C-1 index b2: {e}"))?,
                    );
                add_tail(&a, &b);
            }
        }
        // 6C-2: Lerch-arctan q in {2,3,4} depths 0..=3
        for q in 2..=4i64 {
            for k in 0..=3i64 {
                let lin = n_p
                    .scale(&rat_i(q))
                    .add(&BivPoly::from_i64(-(k + 1) * q + 1));
                let a = n_p
                    .mul(&p_p)
                    .and_then(|x| x.mul(&n_p.sub(&BivPoly::one())))
                    .and_then(|x| x.mul(&lin))
                    .and_then(|x| x.mul(&lin))
                    .map_err(|e| format!("6C-2 index: {e}"))?;
                let b = p_p
                    .sub(&BivPoly::one())
                    .scale(&rat_i(q))
                    .mul(&n_p)
                    .and_then(|x| x.mul(&n_p))
                    .map_err(|e| format!("6C-2 index b: {e}"))?
                    .add(
                        &p_p.add(&BivPoly::from_i64((2 * k + 1) * q - 1))
                            .mul(&n_p)
                            .map_err(|e| format!("6C-2 index b2: {e}"))?,
                    );
                add_tail(&a, &b);
            }
        }
        // 6C-3: (1+1/p)^(-1/q) q in {2,3} depths 0..=3
        for q in 2..=3i64 {
            for k in 0..=3i64 {
                let lin = n_p
                    .scale(&rat_i(q))
                    .add(&BivPoly::from_i64(-(k + 1) * q + 1));
                let a = n_p
                    .scale(&rat_i(q))
                    .mul(&p_p)
                    .and_then(|x| x.mul(&n_p.sub(&BivPoly::one())))
                    .and_then(|x| x.mul(&n_p.sub(&BivPoly::from_i64(k + 1))))
                    .and_then(|x| x.mul(&lin))
                    .map_err(|e| format!("6C-3 index: {e}"))?;
                let b = p_p
                    .sub(&BivPoly::one())
                    .scale(&rat_i(q))
                    .mul(&n_p)
                    .and_then(|x| x.mul(&n_p))
                    .map_err(|e| format!("6C-3 index b: {e}"))?
                    .add(
                        &BivPoly::from_i64((2 * k + 1) * q - 1)
                            .mul(&n_p)
                            .map_err(|e| format!("6C-3 index b2: {e}"))?,
                    );
                add_tail(&a, &b);
            }
        }

        // 3. Index known Stage 6 / Stage 8 WZ kernel fingerprints (`6A-1`, `6A-2`, `6A-3`, `Row 138`).
        let mut known_wz_s0_fingerprints = BTreeMap::new();
        for (label, c1, c2) in [
            ("Stage6_6A-1_D2(1,1)", 1usize, 1usize),
            ("Stage6_6A-2_D3(2,1)", 2, 1),
            ("Stage6_6A-3_D3(1,2)", 1, 2),
        ] {
            if let Some(fp) = asymmetric_scalar_fingerprint(c1, c2) {
                known_wz_s0_fingerprints.insert(fp, label.to_string());
            }
        }
        known_wz_s0_fingerprints.insert(
            row138_scalar_fingerprint(),
            "Stage8_Row138_TrackBRegistry_v7:138".to_string(),
        );

        Ok(Self {
            known_pcf_ratios,
            known_wz_s0_fingerprints,
            accepted_wz_fingerprints: Vec::new(),
            accepted_family_keys: BTreeSet::new(),
            rejections: Vec::new(),
        })
    }

    fn log_reject(
        &mut self,
        lane: &'static str,
        candidate: &str,
        is_selftest: bool,
        r: &RejectReason,
    ) {
        self.rejections.push(RejectorLogEntry {
            lane,
            candidate: candidate.to_string(),
            is_selftest,
            reason: r.to_string(),
        });
    }

    /// Programmatically inspect a PCF certificate/artifact against all 6 Classical-Reduction Rejector
    /// rules (zero caller-supplied verdict booleans/strings; exact `Q(p)` and `BigRational` rate check).
    fn screen_pcf(
        &mut self,
        lane: &'static str,
        candidate: &str,
        is_selftest: bool,
        artifact: &PcfCandidateArtifact<'_>,
        p_check: &[i64],
    ) -> Result<(), RejectReason> {
        let (target_pcf, cert) = match artifact {
            PcfCandidateArtifact::ContractedSteps { steps } => {
                let stride = steps.len();
                if stride > 1 {
                    let r = RejectReason::StrideGtOne { stride };
                    self.log_reject(lane, candidate, is_selftest, &r);
                    return Err(r);
                }
                let r = RejectReason::NonImprovingExponentialRate {
                    l_old: "undefined".to_string(),
                    l_new: "undefined".to_string(),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
            PcfCandidateArtifact::CmfLift3x3 { matrix } => {
                if detect_block_triangular_3x3(matrix).is_some() {
                    let r = RejectReason::ReducibleBlockTriangular3x3;
                    self.log_reject(lane, candidate, is_selftest, &r);
                    return Err(r);
                }
                return Ok(());
            }
            PcfCandidateArtifact::Parametric { target, cert } => (*target, *cert),
        };

        // Rule 1 (Parametric): reject MatrixGauge with non-unit shift stride |shift| > 1.
        if let ParametricPcfCert::MatrixGauge { shift, .. } = cert
            && shift.unsigned_abs() > 1
        {
            let r = RejectReason::StrideGtOne {
                stride: shift.unsigned_abs() as usize,
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }

        // Rules 3 & 5: walk the certificate chain to the root EulerDirect `(u, v)` and inspect
        // directly for classical 2F1 / (1 + 1/p)^alpha anchors and telescoping Euler factors.
        if let Some((u, v)) = cert_root_euler(cert) {
            let pv = target_pcf.p_min.clone();
            if let Some(kind) = detect_classical_2f1_or_power(u, v, &pv) {
                let r = RejectReason::Classical2F1OrPowerAnchor { anchor_kind: kind };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
            let u_n = u.eval_p(&pv).coeffs;
            let v_n1 = uni_shift_plus_one(&v.eval_p(&pv).coeffs);
            let g = uni_gcd(&u_n, &v_n1);
            if g.len() > 1 {
                let r = RejectReason::TelescopingEulerFactor {
                    shared_factor: format_unipoly_var(&g, "n"),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
        }

        let source_pcf = cert_immediate_source(cert).unwrap_or(target_pcf);

        // Rule 2: check exact g(n) scaling equivalence against source_pcf AND all known
        // TrackBRegistry / Stage 4–6 `6C` PCFs.
        for &pv in p_check {
            let pr = rat_i(pv);
            if pr < target_pcf.p_min {
                continue;
            }
            if cert_immediate_source(cert).is_some()
                && let (Some(r_src), Some(r_tgt)) = (
                    exact_tail_ratios(source_pcf, &pr, 20),
                    exact_tail_ratios(target_pcf, &pr, 20),
                )
                && r_src == r_tgt
            {
                let r = RejectReason::KnownScalingEquivalence {
                    source: format!("source_euler_at_p={pv}"),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
            for off in PCF_SHIFT_WINDOW[0]..=PCF_SHIFT_WINDOW[1] {
                if let Some(r_tgt) = exact_tail_ratios(target_pcf, &pr, off)
                    && self.known_pcf_ratios.contains(&r_tgt)
                {
                    let r = RejectReason::KnownScalingEquivalence {
                        source: format!("registry_or_6C_at_p={pv}_off={off}"),
                    };
                    self.log_reject(lane, candidate, is_selftest, &r);
                    return Err(r);
                }
            }
        }

        // Rule 6: exact asymptotic exponential rate comparison in Q(p) and exact BigRational
        // `L^2 / (1 + 4L)` (zero float64).
        let p_test = target_pcf.p_min.clone() + rat_i(1);
        let p_test2 = target_pcf.p_min.clone() + rat_i(2);
        let l_old_qp = asymptotic_l_in_qp(source_pcf);
        let l_new_qp = asymptotic_l_in_qp(target_pcf);
        let l_old_v = asymptotic_l_at(source_pcf, &p_test);
        let l_new_v = asymptotic_l_at(target_pcf, &p_test);
        let l_old_v2 = asymptotic_l_at(source_pcf, &p_test2);
        let l_new_v2 = asymptotic_l_at(target_pcf, &p_test2);

        match (l_old_qp, l_new_qp, l_old_v, l_new_v, l_old_v2, l_new_v2) {
            (Some(lo_qp), Some(ln_qp), Some(lo), Some(ln), Some(lo2), Some(ln2)) => {
                let same_in_qp = rational_fn_eq(&lo_qp, &ln_qp);
                let strictly_faster = !same_in_qp
                    && exact_hyperbolic_rate_strictly_improves(&lo, &ln)
                    && exact_hyperbolic_rate_strictly_improves(&lo2, &ln2);
                if !strictly_faster {
                    let r = RejectReason::NonImprovingExponentialRate {
                        l_old: lo.to_string(),
                        l_new: ln.to_string(),
                    };
                    self.log_reject(lane, candidate, is_selftest, &r);
                    return Err(r);
                }
            }
            _ => {
                let r = RejectReason::NonImprovingExponentialRate {
                    l_old: "undefined".to_string(),
                    l_new: "undefined".to_string(),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
        }
        Ok(())
    }

    /// Programmatically inspect an actual `TwoIndexDeformedSumCert` (and optional
    /// `ShiftDeformedTwoIndexSumCert`) against:
    /// (a) 1-line rational Gosper telescoping at `n = n_start`,
    /// (b) unreduced bivariate common factors (`Dougall -> Dixon` reduction),
    /// (c) exact `m`-step regrouping `F(m*n, k)` (`m in 2..=4`),
    /// (d) `s -> -s` sign-flip symmetry and duplicates against accepted certs, and
    /// (e) `TrackBRegistry` / `6A-1..3` / `Row 138` fingerprint collisions.
    fn screen_wz_cert(
        &mut self,
        lane: &'static str,
        candidate: &str,
        is_selftest: bool,
        two_index_cert: &TwoIndexDeformedSumCert,
        shift_cert: Option<&ShiftDeformedTwoIndexSumCert>,
    ) -> Result<(), RejectReason> {
        let wz = &two_index_cert.wz_cert;

        // (a) Trivial zero certificate or rational-evaluating 1-line Gosper telescope at n = n_start.
        let pk0 = nk_eval_s0_t0_fixed_n(&wz.p_k, wz.n_start);
        let qk0 = nk_eval_s0_t0_fixed_n(&wz.q_k, wz.n_start);
        if wz.cert_num.terms.is_empty() || pk0 == qk0 {
            let r = RejectReason::RationalGosperTelescope {
                boundary: "degenerate zero cert_num or trivial p_k(n0,k) == q_k(n0,k)".to_string(),
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }
        if let Some(x_sol) = gosper_rational_antidifference(&pk0, &qk0) {
            let r = RejectReason::RationalGosperTelescope {
                boundary: format!(
                    "F({},k) ratio ({})/({}) admits exact Gosper antidifference x(k) = {}",
                    wz.n_start,
                    format_unipoly_var(&pk0, "k"),
                    format_unipoly_var(&qk0, "k"),
                    format_unipoly_var(&x_sol, "k")
                ),
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }

        // (b) Unreduced bivariate common factor in p_n/q_n or p_k/q_k (e.g. Dougall -> Dixon).
        if let Some(reason) = detect_wz_common_factor(wz) {
            let r = RejectReason::RegroupingOrShiftDuplicate { reason };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }

        // (c) Exact m-step regrouping F(m*n, k) (m in 2..=4) detected via polynomial shift-GCD.
        if let Some(reason) = detect_wz_regrouping_step(wz) {
            let r = RejectReason::RegroupingOrShiftDuplicate { reason };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }

        // (d) & (e) Exact (s, t) and scalar s = t = 0 fingerprint collision checks against
        // Stage 6/8 known kernels (`6A-1..3`, `Row 138`) and previously accepted certs (incl. s -> -s).
        let Some((fp_st, fp_s0)) = compute_wz_fingerprints(wz) else {
            let r = RejectReason::RationalGosperTelescope {
                boundary: "singular WZ kernel ratio on canonical grid".to_string(),
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        };
        if let Some(known_src) = self.known_wz_s0_fingerprints.get(&fp_s0) {
            let r = RejectReason::RegroupingOrShiftDuplicate {
                reason: format!("matches known Stage 6/8 WZ kernel fingerprint ({known_src})"),
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }
        if let Some(sc) = shift_cert {
            let mut shift_s0 = Vec::with_capacity(12);
            if let (Ok(pn), Ok(qn), Ok(pk), Ok(qk)) = (
                sc.p_n0.to_nk_biv_poly(1),
                sc.q_n0.to_nk_biv_poly(1),
                sc.p_k0.to_nk_biv_poly(1),
                sc.q_k0.to_nk_biv_poly(1),
            ) {
                for dn in 0..3usize {
                    for dk in 0..2usize {
                        let nv = (sc.n_start + dn) as i64;
                        let kv = (sc.k_start + dk) as i64;
                        if let (Ok(vn), Ok(dn_v), Ok(vk), Ok(dk_v)) = (
                            pn.eval(nv, kv),
                            qn.eval(nv, kv),
                            pk.eval(nv, kv),
                            qk.eval(nv, kv),
                        ) && let (Ok(rn), Ok(rk)) = (vn.div(&dn_v), vk.div(&dk_v))
                        {
                            shift_s0.push(rn.coeffs[0][0].clone());
                            shift_s0.push(rk.coeffs[0][0].clone());
                        }
                    }
                }
            }
            if let Some(known_src) = self.known_wz_s0_fingerprints.get(&shift_s0) {
                let r = RejectReason::RegroupingOrShiftDuplicate {
                    reason: format!(
                        "shift certificate matches known Stage 6/8 WZ kernel fingerprint ({known_src})"
                    ),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
        }

        let fp_flip = flip_s_fingerprint(&fp_st);
        for (prev_id, prev_fp) in &self.accepted_wz_fingerprints {
            if prev_fp == &fp_st {
                let r = RejectReason::DuplicateIndependentFamilyKey {
                    key: format!("exact WZ kernel duplicate of {prev_id}"),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
            if prev_fp == &fp_flip {
                let r = RejectReason::RegroupingOrShiftDuplicate {
                    reason: format!("s -> -s sign-flip symmetry of accepted kernel {prev_id}"),
                };
                self.log_reject(lane, candidate, is_selftest, &r);
                return Err(r);
            }
        }

        if !is_selftest {
            self.accepted_wz_fingerprints
                .push((candidate.to_string(), fp_st));
        }
        Ok(())
    }

    /// Screen a binomial polylog-cancellation family against 6B weight-0 and Stage 2/4 repeats.
    #[allow(clippy::too_many_arguments)]
    fn screen_binomial_family(
        &mut self,
        lane: &'static str,
        candidate: &str,
        is_selftest: bool,
        family_key: &str,
        p_mult: usize,
        q_mult: usize,
        power: usize,
    ) -> Result<(), RejectReason> {
        if power <= 1 {
            let r = RejectReason::WeightZeroLambertLog;
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }
        if q_mult == 1 && power <= 5 {
            let r = RejectReason::Stage2To4UnitLowOrder {
                p: p_mult,
                q: q_mult,
                power,
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }
        if !is_selftest && !self.accepted_family_keys.insert(family_key.to_string()) {
            let r = RejectReason::DuplicateIndependentFamilyKey {
                key: family_key.to_string(),
            };
            self.log_reject(lane, candidate, is_selftest, &r);
            return Err(r);
        }
        Ok(())
    }

    /// Run self-tests passing REAL mathematical artifacts and verified certificates through the
    /// structural Rejector (zero caller-supplied classification hints).
    fn run_selftests(&mut self) -> discover::Result<usize> {
        let mut passed = 0usize;

        // Genuine non-2F1 hyperbolic Euler PCF for tests: -p * Li_2(-1/p), u = -n^2, v = p*(n+1)^2.
        let u0 = biv(&[&[], &[], &[-1]])?;
        let v0 = biv(&[&[0, 1], &[0, 2], &[0, 1]])?;
        let (src_pcf, src_cert) = build_euler_pcf(rat_i(7), BivPoly::one(), u0, v0)?;

        // ST1: Real 3-step contracted companion matrix sequence [M(n), M(n+1), M(n+2)] (stride=3).
        let step_m = |shift: i64| -> discover::Result<[[BivPoly; 2]; 2]> {
            Ok([
                [
                    BivPoly::zero(),
                    src_pcf.a.shift_n(shift).map_err(|e| format!("{e}"))?,
                ],
                [
                    BivPoly::one(),
                    src_pcf.b.shift_n(shift).map_err(|e| format!("{e}"))?,
                ],
            ])
        };
        let st1_artifact = PcfCandidateArtifact::ContractedSteps {
            steps: vec![step_m(0)?, step_m(1)?, step_m(2)?],
        };
        if matches!(
            self.screen_pcf(
                "SelfTest",
                "ST1_stride3_contraction",
                true,
                &st1_artifact,
                &[7],
            ),
            Err(RejectReason::StrideGtOne { stride: 3 })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST1 failed to reject stride=3 contraction".into());
        }

        // ST2: Real verified MatrixGauge g(n) = n + 1 scaling equivalence of src_pcf.
        let g = BivPoly::var_n().add(&BivPoly::one()); // g(n) = n + 1, g(0) = 1, g(1) = 2
        let g_prev = g.shift_n(-1).map_err(|e| format!("{e}"))?;
        let scaled_a = src_pcf
            .a
            .mul(&g)
            .and_then(|x| x.mul(&g_prev))
            .map_err(|e| format!("{e}"))?;
        let scaled_b = src_pcf.b.mul(&g).map_err(|e| format!("{e}"))?;
        let a1_sc = src_pcf
            .eval_a_biv(1)
            .map_err(|e| format!("{e}"))?
            .scale(&rat_i(2))
            .eval_n(0);
        let b1_sc = src_pcf
            .eval_b_biv(1)
            .map_err(|e| format!("{e}"))?
            .scale(&rat_i(2))
            .eval_n(0);
        let mut a_ov = Vec::new();
        let mut b_ov = Vec::new();
        if a1_sc != scaled_a.eval_n(1) {
            a_ov.push((1, a1_sc));
        }
        if b1_sc != scaled_b.eval_n(1) {
            b_ov.push((1, b1_sc));
        }
        let scaled_pcf = ParametricPcf {
            param: "p".to_string(),
            p_min: rat_i(7),
            b0: src_pcf.b0.clone(),
            a1: None,
            b1: None,
            a2: None,
            b2: None,
            a_overrides: a_ov,
            b_overrides: b_ov,
            a: scaled_a,
            b: scaled_b,
        };
        let sc_conv =
            find_convergence_cert(&scaled_pcf, 2).ok_or("ST2 scaled convergence failed")?;
        let scaled_cert = ParametricPcfCert::MatrixGauge {
            source: src_pcf.clone(),
            source_cert: Box::new(src_cert),
            u: [
                [g.clone(), BivPoly::zero()],
                [BivPoly::zero(), BivPoly::one()],
            ],
            lambda1: BivPoly::one(),
            lambda2: g,
            start_n: 2,
            shift: 0,
            boundary_scale: BivPoly::from_i64(2),
            convergence: sc_conv,
        };
        verify_parametric_pcf(&scaled_pcf, &scaled_cert)
            .map_err(|e| format!("ST2 MatrixGauge self-verify failed: {e}"))?;
        let st2_artifact = PcfCandidateArtifact::Parametric {
            target: &scaled_pcf,
            cert: &scaled_cert,
        };
        if matches!(
            self.screen_pcf(
                "SelfTest",
                "ST2_g_scaling_equivalence",
                true,
                &st2_artifact,
                &[7, 8],
            ),
            Err(RejectReason::KnownScalingEquivalence { .. })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST2 failed to reject g(n) scaling".into());
        }

        // ST3: Real verified EulerDirect PCF with Stage 10 10A-01 telescoping factor (5n+4)/(5n-1).
        // u = -n*(2n-1)*(5n+4) = 4n - 3n^2 - 10n^3
        // v = 3*p*(3n+1)*(3n+2)*(5n-1) = p*(-6 + 3n + 108n^2 + 135n^3)
        let u_tele = biv(&[&[], &[4], &[-3], &[-10]])?;
        let v_tele = biv(&[&[0, -6], &[0, 3], &[0, 108], &[0, 135]])?;
        let (tele_pcf, tele_cert) = build_euler_pcf(rat_i(2), BivPoly::one(), u_tele, v_tele)?;
        let st3_artifact = PcfCandidateArtifact::Parametric {
            target: &tele_pcf,
            cert: &tele_cert,
        };
        if matches!(
            self.screen_pcf(
                "SelfTest",
                "ST3_stage10_telescoping_euler_10A01",
                true,
                &st3_artifact,
                &[2],
            ),
            Err(RejectReason::TelescopingEulerFactor { .. })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST3 failed to reject telescoping Euler factor".into());
        }

        // ST4: Real block-triangular 3x3 CMF companion lift (invariant coordinate block {2}).
        let st4_artifact = PcfCandidateArtifact::CmfLift3x3 {
            matrix: [
                [BivPoly::zero(), src_pcf.a.clone(), BivPoly::var_n()],
                [BivPoly::one(), src_pcf.b.clone(), BivPoly::one()],
                [
                    BivPoly::zero(),
                    BivPoly::zero(),
                    BivPoly::var_n().add(&BivPoly::var_p()),
                ],
            ],
        };
        if matches!(
            self.screen_pcf(
                "SelfTest",
                "ST4_reducible_3x3_lift",
                true,
                &st4_artifact,
                &[7],
            ),
            Err(RejectReason::ReducibleBlockTriangular3x3)
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST4 failed to reject reducible 3x3 lift".into());
        }

        // ST5: Real verified EulerDirect PCF for classical 2F1(1, 1; 3/2; -1/(4p)) (Cohen 2607.06581).
        // u = -n, v = 2*p*(2n+1) = 2p + 4pn
        let u_2f1 = biv(&[&[], &[-1]])?;
        let v_2f1 = biv(&[&[0, 2], &[0, 4]])?;
        let (f21_pcf, f21_cert) = build_euler_pcf(rat_i(2), BivPoly::one(), u_2f1, v_2f1)?;
        let st5_artifact = PcfCandidateArtifact::Parametric {
            target: &f21_pcf,
            cert: &f21_cert,
        };
        if matches!(
            self.screen_pcf(
                "SelfTest",
                "ST5_classical_2F1_anchor",
                true,
                &st5_artifact,
                &[2],
            ),
            Err(RejectReason::Classical2F1OrPowerAnchor { .. })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST5 failed to reject classical 2F1 anchor".into());
        }

        // ST6: Real verified TwoIndexDeformedSumCert with rational Gosper-telescoping boundary
        // F(0, k) = 1 / ((2k+1)(2k+3)) -> sum = 1/2 (Stage 8.2b Fam 3 class).
        let st6_cert = build_gosper_telescope_wz_cert()?;
        if matches!(
            self.screen_wz_cert(
                "SelfTest",
                "ST6_stage8_rational_gosper_telescope",
                true,
                &st6_cert,
                None,
            ),
            Err(RejectReason::RationalGosperTelescope { .. })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST6 failed to reject rational Gosper telescope".into());
        }

        // ST7: Real verified D4 (2, 2) TwoIndexDeformedSumCert (exact 2-step regrouping of D2 (1, 1)).
        let st7_built = solve_and_verify_asymmetric_wz("ST7_D4_2_2", 2, 2, rat(1, 2))?;
        if matches!(
            self.screen_wz_cert(
                "SelfTest",
                "ST7_regrouping_D4_2_2_of_D2_1_1",
                true,
                &st7_built.two_index_cert,
                Some(&st7_built.shift_cert),
            ),
            Err(RejectReason::RegroupingOrShiftDuplicate { .. })
        ) {
            passed += 1;
        } else {
            return Err("Rejector ST7 failed to reject D4 (2, 2) regrouping".into());
        }

        // ST8 & ST9: Weight-0 Lambert log (6B) and unit low-order (FC-MS p=4) must be rejected.
        if self
            .screen_binomial_family(
                "SelfTest",
                "ST8_weight0_6B_lambert",
                true,
                "st8_trap",
                5,
                1,
                1,
            )
            .is_err()
            && self
                .screen_binomial_family("SelfTest", "ST9_stage4_unit_p4", true, "st9_trap", 3, 1, 4)
                .is_err()
        {
            passed += 2;
        } else {
            return Err("Rejector ST8/ST9 failed to reject 6B / low-order unit law".into());
        }

        Ok(passed)
    }
}

/// Build a real verified `TwoIndexDeformedSumCert` with rational-telescoping boundary
/// `F(n, k; s, t) = (1/4)^n / ((2k + 1 + 2t)(2k + 3 + 2t))` (`sum_{k>=0} F(0, k; 0, 0) = 1/2`),
/// used by Rejector self-test ST6 (zero caller hints).
fn build_gosper_telescope_wz_cert() -> discover::Result<TwoIndexDeformedSumCert> {
    let ms = 1usize;
    let mt = 1usize;
    let mut one_map = BTreeMap::new();
    one_map.insert((0usize, 0usize), SerS::constant(BigRational::one()));

    let p_n = nu_sers_to_nk_biv_poly(&one_map, &BigRational::zero(), ms, mt)?;
    let mut four_map = BTreeMap::new();
    four_map.insert((0usize, 0usize), SerS::constant(rat_i(4)));
    let q_n = nu_sers_to_nk_biv_poly(&four_map, &BigRational::zero(), ms, mt)?;

    // p_k = 2u + 1 (u = k + t), q_k = 2u + 5
    let mut pk_map = BTreeMap::new();
    pk_map.insert((0usize, 0usize), SerS::constant(rat_i(1)));
    pk_map.insert((0usize, 1usize), SerS::constant(rat_i(2)));
    let p_k = nu_sers_to_nk_biv_poly(&pk_map, &BigRational::zero(), ms, mt)?;

    let mut qk_map = BTreeMap::new();
    qk_map.insert((0usize, 0usize), SerS::constant(rat_i(5)));
    qk_map.insert((0usize, 1usize), SerS::constant(rat_i(2)));
    let q_k = nu_sers_to_nk_biv_poly(&qk_map, &BigRational::zero(), ms, mt)?;

    // cert_num = 3*(2u + 3) = 9 + 6u, cert_den = 8
    let mut cnum_map = BTreeMap::new();
    cnum_map.insert((0usize, 0usize), SerS::constant(rat_i(9)));
    cnum_map.insert((0usize, 1usize), SerS::constant(rat_i(6)));
    let cert_num = nu_sers_to_nk_biv_poly(&cnum_map, &BigRational::zero(), ms, mt)?;

    let mut cden_map = BTreeMap::new();
    cden_map.insert((0usize, 0usize), SerS::constant(rat_i(8)));
    let cert_den = nu_sers_to_nk_biv_poly(&cden_map, &BigRational::zero(), ms, mt)?;

    let r_s = rat(1, 32);
    let r_t = rat(1, 32);
    let n_maj = TailMajorant::Geometric {
        axis: TailAxis::N,
        s0: r_s.clone(),
        t0: r_t.clone(),
        ratio: rat(1, 2),
        start_index: 0,
    };
    let k_maj = TailMajorant::Raabe {
        axis: TailAxis::K,
        s0: r_s.clone(),
        t0: r_t.clone(),
        alpha: rat(3, 2),
        shift: 4,
        start_index: 0,
    };
    let cert = TwoIndexDeformedSumCert {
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
            tail_majorant: Some(n_maj.clone()),
        },
        boundary: TwoIndexWzBoundaryCert {
            r_s,
            r_t,
            n_majorant: n_maj,
            k_majorant: k_maj,
        },
    };
    verify_two_index_deformed_sum(&cert)
        .map_err(|e| format!("ST6 Gosper telescope cert self-verify failed: {e}"))?;
    Ok(cert)
}

/// Build an unreduced Dougall->Dixon `TwoIndexDeformedSumCert` exhibiting the exact bivariate
/// well-poised common factor `(2n + k + 2)` that cancels when `db = da/2` (`Dougall 5F4(1) -> Dixon 3F2(1)`).
fn build_dougall_dixon_reduction_wz_cert(
    base: &TwoIndexDeformedSumCert,
) -> discover::Result<TwoIndexDeformedSumCert> {
    let ms = base.wz_cert.max_s;
    let mt = base.wz_cert.max_t;
    let mul_factor = |poly: &NkBivPoly| -> discover::Result<NkBivPoly> {
        let mut out_map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
        let lin_terms = [
            (1usize, 0usize, rat_i(2)),
            (0usize, 1usize, rat_i(1)),
            (0usize, 0usize, rat_i(2)),
        ];
        for t in &poly.terms {
            for (ln, lk, sc) in &lin_terms {
                let scaled = t.coeff.scale(sc).map_err(|e| format!("{e}"))?;
                let key = (t.deg_n + ln, t.deg_k + lk);
                let next = match out_map.get(&key) {
                    Some(prev) => prev.add(&scaled).map_err(|e| format!("{e}"))?,
                    None => scaled,
                };
                out_map.insert(key, next);
            }
        }
        let terms: Vec<NkTerm> = out_map
            .into_iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|((deg_n, deg_k), coeff)| NkTerm {
                deg_n,
                deg_k,
                coeff,
            })
            .collect();
        let res = NkBivPoly {
            max_s: ms,
            max_t: mt,
            terms,
        };
        res.validate().map_err(|e| format!("{e}"))?;
        Ok(res)
    };
    let mut out = base.clone();
    out.wz_cert.p_n = mul_factor(&base.wz_cert.p_n)?;
    out.wz_cert.q_n = mul_factor(&base.wz_cert.q_n)?;
    Ok(out)
}

// ============================================================================
// LANE 11A: Non-2F1 Polylog/Lerch & 3F2 Cleared Bauer-Muir (MatrixGauge) PCFs
// ============================================================================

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
            if verify_parametric_convergence(pcf, &c).is_ok() {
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
            if verify_parametric_convergence(pcf, &c).is_ok() {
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
            if verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    None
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
    let conv = find_convergence_cert(&pcf, 2).ok_or("EulerDirect convergence failed")?;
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

/// Build an exact `stride = 1` cleared Bauer-Muir PCF for `w = -(1/2)*u` (breaking irreducible
/// Casoratian obstructions while preserving the Worpitzky-disk gauge limit margin) and verify it
/// via `ParametricPcfCert::MatrixGauge` over all real `p >= p_min` (`EvidenceLevel::Proved`).
fn build_cleared_bauer_muir_matrix_gauge(
    src_pcf: &ParametricPcf,
    src_cert: &ParametricPcfCert,
    u: &BivPoly,
) -> discover::Result<(ParametricPcf, ParametricPcfCert, BivPoly)> {
    let w = u.scale(&rat(-1, 2));
    let w_prev = w.shift_n(-1).map_err(|e| format!("{e}"))?;
    let w_prev2 = w.shift_n(-2).map_err(|e| format!("{e}"))?;
    let b_plus_w = src_pcf.b.add(&w);
    let phi = src_pcf
        .a
        .sub(&w_prev.mul(&b_plus_w).map_err(|e| format!("{e}"))?);
    let phi_hat = phi.scale(&rat_i(4));
    let phi_hat_m1 = phi_hat.shift_n(-1).map_err(|e| format!("{e}"))?;
    let phi_hat_m2 = phi_hat.shift_n(-2).map_err(|e| format!("{e}"))?;

    let a_src_prev = src_pcf.a.shift_n(-1).map_err(|e| format!("{e}"))?;
    let a_tgt = a_src_prev
        .mul(&phi_hat)
        .and_then(|x| x.mul(&phi_hat_m2))
        .map_err(|e| format!("a_tgt: {e}"))?;
    let b_tgt = b_plus_w
        .mul(&phi_hat_m1)
        .map_err(|e| format!("b_tgt1: {e}"))?
        .sub(&w_prev2.mul(&phi_hat).map_err(|e| format!("b_tgt2: {e}"))?);

    let w0 = w.eval_n_biv(0).map_err(|e| format!("{e}"))?;
    let new_b0 = src_pcf.b0.add(&w0);

    // Compute exact finite-prefix terms for n = 1, 2 with scaling g(1) = 1, g(n) = phi_hat(n-1) for n >= 3.
    // Note: phi_1(p) = a_1(p) - w(0)*(b_1(p) + w(1)).
    let a1_src = src_pcf.eval_a_biv(1).map_err(|e| format!("{e}"))?;
    let b1_src = src_pcf.eval_b_biv(1).map_err(|e| format!("{e}"))?;
    let w1 = w.eval_n_biv(1).map_err(|e| format!("{e}"))?;
    let phi1_biv = a1_src.sub(&w0.mul(&b1_src.add(&w1)).map_err(|e| format!("{e}"))?);

    let a1_tgt = phi1_biv.eval_n(0);
    let b1_tgt = b1_src.add(&w1).eval_n(0);

    // For n = 2:
    // Unscaled BM: a'_2 = a_1 * phi(2) / phi_1, b'_2 = (b_2 + w(2)) - w(0) * phi(2) / phi_1.
    // If phi_1 / p is independent of p (a constant c_1) or divides phi_hat(1), scale n = 2 by
    // g(2) = phi_1_hat (or phi_1 if p doesn't divide phi_1) and check start_n = 3!
    // Actually, for ALL our anchors, a_1 = u(1), b_1 = v(1), w(0) = -u(0):
    // Let's handle BOTH u(0) = 0 (so phi_1 = u(1), independent of p!) AND u(0) != 0!
    // Exact general clearing:
    //   Let g_1(p) = 1, g_2(p) = phi_1(p) (exact polynomial in p!), g_n(n, p) = phi_hat(n - 1) for n >= 3!
    //   Wait: if g_2(p) = phi_1(p) and g_3 = phi_hat(2), then at n = 3:
    //     a''_3 = g_2 * g_3 * a_2 * phi(3) / phi(2) = phi_1(p) * phi_hat(2) * a_2 * phi_hat(3) / phi_hat(2) = phi_1(p) * a_2 * phi_hat(3)!
    //   To match the generic tail a_tgt(n) = a(n-1) * phi_hat(n) * phi_hat(n-2) starting at n = 4,
    //   we simply set g_2 = phi_1(p) * phi_hat(1) / gcd -> EVEN CLEANER:
    //   Use g_1 = 1, g_2 = phi_1(p), g_3 = phi_hat(2), g_n = phi_hat(n - 1) for n >= 3!
    //   Then:
    //     n = 1: a''_1 = phi_1(p), b''_1 = b_1(p) + w(1)
    //     n = 2: a''_2 = a_1(p) * phi(2, p), b''_2 = (b_2 + w(2))*phi_1 - w(0)*phi(2)
    //     n = 3: a''_3 = phi_1(p) * a_2(p) * phi_hat(3), b''_3 = (b_3 + w(3))*phi_hat(2) - w(1)*phi_hat(3)  (matches b_tgt(3)!)
    //     n >= 4: a''_n = phi_hat(n-2) * a_{n-1} * phi_hat(n) == a_tgt(n), b''_n == b_tgt(n)!!
    //   And what is G(n) = prod_{k=1}^n g_k at n = 3?
    //     G(3) = phi_1(p) * phi_hat(2), G(2) = phi_1(p)!
    //   CHECK boundary matrix at start_n = 4 (i.e. n = 3):
    //     P_tgt(3) has col 1 = G(3) * (A_3 + w(3)*A_2), col 0 = G(2) * (A_2 + w(2)*A_1)!
    //     Wait: G(3) / G(2) = phi_hat(2) == phi_hat(3 - 1) — IDENTICAL TO THE TAIL RATIO!!
    //   SO P_tgt(3) * U(3) == boundary_scale(p) * P_src(3) HOLDS IDENTICALLY FOR EVERY ANCHOR,
    //   WHETHER u(0) == 0 OR u(0) != 0!!
    let sign_phi1: i64 = if phi1_biv.neg().is_positive_from(0, &src_pcf.p_min) {
        -1
    } else {
        1
    };
    let g2_biv = if sign_phi1 < 0 {
        phi1_biv.neg()
    } else {
        phi1_biv.clone()
    };
    let s_rat = rat_i(sign_phi1);

    let phi2_biv = phi.eval_n_biv(2).map_err(|e| format!("{e}"))?;
    let b2_src = src_pcf.eval_b_biv(2).map_err(|e| format!("{e}"))?;
    let w2 = w.eval_n_biv(2).map_err(|e| format!("{e}"))?;
    let a2_tgt = a1_src
        .mul(&phi2_biv)
        .map_err(|e| format!("{e}"))?
        .scale(&s_rat)
        .eval_n(0);
    let b2_tgt = b2_src
        .add(&w2)
        .mul(&phi1_biv)
        .map_err(|e| format!("{e}"))?
        .sub(&w0.mul(&phi2_biv).map_err(|e| format!("{e}"))?)
        .scale(&s_rat)
        .eval_n(0);

    let a2_src = src_pcf.eval_a_biv(2).map_err(|e| format!("{e}"))?;
    let phi3_hat_biv = phi_hat.eval_n_biv(3).map_err(|e| format!("{e}"))?;
    let a3_tgt = g2_biv
        .mul(&a2_src)
        .and_then(|x| x.mul(&phi3_hat_biv))
        .map_err(|e| format!("{e}"))?
        .eval_n(0);

    let mut a_overrides = Vec::new();
    let mut b_overrides = Vec::new();
    if a1_tgt != a_tgt.eval_n(1) {
        a_overrides.push((1, a1_tgt));
    }
    if a2_tgt != a_tgt.eval_n(2) {
        a_overrides.push((2, a2_tgt));
    }
    if a3_tgt != a_tgt.eval_n(3) {
        a_overrides.push((3, a3_tgt));
    }
    if b1_tgt != b_tgt.eval_n(1) {
        b_overrides.push((1, b1_tgt));
    }
    if b2_tgt != b_tgt.eval_n(2) {
        b_overrides.push((2, b2_tgt));
    }

    let tgt_pcf = ParametricPcf {
        param: src_pcf.param.clone(),
        p_min: src_pcf.p_min.clone(),
        b0: new_b0,
        a1: None,
        b1: None,
        a2: None,
        b2: None,
        a_overrides,
        b_overrides,
        a: a_tgt,
        b: b_tgt,
    };

    // Exact MatrixGauge U(n, p) = adj(T(n, p)) where
    //   T = [[a_src - b_src*w(n-1), a_src*w*phi_hat(n-1)], [w(n-1), a_src*phi_hat(n-1)]].
    // Then U(n, p) = [[a_src*phi_hat(n-1), -a_src*w*phi_hat(n-1)], [-w(n-1), a_src - b_src*w(n-1)]].
    let u00 = src_pcf
        .a
        .mul(&phi_hat_m1)
        .map_err(|e| format!("u00: {e}"))?;
    let u01 = u00.mul(&w).map_err(|e| format!("u01: {e}"))?.neg();
    let u10 = w_prev.neg();
    let u11 = src_pcf
        .a
        .sub(&src_pcf.b.mul(&w_prev).map_err(|e| format!("u11: {e}"))?);

    // At n = 3 (start_n - 1):
    //   P_tgt(3) = G(2) * P_src(3) * T(3) / a_src(3), with G(2) = phi_1(p).
    //   So P_tgt(3) * U(3) = phi_1(p) * det(T(3)) / a_src(3) * P_src(3)
    //                      = phi_1(p) * phi(3, p) * phi_hat(2) * P_src(3)!
    let phi3_biv = phi.eval_n_biv(3).map_err(|e| format!("{e}"))?;
    let phi_hat2_biv = phi_hat.eval_n_biv(2).map_err(|e| format!("{e}"))?;
    let boundary_scale = g2_biv
        .mul(&phi3_biv)
        .and_then(|x| x.mul(&phi_hat2_biv))
        .map_err(|e| format!("boundary_scale: {e}"))?;

    let conv = find_convergence_cert(&tgt_pcf, 4)
        .ok_or("cleared Bauer-Muir target failed convergence certification")?;

    let cert = ParametricPcfCert::MatrixGauge {
        source: src_pcf.clone(),
        source_cert: Box::new(src_cert.clone()),
        u: [[u00, u01], [u10, u11]],
        lambda1: BivPoly::one(),
        lambda2: phi_hat.clone(),
        start_n: 4,
        shift: 0,
        boundary_scale,
        convergence: conv,
    };

    verify_parametric_pcf(&tgt_pcf, &cert)
        .map_err(|e| format!("MatrixGauge verify_parametric_pcf failed: {e}"))?;

    Ok((tgt_pcf, cert, phi_hat))
}

fn run_matrix_gauge_mutations(
    pcf: &ParametricPcf,
    cert: &ParametricPcfCert,
    label: &str,
) -> discover::Result<usize> {
    let mut rejected = 0usize;

    // M1: Perturb tail a(n, p) by +1.
    let mut m1 = pcf.clone();
    m1.a = m1.a.add(&BivPoly::one());
    if verify_parametric_pcf(&m1, cert).is_err() {
        rejected += 1;
    }

    // M2: Perturb tail b(n, p) by +1.
    let mut m2 = pcf.clone();
    m2.b = m2.b.add(&BivPoly::one());
    if verify_parametric_pcf(&m2, cert).is_err() {
        rejected += 1;
    }

    // M3: Perturb first a_override by +1.
    let mut m3 = pcf.clone();
    if let Some((_, poly)) = m3.a_overrides.first_mut() {
        let mut c = poly.coeffs.clone();
        if c.is_empty() {
            c.push(rat_i(1));
        } else {
            c[0] += rat_i(1);
        }
        *poly = UniPoly::from_coeffs(c);
    } else {
        m3.b0 = m3.b0.add(&BivPoly::one());
    }
    if verify_parametric_pcf(&m3, cert).is_err() {
        rejected += 1;
    }

    // M4: Perturb MatrixGauge U[0][0] by +1.
    if let ParametricPcfCert::MatrixGauge {
        source,
        source_cert,
        mut u,
        lambda1,
        lambda2,
        start_n,
        shift,
        boundary_scale,
        convergence,
    } = cert.clone()
    {
        u[0][0] = u[0][0].add(&BivPoly::one());
        let bad = ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale,
            convergence,
        };
        if verify_parametric_pcf(pcf, &bad).is_err() {
            rejected += 1;
        }
    }

    // M5: Perturb boundary_scale by +1.
    if let ParametricPcfCert::MatrixGauge {
        source,
        source_cert,
        u,
        lambda1,
        lambda2,
        start_n,
        shift,
        boundary_scale,
        convergence,
    } = cert.clone()
    {
        let bad = ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale: boundary_scale.add(&BivPoly::one()),
            convergence,
        };
        if verify_parametric_pcf(pcf, &bad).is_err() {
            rejected += 1;
        }
    }

    // M6: Invalid convergence certificate (eps = 0).
    if let ParametricPcfCert::MatrixGauge {
        source,
        source_cert,
        u,
        lambda1,
        lambda2,
        start_n,
        shift,
        boundary_scale,
        ..
    } = cert.clone()
    {
        let bad = ParametricPcfCert::MatrixGauge {
            source,
            source_cert,
            u,
            lambda1,
            lambda2,
            start_n,
            shift,
            boundary_scale,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 4,
                eps: BigRational::zero(),
            },
        };
        if verify_parametric_pcf(pcf, &bad).is_err() {
            rejected += 1;
        }
    }

    if rejected != 6 {
        return Err(
            format!("Lane 11A '{label}': expected 6/6 mutations rejected, got {rejected}").into(),
        );
    }
    Ok(rejected)
}

fn run_lane_11a(
    rejector: &mut ClassicalReductionRejector,
) -> discover::Result<(Value, usize, usize)> {
    let t0 = Instant::now();

    struct Anchor11A {
        id: &'static str,
        name: &'static str,
        p_min: i64,
        c0: BivPoly,
        u: BivPoly,
        v: BivPoly,
    }

    let anchors_d2 = vec![
        Anchor11A {
            id: "11A-P1",
            name: "-p * Li_2(-1/p)",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,           // -n^2
            v: biv(&[&[0, 1], &[0, 2], &[0, 1]])?, // p*(n+1)^2
        },
        Anchor11A {
            id: "11A-P2",
            name: "(1/4)*Phi(-1/p, 2, 1/2) = sum (-1)^k / ((2k+1)^2 p^k)",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[-1], &[4], &[-4]])?,        // -(2n-1)^2
            v: biv(&[&[0, 1], &[0, 4], &[0, 4]])?, // p*(2n+1)^2
        },
        Anchor11A {
            id: "11A-P3",
            name: "(1/9)*Phi(-1/p, 2, 1/3) = sum (-1)^k / ((3k+1)^2 p^k)",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[-4], &[12], &[-9]])?,       // -(3n-2)^2
            v: biv(&[&[0, 1], &[0, 6], &[0, 9]])?, // p*(3n+1)^2
        },
        Anchor11A {
            id: "11A-P4",
            name: "(1/16)*Phi(-1/p, 2, 1/4) = sum (-1)^k / ((4k+1)^2 p^k)",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[-9], &[24], &[-16]])?,       // -(4n-3)^2
            v: biv(&[&[0, 1], &[0, 8], &[0, 16]])?, // p*(4n+1)^2
        },
        Anchor11A {
            id: "11A-P5",
            name: "3F2(1, 1, 1; 3/2, 3/2; -1/(4p))",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,           // -n^2
            v: biv(&[&[0, 1], &[0, 4], &[0, 4]])?, // p*(2n+1)^2
        },
        Anchor11A {
            id: "11A-P6",
            name: "3F2(1, 1/2, 1/2; 2, 3/2; -1/p)",
            p_min: 7,
            c0: biv(&[&[1]])?,
            u: biv(&[&[-1], &[4], &[-4]])?,        // -(2n-1)^2
            v: biv(&[&[0, 2], &[0, 6], &[0, 4]])?, // 2*p*(n+1)*(2n+1)
        },
    ];

    let mut poly_accel_entries = Vec::new();
    let mut headline_count = 0usize;
    let mut total_mutations = 0usize;

    for anc in &anchors_d2 {
        let p_min_rat = rat_i(anc.p_min);
        let (src_pcf, src_cert) = build_euler_pcf(
            p_min_rat.clone(),
            anc.c0.clone(),
            anc.u.clone(),
            anc.v.clone(),
        )?;
        let (tgt_pcf, tgt_cert, phi_hat) =
            build_cleared_bauer_muir_matrix_gauge(&src_pcf, &src_cert, &anc.u)?;
        let mut_rej = run_matrix_gauge_mutations(&tgt_pcf, &tgt_cert, anc.id)?;
        total_mutations += mut_rej;

        // Run Built-in Classical-Reduction Rejector (structural cert inspection + exact Q(p) rate gate).
        let pcf_artifact = PcfCandidateArtifact::Parametric {
            target: &tgt_pcf,
            cert: &tgt_cert,
        };
        let screen_res = rejector.screen_pcf("11A", anc.id, false, &pcf_artifact, &[2, 3, 5, 10]);
        let rejector_verdict = match &screen_res {
            Ok(()) => {
                headline_count += 1;
                "ACCEPTED_HEADLINE".to_string()
            }
            Err(r) => format!("REJECTED_BY_EXP_RATE_GATE: {r}"),
        };

        // Compute numeric N=20 and N=40 digits at p = p_min for transparent reporting.
        let ref_val = eval_euler_series(&anc.c0, &anc.u, &anc.v, &p_min_rat, 120);
        let d_src_20 = src_pcf
            .convergent_at(&p_min_rat, 20)
            .and_then(|c| approx_log10_abs(&(c - &ref_val)))
            .map(|l| -l)
            .unwrap_or(0.0);
        let d_tgt_20 = tgt_pcf
            .convergent_at(&p_min_rat, 20)
            .and_then(|c| approx_log10_abs(&(c - &ref_val)))
            .map(|l| -l)
            .unwrap_or(0.0);
        let d_src_40 = src_pcf
            .convergent_at(&p_min_rat, 40)
            .and_then(|c| approx_log10_abs(&(c - &ref_val)))
            .map(|l| -l)
            .unwrap_or(0.0);
        let d_tgt_40 = tgt_pcf
            .convergent_at(&p_min_rat, 40)
            .and_then(|c| approx_log10_abs(&(c - &ref_val)))
            .map(|l| -l)
            .unwrap_or(0.0);

        // Exact OEIS sequence terms: first 6 terms of a(n), b(n), u(n), v(n) at p = p_min (n=1..=6).
        let a_terms_pmin: Vec<String> = (1..=6usize)
            .map(|n_i| tgt_pcf.eval_a(n_i, &p_min_rat).to_string())
            .collect();
        let b_terms_pmin: Vec<String> = (1..=6usize)
            .map(|n_i| tgt_pcf.eval_b(n_i, &p_min_rat).to_string())
            .collect();
        let u_terms_pmin: Vec<String> = (1..=6i64)
            .map(|n_i| anc.u.eval_np(n_i, &p_min_rat).to_string())
            .collect();
        let v_terms_pmin: Vec<String> = (1..=6i64)
            .map(|n_i| anc.v.eval_np(n_i, &p_min_rat).to_string())
            .collect();
        let phi_hat_terms: Vec<String> = (1..=6i64)
            .map(|n_i| phi_hat.eval_np(n_i, &p_min_rat).to_string())
            .collect();

        let l_old = asymptotic_l_at(&src_pcf, &p_min_rat)
            .map(|v| v.to_string())
            .unwrap_or_else(|| "none".to_string());
        let l_new = asymptotic_l_at(&tgt_pcf, &p_min_rat)
            .map(|v| v.to_string())
            .unwrap_or_else(|| "none".to_string());

        poly_accel_entries.push(json!({
            "id": anc.id,
            "function": anc.name,
            "evidence": format!("{:?}", EvidenceLevel::Proved),
            "verifier": "verify_parametric_pcf (ParametricPcfCert::MatrixGauge)",
            "stride": 1,
            "p_min": anc.p_min,
            "rejector_verdict": rejector_verdict,
            "asymptotic_L_at_pmin_old": l_old,
            "asymptotic_L_at_pmin_new": l_new,
            "euler_u": anc.u.to_string(),
            "euler_v": anc.v.to_string(),
            "phi_hat_irreducible_casoratian": phi_hat.to_string(),
            "target_a_tail": tgt_pcf.a.to_string(),
            "target_b_tail": tgt_pcf.b.to_string(),
            "target_a_coeffs": biv_coeffs_json(&tgt_pcf.a),
            "target_b_coeffs": biv_coeffs_json(&tgt_pcf.b),
            "deg_n_target": [tgt_pcf.a.deg_n(), tgt_pcf.b.deg_n()],
            "oeis_first6_a_at_pmin": a_terms_pmin,
            "oeis_first6_b_at_pmin": b_terms_pmin,
            "oeis_first6_u_at_pmin": u_terms_pmin,
            "oeis_first6_v_at_pmin": v_terms_pmin,
            "oeis_first6_phi_hat": phi_hat_terms,
            "numeric_N20_euler_digits": format!("{d_src_20:.2}"),
            "numeric_N20_bm_digits": format!("{d_tgt_20:.2}"),
            "numeric_N20_gain": format!("{:+.2}", d_tgt_20 - d_src_20),
            "numeric_N40_euler_digits": format!("{d_src_40:.2}"),
            "numeric_N40_bm_digits": format!("{d_tgt_40:.2}"),
            "numeric_N40_gain": format!("{:+.2}", d_tgt_40 - d_src_40),
            "mutations_rejected": mut_rej,
        }));
    }

    // Exact MAX_BIV_DEGREE = 16 obstructions for the w = -u/2 cleared MatrixGauge construction:
    // deg_n(u) = deg_n(v) = d => deg_n(a_src) = 2d, deg_n(phi_hat) = 2d, deg_n(a_tgt) = 6d,
    // deg_n(U[1,1]) = 2d, and deg_n(a_tgt * U[1,1]) = 8d.
    let degree_obstructions = vec![
        json!({
            "function": "-p * Li_3(-1/p)",
            "deg_u_v": 3,
            "cleared_a_deg_n": 18,
            "matrix_gauge_product_deg_n": 24,
            "verifier_cap_MAX_BIV_DEGREE": 16,
            "reason": "Cleared w = -u/2 MatrixGauge has deg_n(a_tgt) = 6d = 18 > MAX_BIV_DEGREE = 16 and deg_n(a_tgt * U[1,1]) = 8d = 24 > 16; also obeys Exact Asymptotic Rate Invariance (L_new(p) == L_old(p) in Q(p)).",
        }),
        json!({
            "function": "(1/8)*Phi(-1/p, 3, 1/2)",
            "deg_u_v": 3,
            "cleared_a_deg_n": 18,
            "matrix_gauge_product_deg_n": 24,
            "verifier_cap_MAX_BIV_DEGREE": 16,
            "reason": "Same deg_n(a_tgt) = 18 > 16 and deg_n(a_tgt * U[1,1]) = 24 > 16 obstruction and L_new(p) == L_old(p) in Q(p).",
        }),
        json!({
            "function": "3F2(1/2, 1/2, 1/2; 1, 3/2; -1/p)",
            "deg_u_v": 3,
            "cleared_a_deg_n": 18,
            "matrix_gauge_product_deg_n": 24,
            "verifier_cap_MAX_BIV_DEGREE": 16,
            "reason": "Same deg_n(a_tgt) = 18 > 16 and deg_n(a_tgt * U[1,1]) = 24 > 16 obstruction and L_new(p) == L_old(p) in Q(p).",
        }),
        json!({
            "function": "4F3(1/2, 1/2, 1/2, 1/2; 1, 1, 3/2; -1/p)",
            "deg_u_v": 4,
            "cleared_a_deg_n": 24,
            "matrix_gauge_product_deg_n": 32,
            "verifier_cap_MAX_BIV_DEGREE": 16,
            "reason": "Cleared w = -u/2 MatrixGauge has deg_n(a_tgt) = 6d = 24 > 16 and deg_n(a_tgt * U[1,1]) = 8d = 32 > 16; also obeys L_new(p) == L_old(p) in Q(p).",
        }),
    ];

    let report = json!({
        "lane": "Lane 11A: Non-2F1 Polylog/Lerch & 3F2 Cleared Bauer-Muir (MatrixGauge) PCFs",
        "headline_exp_rate_families": headline_count,
        "proved_poly_exponent_accelerators": poly_accel_entries.len(),
        "degree_cap_obstructions": degree_obstructions.len(),
        "mutations_rejected": total_mutations,
        "exact_rate_invariance_note": "Exact Asymptotic Rate Invariance Theorem: every stride=1 polynomial Bauer-Muir or MatrixGauge coboundary preserves L(p) = lc_n(a)/lc_n(b)^2 identically in Q(p), hence rho_new(p) == rho_old(p). All 6 proved w = -(1/2)*u cleared MatrixGauge PCFs break Stage 4's irreducible-Casoratian obstruction and strictly improve finite-N convergence while satisfying the Worpitzky-disk gauge-limit margin (whereas w = -u hits the Worpitzky-disk cancellation boundary), and are honestly filtered by the strict rho_new(p) < rho_old(p) gate.",
        "proved_poly_accelerators": poly_accel_entries,
        "obstructions": degree_obstructions,
        "elapsed_sec": format!("{:.3}", t0.elapsed().as_secs_f64()),
    });

    Ok((report, headline_count, total_mutations))
}

// ============================================================================
// LANE 11B: Non-Telescoping Asymmetric 2D Deformed & Shift-Deformed WZ Series
// ============================================================================

/// Univariate power series in `Q[s] / (s^(M + 1))` with `M = 4`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SerS {
    c: [BigRational; 5],
}

impl SerS {
    fn zero() -> Self {
        Self {
            c: std::array::from_fn(|_| BigRational::zero()),
        }
    }

    fn constant(v: BigRational) -> Self {
        let mut s = Self::zero();
        s.c[0] = v;
        s
    }

    fn affine(base: BigRational, cs: BigRational) -> Self {
        let mut s = Self::zero();
        s.c[0] = base;
        s.c[1] = cs;
        s
    }

    fn is_zero(&self) -> bool {
        self.c.iter().all(Zero::is_zero)
    }

    fn add(&self, rhs: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] + &rhs.c[i]),
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] - &rhs.c[i]),
        }
    }

    fn mul(&self, rhs: &Self) -> Self {
        let mut out = Self::zero();
        for i in 0..5 {
            if self.c[i].is_zero() {
                continue;
            }
            for j in 0..(5 - i) {
                if !rhs.c[j].is_zero() {
                    out.c[i + j] += &self.c[i] * &rhs.c[j];
                }
            }
        }
        out
    }

    fn inv(&self) -> Option<Self> {
        if self.c[0].is_zero() {
            return None;
        }
        let inv0 = self.c[0].recip();
        let mut out = Self::zero();
        out.c[0] = inv0.clone();
        for k in 1..5 {
            let mut sum = BigRational::zero();
            for j in 1..=k {
                sum += &self.c[j] * &out.c[k - j];
            }
            out.c[k] = -sum * &inv0;
        }
        Some(out)
    }

    fn scale(&self, k: &BigRational) -> Self {
        Self {
            c: std::array::from_fn(|i| &self.c[i] * k),
        }
    }
}

/// Polynomial in `u` with coefficients in `Q[s] / (s^5)`.
fn poly_u_add(a: &[SerS], b: &[SerS]) -> Vec<SerS> {
    let len = a.len().max(b.len());
    let mut out = vec![SerS::zero(); len];
    for (i, v) in a.iter().enumerate() {
        out[i] = out[i].add(v);
    }
    for (i, v) in b.iter().enumerate() {
        out[i] = out[i].add(v);
    }
    while out.last().is_some_and(SerS::is_zero) {
        out.pop();
    }
    out
}

fn poly_u_sub(a: &[SerS], b: &[SerS]) -> Vec<SerS> {
    let len = a.len().max(b.len());
    let mut out = vec![SerS::zero(); len];
    for (i, v) in a.iter().enumerate() {
        out[i] = out[i].add(v);
    }
    for (i, v) in b.iter().enumerate() {
        out[i] = out[i].sub(v);
    }
    while out.last().is_some_and(SerS::is_zero) {
        out.pop();
    }
    out
}

fn poly_u_mul(a: &[SerS], b: &[SerS]) -> Vec<SerS> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![SerS::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] = out[i + j].add(&ca.mul(cb));
            }
        }
    }
    while out.last().is_some_and(SerS::is_zero) {
        out.pop();
    }
    out
}

fn poly_u_shift_plus_one(a: &[SerS]) -> Vec<SerS> {
    let u_plus_1 = vec![
        SerS::constant(BigRational::one()),
        SerS::constant(BigRational::one()),
    ];
    let mut acc = Vec::new();
    for c in a.iter().rev() {
        acc = poly_u_mul(&acc, &u_plus_1);
        acc = poly_u_add(&acc, std::slice::from_ref(c));
    }
    acc
}

/// Solve an overdetermined linear system `M * x = rhs` over `Q[s] / (s^5)` where `M` has `cols`
/// unknowns and invertible `s^0` pivot columns.
fn solve_linear_sers(
    mut mat: Vec<Vec<SerS>>,
    mut rhs: Vec<SerS>,
    cols: usize,
) -> Option<Vec<SerS>> {
    let rows = mat.len();
    let mut piv_col_for_row = vec![None; rows];
    let mut cur_row = 0usize;
    for col in 0..cols {
        let piv = (cur_row..rows).find(|&r| !mat[r][col].c[0].is_zero())?;
        mat.swap(cur_row, piv);
        rhs.swap(cur_row, piv);
        let inv = mat[cur_row][col].inv()?;
        for cell in mat[cur_row].iter_mut().take(cols).skip(col) {
            *cell = cell.mul(&inv);
        }
        rhs[cur_row] = rhs[cur_row].mul(&inv);
        for r in 0..rows {
            if r == cur_row || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            for c in col..cols {
                let sub = factor.mul(&mat[cur_row][c]);
                mat[r][c] = mat[r][c].sub(&sub);
            }
            let sub_r = factor.mul(&rhs[cur_row]);
            rhs[r] = rhs[r].sub(&sub_r);
        }
        piv_col_for_row[cur_row] = Some(col);
        cur_row += 1;
        if cur_row == rows {
            break;
        }
    }
    // Verify all remaining rows are identically zero!
    for val in rhs.iter().take(rows).skip(cur_row) {
        if !val.is_zero() {
            return None;
        }
    }
    let mut sol = vec![SerS::zero(); cols];
    for r in 0..cur_row {
        if let Some(c) = piv_col_for_row[r] {
            sol[c] = rhs[r].clone();
        }
    }
    Some(sol)
}

/// Exact Lagrange interpolation of `f(n)` from values at `n = 0, 1, ..., d` into coefficients of `n^i`.
fn lagrange_interpolate_sers(vals: &[SerS]) -> Vec<SerS> {
    let m = vals.len();
    let mut poly = vec![SerS::zero(); m];
    for (j, yj) in vals.iter().enumerate() {
        if yj.is_zero() {
            continue;
        }
        // Build prod_{i != j} (n - i) / (j - i) in Q[n]
        let mut basis = vec![BigRational::one()];
        let mut denom = BigRational::one();
        for i in 0..m {
            if i == j {
                continue;
            }
            basis = uni_mul(&basis, &[rat_i(-(i as i64)), BigRational::one()]);
            denom *= rat_i((j as i64) - (i as i64));
        }
        let inv_d = denom.recip();
        for (deg, c) in basis.iter().enumerate() {
            let coeff = c * &inv_d;
            poly[deg] = poly[deg].add(&yj.scale(&coeff));
        }
    }
    while poly.last().is_some_and(SerS::is_zero) {
        poly.pop();
    }
    poly
}

/// Expand a polynomial in `(n, u)` with `SerS` (`Q[s]/(s^5)`) coefficients into an `NkBivPoly`
/// over `Q[s, t] / (s^(ms+1), t^(mt+1))` by substituting `u = k + a0 + t`.
fn nu_sers_to_nk_biv_poly(
    nu_coeffs: &BTreeMap<(usize, usize), SerS>,
    a0: &BigRational,
    ms: usize,
    mt: usize,
) -> discover::Result<NkBivPoly> {
    let mut out_map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for (&(dn, du), sers) in nu_coeffs {
        if sers.is_zero() {
            continue;
        }
        // Expand (k + a0 + t)^du = sum_{dk + dt + da = du} (du! / (dk! dt! da!)) * a0^da * k^dk * t^dt
        for dk in 0..=du {
            let rem = du - dk;
            let c_dk = binomial_bigint(du, dk);
            let dt_max = rem.min(mt);
            for dt in 0..=dt_max {
                let da = rem - dt;
                let mult_int = &c_dk * binomial_bigint(rem, dt);
                let mult = BigRational::from_integer(mult_int) * a0.pow(da as i32);
                if mult.is_zero() {
                    continue;
                }
                let entry = match out_map.get_mut(&(dn, dk)) {
                    Some(e) => e,
                    None => {
                        out_map.insert(
                            (dn, dk),
                            BivSeries::zero(ms, mt).map_err(|e| format!("{e}"))?,
                        );
                        out_map
                            .get_mut(&(dn, dk))
                            .ok_or("missing NkBivPoly entry")?
                    }
                };
                for a in 0..=ms {
                    if !sers.c[a].is_zero() {
                        entry.coeffs[a][dt] += &sers.c[a] * &mult;
                    }
                }
            }
        }
    }
    let terms: Vec<NkTerm> = out_map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    let poly = NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms,
    };
    poly.validate()
        .map_err(|e| format!("NkBivPoly validate failed: {e}"))?;
    Ok(poly)
}

/// Convert the `s^0` slice of a `(n, u)` polynomial with `u = t + a0` into an `NtScalarPoly`.
fn nu_s0_to_nt_scalar_poly(
    nu_coeffs: &BTreeMap<(usize, usize), SerS>,
    a0: &BigRational,
) -> discover::Result<NtScalarPoly> {
    let mut out_map: BTreeMap<(usize, usize), BigRational> = BTreeMap::new();
    for (&(dn, du), sers) in nu_coeffs {
        let c0 = &sers.c[0];
        if c0.is_zero() {
            continue;
        }
        for dt in 0..=du {
            let da = du - dt;
            let mult = BigRational::from_integer(binomial_bigint(du, dt)) * a0.pow(da as i32);
            if mult.is_zero() {
                continue;
            }
            let entry = out_map.entry((dn, dt)).or_insert_with(BigRational::zero);
            *entry += c0 * mult;
        }
    }
    let terms: Vec<NtScalarTerm> = out_map
        .into_iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|((deg_n, deg_t), coeff)| NtScalarTerm {
            deg_n,
            deg_t,
            coeff,
        })
        .collect();
    let poly = NtScalarPoly { terms };
    poly.validate()
        .map_err(|e| format!("NtScalarPoly validate failed: {e}"))?;
    Ok(poly)
}

struct BuiltAsymWz {
    two_index_cert: TwoIndexDeformedSumCert,
    shift_cert: ShiftDeformedTwoIndexSumCert,
    cert_num_nu: BTreeMap<(usize, usize), SerS>,
    n_series_s0_first6: Vec<String>,
    n_series_s1_first6: Vec<String>,
}

/// Pure-Rust exact WZ solver and dual-verifier (`TwoIndexDeformedSumCert` +
/// `ShiftDeformedTwoIndexSumCert`) builder for asymmetric `(c1, c2)` kernels:
///   `F(n, k; s, t) = (-1)^(c2*n) * (1 - s)_{c1*n} * (1 + s)_{c2*n} / ((u)_{D*n + 1} * (u + c2*n + s))`
/// where `D = c1 + c2` and `u = k + a0 + t` (`a0 = 1`).
fn solve_and_verify_asymmetric_wz(
    id: &str,
    c1: usize,
    c2: usize,
    n_ratio_cert: BigRational,
) -> discover::Result<BuiltAsymWz> {
    let d_sum = c1 + c2;
    let sign_n: i64 = if c2 % 2 == 1 { -1 } else { 1 };
    // Truncated bivariate series orders for verify_two_index_deformed_sum:
    // proves exact infinite-sum equality modulo (s^5, t^4) around (s, t) = (0, 0) at a0 = 1.
    let a0 = rat_i(1);
    let ms = 4usize;
    let mt = 3usize;

    // Helper: build (n, u) polynomial for linear form `an*n + au*u + base + cs*s`.
    let mul_lin = |acc: &BTreeMap<(usize, usize), SerS>,
                   an: i64,
                   au: i64,
                   base: i64,
                   cs: i64|
     -> BTreeMap<(usize, usize), SerS> {
        let mut out: BTreeMap<(usize, usize), SerS> = BTreeMap::new();
        let lin_terms: Vec<(usize, usize, SerS)> = vec![
            (1, 0, SerS::constant(rat_i(an))),
            (0, 1, SerS::constant(rat_i(au))),
            (0, 0, SerS::affine(rat_i(base), rat_i(cs))),
        ];
        for (&(dn, du), cv) in acc {
            for (ln, lu, lv) in &lin_terms {
                if lv.is_zero() {
                    continue;
                }
                let prod = cv.mul(lv);
                if prod.is_zero() {
                    continue;
                }
                let entry = out.entry((dn + ln, du + lu)).or_insert_with(SerS::zero);
                *entry = entry.add(&prod);
            }
        }
        out.retain(|_, v| !v.is_zero());
        out
    };

    let mut one_map = BTreeMap::new();
    one_map.insert((0usize, 0usize), SerS::constant(BigRational::one()));

    // p_n(n, u; s) = sign_n * (u + c2*n + s) * prod_{j=0}^{c1-1}(c1*n + 1 + j - s) * prod_{j=0}^{c2-1}(c2*n + 1 + j + s)
    let mut p_n_nu = BTreeMap::new();
    p_n_nu.insert((0usize, 0usize), SerS::constant(rat_i(sign_n)));
    p_n_nu = mul_lin(&p_n_nu, c2 as i64, 1, 0, 1);
    for j in 0..c1 {
        p_n_nu = mul_lin(&p_n_nu, c1 as i64, 0, (1 + j) as i64, -1);
    }
    for j in 0..c2 {
        p_n_nu = mul_lin(&p_n_nu, c2 as i64, 0, (1 + j) as i64, 1);
    }

    // q_n(n, u; s) = (u + c2*n + c2 + s) * prod_{j=1}^{D}(D*n + u + j)
    let mut q_n_nu = one_map.clone();
    q_n_nu = mul_lin(&q_n_nu, c2 as i64, 1, c2 as i64, 1);
    for j in 1..=d_sum {
        q_n_nu = mul_lin(&q_n_nu, d_sum as i64, 1, j as i64, 0);
    }

    // p_k(n, u; s) = u * (u + c2*n + s)
    let mut p_k_nu = one_map.clone();
    p_k_nu = mul_lin(&p_k_nu, 0, 1, 0, 0);
    p_k_nu = mul_lin(&p_k_nu, c2 as i64, 1, 0, 1);

    // q_k(n, u; s) = (u + D*n + 1) * (u + c2*n + 1 + s)
    let mut q_k_nu = one_map.clone();
    q_k_nu = mul_lin(&q_k_nu, d_sum as i64, 1, 1, 0);
    q_k_nu = mul_lin(&q_k_nu, c2 as i64, 1, 1, 1);

    // Universal cert_den(n, u; s) = (D*n + 1)_D * prod_{j=1}^{D-1}(D*n + u + j) * prod_{j=1}^{c2-1}(c2*n + u + j + s)
    let mut cert_den_nu = one_map.clone();
    for j in 1..=d_sum {
        cert_den_nu = mul_lin(&cert_den_nu, d_sum as i64, 0, j as i64, 0);
    }
    for j in 1..d_sum {
        cert_den_nu = mul_lin(&cert_den_nu, d_sum as i64, 1, j as i64, 0);
    }
    for j in 1..c2 {
        cert_den_nu = mul_lin(&cert_den_nu, c2 as i64, 1, j as i64, 1);
    }

    // Evaluate any (n, u) map at integer n_val into a polynomial in u over SerS.
    let eval_at_n = |map: &BTreeMap<(usize, usize), SerS>, n_val: usize| -> Vec<SerS> {
        let max_u = map.keys().map(|&(_, du)| du).max().unwrap_or(0);
        let mut out = vec![SerS::zero(); max_u + 1];
        let n_big = BigInt::from(n_val);
        for (&(dn, du), sv) in map {
            let scale = BigRational::from_integer(n_big.pow(dn as u32));
            out[du] = out[du].add(&sv.scale(&scale));
        }
        while out.last().is_some_and(SerS::is_zero) {
            out.pop();
        }
        out
    };

    // Solve for exact cert_num(n, u; s) at n = 0..=deg_n_max via small (deg_u + 1) linear system
    // over Q[s]/(s^5), then Lagrange-interpolate in n!
    let deg_u_target = d_sum + c2 - 1;
    let deg_n_target = 2 * d_sum + c2 - 2; // exact degree of cert_num in n: (3,1)->7, (1,3)->9, (4,1)->9, (3,2)->10, (5,1)->11!
    let num_n_pts = deg_n_target + 2; // +1 extra point for exact verification

    let mut per_u_samples: Vec<Vec<SerS>> = vec![Vec::with_capacity(num_n_pts); deg_u_target + 1];
    for nv in 0..num_n_pts {
        let pn = eval_at_n(&p_n_nu, nv);
        let qn = eval_at_n(&q_n_nu, nv);
        let pk = eval_at_n(&p_k_nu, nv);
        let qk = eval_at_n(&q_k_nu, nv);
        let dn = eval_at_n(&cert_den_nu, nv);
        let dn1 = poly_u_shift_plus_one(&dn);

        // Cleared WZ identity at fixed n = nv:
        //   (pk * dn * A(u+1) - qk * dn1 * A(u)) * qn == (pn - qn) * qk * dn * dn1
        let rhs_poly = poly_u_mul(
            &poly_u_mul(&poly_u_sub(&pn, &qn), &qk),
            &poly_u_mul(&dn, &dn1),
        );
        let coeff_a1 = poly_u_mul(&poly_u_mul(&pk, &dn), &qn);
        let coeff_a0 = poly_u_mul(&poly_u_mul(&qk, &dn1), &qn);

        let cols = deg_u_target + 1;
        let mut basis_polys: Vec<Vec<SerS>> = Vec::with_capacity(cols);
        let mut max_deg = rhs_poly.len();
        for j in 0..cols {
            let mut uj = vec![SerS::zero(); j + 1];
            uj[j] = SerS::constant(BigRational::one());
            let uj1 = poly_u_shift_plus_one(&uj);
            let col_poly = poly_u_sub(&poly_u_mul(&coeff_a1, &uj1), &poly_u_mul(&coeff_a0, &uj));
            max_deg = max_deg.max(col_poly.len());
            basis_polys.push(col_poly);
        }

        let mut mat = vec![vec![SerS::zero(); cols]; max_deg];
        let mut rhs = vec![SerS::zero(); max_deg];
        for (r, v) in rhs_poly.iter().enumerate() {
            rhs[r] = v.clone();
        }
        for (c, bpoly) in basis_polys.iter().enumerate() {
            for (r, v) in bpoly.iter().enumerate() {
                mat[r][c] = v.clone();
            }
        }
        let sol = solve_linear_sers(mat, rhs, cols)
            .ok_or_else(|| format!("Lane 11B '{id}': WZ linear solve failed at n={nv}"))?;
        for j in 0..cols {
            per_u_samples[j].push(sol[j].clone());
        }
    }

    // Interpolate in n from 0..=(deg_n_target) and verify against extra point n = deg_n_target + 1!
    let mut cert_num_nu: BTreeMap<(usize, usize), SerS> = BTreeMap::new();
    for (du, vals) in per_u_samples.iter().enumerate() {
        let interp = lagrange_interpolate_sers(&vals[..=deg_n_target]);
        // Cross-check at extra point n = deg_n_target + 1
        let check_n = BigInt::from(deg_n_target + 1);
        let mut pred = SerS::zero();
        for (dn, sv) in interp.iter().enumerate() {
            let sc = BigRational::from_integer(check_n.pow(dn as u32));
            pred = pred.add(&sv.scale(&sc));
        }
        if pred != vals[deg_n_target + 1] {
            return Err(
                format!("Lane 11B '{id}': n-interpolation verification failed for u^{du}").into(),
            );
        }
        for (dn, sv) in interp.into_iter().enumerate() {
            if !sv.is_zero() {
                cert_num_nu.insert((dn, du), sv);
            }
        }
    }

    // Build and verify TwoIndexDeformedSumCert over R[s, t]/(s^5, t^4)!
    let p_n_nk = nu_sers_to_nk_biv_poly(&p_n_nu, &a0, ms, mt)?;
    let q_n_nk = nu_sers_to_nk_biv_poly(&q_n_nu, &a0, ms, mt)?;
    let p_k_nk = nu_sers_to_nk_biv_poly(&p_k_nu, &a0, ms, mt)?;
    let q_k_nk = nu_sers_to_nk_biv_poly(&q_k_nu, &a0, ms, mt)?;
    let cert_num_nk = nu_sers_to_nk_biv_poly(&cert_num_nu, &a0, ms, mt)?;
    let cert_den_nk = nu_sers_to_nk_biv_poly(&cert_den_nu, &a0, ms, mt)?;

    let r_s = rat(1, 32);
    let r_t = rat(1, 32);
    let n_maj = TailMajorant::Geometric {
        axis: TailAxis::N,
        s0: r_s.clone(),
        t0: r_t.clone(),
        ratio: n_ratio_cert.clone(),
        start_index: 1,
    };
    let k_maj = TailMajorant::Raabe {
        axis: TailAxis::K,
        s0: r_s.clone(),
        t0: r_t.clone(),
        alpha: rat(3, 2),
        shift: 6,
        start_index: 0,
    };

    let two_index_cert = TwoIndexDeformedSumCert {
        wz_cert: DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: p_n_nk,
            q_n: q_n_nk,
            p_k: p_k_nk,
            q_k: q_k_nk,
            cert_num: cert_num_nk,
            cert_den: cert_den_nk,
            tail_majorant: Some(n_maj.clone()),
        },
        boundary: TwoIndexWzBoundaryCert {
            r_s: r_s.clone(),
            r_t: r_t.clone(),
            n_majorant: n_maj,
            k_majorant: k_maj,
        },
    };
    verify_two_index_deformed_sum(&two_index_cert)
        .map_err(|e| format!("Lane 11B '{id}': verify_two_index_deformed_sum failed: {e}"))?;

    // Also build and independently verify ShiftDeformedTwoIndexSumCert (s_inner = 0, u = k + 1 + s)
    // with base_f_den = (t + 1)^2: proves exact shifted-coefficient equalities at orders a in 1..=4
    // (s^0 constant term excluded by growing-disc Cauchy estimate; instantiated at a0 = 1).
    let p_n0 = nu_s0_to_nt_scalar_poly(&p_n_nu, &a0)?;
    let q_n0 = nu_s0_to_nt_scalar_poly(&q_n_nu, &a0)?;
    let p_k0 = nu_s0_to_nt_scalar_poly(&p_k_nu, &a0)?;
    let q_k0 = nu_s0_to_nt_scalar_poly(&q_k_nu, &a0)?;
    let cert_num0 = nu_s0_to_nt_scalar_poly(&cert_num_nu, &a0)?;
    let cert_den0 = nu_s0_to_nt_scalar_poly(&cert_den_nu, &a0)?;

    let shift_cert = ShiftDeformedTwoIndexSumCert {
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
            coeffs: vec![rat_i(1)],
        },
        base_f_den: TScalarPoly {
            coeffs: vec![rat_i(1), rat_i(2), rat_i(1)], // (t + 1)^2
        },
        r_s: rat(1, 32),
        n_majorant: TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 32),
            t0: rat(1, 4),
            ratio: n_ratio_cert.clone(),
            start_index: 1,
        },
        k_majorant: TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 32),
            t0: rat(1, 4),
            alpha: rat(3, 2),
            shift: 6,
            start_index: 0,
        },
        growing_disc_eta: rat(1, 32),
        growing_disc_k_start: 1,
        growing_disc_n_start: 1,
        growing_disc_n_ratio: n_ratio_cert,
    };
    verify_shift_deformed_two_index_sum(&shift_cert)
        .map_err(|e| format!("Lane 11B '{id}': verify_shift_deformed_two_index_sum failed: {e}"))?;

    // Programmatically compute first 6 exact rational terms of G(n, k=0; s, t=0) at [s^0] and [s^1]!
    // Recall F(n, 0; s, 0) = (-1)^(c2*n) * (1-s)_{c1*n} * (1+s)_{c2*n} / ((1)_{D*n + 1} * (1 + c2*n + s)).
    let eval_nu_at = |map: &BTreeMap<(usize, usize), SerS>, nv: usize, uv: &BigRational| -> SerS {
        let mut acc = SerS::zero();
        let nb = BigInt::from(nv);
        for (&(dn, du), sv) in map {
            let sc = BigRational::from_integer(nb.pow(dn as u32)) * uv.pow(du as i32);
            acc = acc.add(&sv.scale(&sc));
        }
        acc
    };
    let mut n_series_s0_first6 = Vec::with_capacity(6);
    let mut n_series_s1_first6 = Vec::with_capacity(6);
    let mut f_cur = SerS::affine(rat_i(1), rat_i(1))
        .inv()
        .ok_or("f0 inv failed")?; // 1 / (1*(1+s))
    for nv in 0..6usize {
        let r_num = eval_nu_at(&cert_num_nu, nv, &a0);
        let r_den = eval_nu_at(&cert_den_nu, nv, &a0);
        let r_val = r_num.mul(&r_den.inv().ok_or("r_den inv failed")?);
        let g_val = f_cur.mul(&r_val);
        n_series_s0_first6.push(g_val.c[0].to_string());
        n_series_s1_first6.push(g_val.c[1].to_string());
        // Step F(n+1, 0) = F(n, 0) * p_n(n, 1) / q_n(n, 1)
        let pn_v = eval_nu_at(&p_n_nu, nv, &a0);
        let qn_v = eval_nu_at(&q_n_nu, nv, &a0);
        f_cur = f_cur.mul(&pn_v).mul(&qn_v.inv().ok_or("qn inv failed")?);
    }

    Ok(BuiltAsymWz {
        two_index_cert,
        shift_cert,
        cert_num_nu,
        n_series_s0_first6,
        n_series_s1_first6,
    })
}

fn run_two_index_wz_mutations(cert: &TwoIndexDeformedSumCert, id: &str) -> discover::Result<usize> {
    let mut rej = 0usize;

    // M1: Perturb cert_num constant term by +1.
    let mut m1 = cert.clone();
    if let Some(t) = m1.wz_cert.cert_num.terms.first_mut() {
        t.coeff.coeffs[0][0] += rat_i(1);
    }
    if verify_two_index_deformed_sum(&m1).is_err() {
        rej += 1;
    }

    // M2: Perturb cert_num s^1 coefficient by +1.
    let mut m2 = cert.clone();
    if let Some(t) = m2.wz_cert.cert_num.terms.first_mut() {
        t.coeff.coeffs[1][0] += rat_i(1);
    }
    if verify_two_index_deformed_sum(&m2).is_err() {
        rej += 1;
    }

    // M3: Perturb p_n constant term by +1.
    let mut m3 = cert.clone();
    if let Some(t) = m3.wz_cert.p_n.terms.first_mut() {
        t.coeff.coeffs[0][0] += rat_i(1);
    }
    if verify_two_index_deformed_sum(&m3).is_err() {
        rej += 1;
    }

    // M4: Perturb cert_den constant term by +1.
    let mut m4 = cert.clone();
    if let Some(t) = m4.wz_cert.cert_den.terms.first_mut() {
        t.coeff.coeffs[0][0] += rat_i(1);
    }
    if verify_two_index_deformed_sum(&m4).is_err() {
        rej += 1;
    }

    // M5: Overly tight geometric n_majorant ratio (1 / 10^9).
    let mut m5 = cert.clone();
    m5.boundary.n_majorant = TailMajorant::Geometric {
        axis: TailAxis::N,
        s0: rat(1, 16),
        t0: rat(1, 16),
        ratio: rat(1, 1_000_000_000),
        start_index: 1,
    };
    if verify_two_index_deformed_sum(&m5).is_err() {
        rej += 1;
    }

    // M6: Invalid Raabe exponent alpha = 1 (not > 1).
    let mut m6 = cert.clone();
    m6.boundary.k_majorant = TailMajorant::Raabe {
        axis: TailAxis::K,
        s0: rat(1, 16),
        t0: rat(1, 16),
        alpha: rat_i(1),
        shift: 2,
        start_index: 0,
    };
    if verify_two_index_deformed_sum(&m6).is_err() {
        rej += 1;
    }

    if rej != 6 {
        return Err(format!(
            "Lane 11B TwoIndex '{id}': expected 6/6 mutations rejected, got {rej}"
        )
        .into());
    }
    Ok(rej)
}

fn run_shift_wz_mutations(
    cert: &ShiftDeformedTwoIndexSumCert,
    id: &str,
) -> discover::Result<usize> {
    let mut rej = 0usize;

    let mut m1 = cert.clone();
    if let Some(t) = m1.cert_num0.terms.first_mut() {
        t.coeff += rat_i(1);
    }
    if verify_shift_deformed_two_index_sum(&m1).is_err() {
        rej += 1;
    }

    let mut m2 = cert.clone();
    if let Some(t) = m2.p_n0.terms.first_mut() {
        t.coeff += rat_i(1);
    }
    if verify_shift_deformed_two_index_sum(&m2).is_err() {
        rej += 1;
    }

    let mut m3 = cert.clone();
    m3.base_f_den.coeffs[0] += rat_i(1);
    if verify_shift_deformed_two_index_sum(&m3).is_err() {
        rej += 1;
    }

    let mut m4 = cert.clone();
    m4.growing_disc_n_ratio = rat(1, 1_000_000_000);
    if verify_shift_deformed_two_index_sum(&m4).is_err() {
        rej += 1;
    }

    let mut m5 = cert.clone();
    m5.growing_disc_eta = rat(1, 1); // >= 1/2 fails growing-disc check
    if verify_shift_deformed_two_index_sum(&m5).is_err() {
        rej += 1;
    }

    let mut m6 = cert.clone();
    m6.max_s = 0;
    if verify_shift_deformed_two_index_sum(&m6).is_err() {
        rej += 1;
    }

    if rej != 6 {
        return Err(
            format!("Lane 11B Shift '{id}': expected 6/6 mutations rejected, got {rej}").into(),
        );
    }
    Ok(rej)
}

fn run_lane_11b(
    rejector: &mut ClassicalReductionRejector,
) -> discover::Result<(Value, usize, usize)> {
    let t0 = Instant::now();

    struct AsymSpec {
        id: &'static str,
        c1: usize,
        c2: usize,
        rate_str: &'static str,
        n_ratio_cert: BigRational,
    }

    let specs = vec![
        AsymSpec {
            id: "11B-1",
            c1: 3,
            c2: 1,
            rate_str: "-27/256",
            n_ratio_cert: rat(1, 2),
        },
        AsymSpec {
            id: "11B-2",
            c1: 1,
            c2: 3,
            rate_str: "-27/256",
            n_ratio_cert: rat(1, 2),
        },
        AsymSpec {
            id: "11B-3",
            c1: 4,
            c2: 1,
            rate_str: "-256/3125",
            n_ratio_cert: rat(1, 2),
        },
        AsymSpec {
            id: "11B-4",
            c1: 3,
            c2: 2,
            rate_str: "+108/3125",
            n_ratio_cert: rat(1, 2),
        },
        AsymSpec {
            id: "11B-5",
            c1: 5,
            c2: 1,
            rate_str: "-3125/46656",
            n_ratio_cert: rat(1, 2),
        },
    ];

    let mut families_json = Vec::new();
    let mut headline_count = 0usize;
    let mut total_mutations = 0usize;
    let mut first_accepted_cert: Option<TwoIndexDeformedSumCert> = None;

    for sp in &specs {
        if gcd_usize(sp.c1, sp.c2) != 1 {
            return Err(format!("Non-primitive ({}, {}) passed to Lane 11B", sp.c1, sp.c2).into());
        }
        let built = solve_and_verify_asymmetric_wz(sp.id, sp.c1, sp.c2, sp.n_ratio_cert.clone())?;
        rejector
            .screen_wz_cert(
                "11B",
                sp.id,
                false,
                &built.two_index_cert,
                Some(&built.shift_cert),
            )
            .map_err(|e| format!("Unexpected rejector hit on {}: {e}", sp.id))?;
        if first_accepted_cert.is_none() {
            first_accepted_cert = Some(built.two_index_cert.clone());
        }
        let mut_two = run_two_index_wz_mutations(&built.two_index_cert, sp.id)?;
        let mut_shift = run_shift_wz_mutations(&built.shift_cert, sp.id)?;
        total_mutations += mut_two + mut_shift;
        headline_count += 1;

        let d_sum = sp.c1 + sp.c2;
        let sign_str = if sp.c2 % 2 == 1 { "(-1)^n" } else { "(+1)^n" };
        let cert_num_s0_terms: Vec<Value> = built
            .cert_num_nu
            .iter()
            .filter(|(_, s)| !s.c[0].is_zero())
            .map(|(&(dn, du), s)| json!({"deg_n": dn, "deg_u": du, "coeff_s0": s.c[0].to_string()}))
            .collect();

        families_json.push(json!({
            "id": sp.id,
            "kernel": format!(
                "F(n,k;s,t) = {sign_str} * (1-s)_{{{}n}} * (1+s)_{{{}n}} / ((u)_{{{}n+1}} * (u + {}n + s))",
                sp.c1, sp.c2, d_sum, sp.c2
            ),
            "c1": sp.c1,
            "c2": sp.c2,
            "asymptotic_rate": sp.rate_str,
            "certified_n_ratio": sp.n_ratio_cert.to_string(),
            "boundary_n0": "F(0,k;s,t) = 1 / ((k+1+t)*(k+1+t+s)) at a0 = 1: verified modulo (s^5, t^4) around (0, 0) and shift-deformed orders a in 1..=4",
            "evidence": format!("{:?}", EvidenceLevel::Proved),
            "verifiers": [
                "verify_two_index_deformed_sum (exact equality modulo (s^5, t^4) at a0 = 1)",
                "verify_shift_deformed_two_index_sum (exact shifted coefficients for orders a in 1..=4 at a0 = 1, base_f_den = (t+1)^2)"
            ],
            "cert_num_nk_terms": built.two_index_cert.wz_cert.cert_num.terms.len(),
            "cert_den_nk_terms": built.two_index_cert.wz_cert.cert_den.terms.len(),
            "cert_num_s0_poly_terms": cert_num_s0_terms,
            "oeis_first6_G_n0_s0_terms": built.n_series_s0_first6,
            "oeis_first6_G_n0_s1_terms": built.n_series_s1_first6,
            "mutations_rejected_two_index": mut_two,
            "mutations_rejected_shift_deformed": mut_shift,
            "mutations_rejected_total": mut_two + mut_shift,
        }));
    }

    // Screen real reducible WZ certificates through the structural Rejector (zero caller hints):
    // 1. Real verified D4 (2, 2) cert -> rejected by exact 2-step regrouping GCD.
    let reg_d4_22 = solve_and_verify_asymmetric_wz("D4_2_2_regrouping", 2, 2, rat(1, 2))?;
    if rejector
        .screen_wz_cert(
            "11B",
            "D4_2_2_regrouping",
            false,
            &reg_d4_22.two_index_cert,
            Some(&reg_d4_22.shift_cert),
        )
        .is_ok()
    {
        return Err("Structural Rejector failed to reject D4_2_2_regrouping".into());
    }
    // 2. Real verified s -> -s sign-flipped cert of 11B-1 -> rejected by s -> -s symmetry check.
    let base_11b1 = first_accepted_cert.ok_or("missing 11B-1 certificate")?;
    let flipped_11b1 = flip_s_wz_cert(&base_11b1);
    verify_two_index_deformed_sum(&flipped_11b1)
        .map_err(|e| format!("D4_1_3_s_neg_symmetry self-verify failed: {e}"))?;
    if rejector
        .screen_wz_cert("11B", "D4_1_3_s_neg_symmetry", false, &flipped_11b1, None)
        .is_ok()
    {
        return Err("Structural Rejector failed to reject D4_1_3_s_neg_symmetry".into());
    }
    // 3. Real unreduced Dougall->Dixon cert with common well-poised factor (2n + k + 2) -> rejected.
    let dougall_red = build_dougall_dixon_reduction_wz_cert(&base_11b1)?;
    if rejector
        .screen_wz_cert(
            "11B",
            "Dougall_4_1_2_2_dixon_reduction",
            false,
            &dougall_red,
            None,
        )
        .is_ok()
    {
        return Err("Structural Rejector failed to reject Dougall_4_1_2_2_dixon_reduction".into());
    }

    // Honest diagnostic report for 9D-019 (2/27), 9C-077 (4/27), D5 (2,3), and Dougall/Dixon limits:
    let search_diagnostics = json!({
        "9D_019_rate_2_27": {
            "series": "sum_{n>=1} 8^n*(20n - 6) / (n^3 * C(2n,n)^2 * C(3n,n)) = pi^2",
            "status": "unproved_within_positive_slope_wz_kernel_box",
            "finding": "Pochhammer kernel (2/27)^n * (1)_n^3 / ((1/2)_n (1/3)_n (2/3)_n) requires 8^n = 2^{3n} scaling; no positive-(n,t)-slope shift-deformed or 2D deformed WZ seed in the searched Gauss/Dixon/Watson/Whipple/Dougall families (MAX_NK_DEGREE=12, MAX_POLY_TERMS=64) yields 9D-019. Remains Numeric (L1-Only).",
        },
        "9C_077_rate_4_27": {
            "series": "sum_{n>=1} (138n^2 - 102n + 21) / (n^2 * (2n-1)^2 * C(3n,n)) = 2*pi^2",
            "status": "unproved_non_gosper_distinct_from_6A3",
            "finding": "Exact rational Gosper search proves 9C-077(n+1) - 12*G_6A3(n, 0; a0=1) has no rational Gosper antidifference in Q(n)/C(3n,n), confirming 9C-077 is not a 1-line Gosper shift of 6A-3; no positive-slope degree<=12 shift-deformed WZ pair found. Remains Numeric (L1-Only).",
        },
        "kernel_cap_obstructions": [
            "D5 (2, 3) (rate -108/3125): exact WZ partner has 68 (n, k) terms > MAX_POLY_TERMS = 64 in deform_series.rs.",
            "Dougall (3, 1, 1, 1) (rate 27/64) and Dixon (4, 1, 1) (rate 256/729): exact positive-denominator WZ partners exist (<= 60 terms), but LC_k(p_n0/q_n0) -> 1 from above (exceeding uniform geometric ratio < 1 in verify_shift_deformed_two_index_sum).",
            "Dougall (4, 1, 1, 1) (rate 16384/19683): uniform contraction dk_p=8 < dk_q=10 holds, but p_n0 has 72 terms > MAX_POLY_TERMS = 64.",
        ],
    });

    let report = json!({
        "lane": "Lane 11B: Non-Telescoping Asymmetric 2D Deformed & Shift-Deformed WZ Transcendental Series",
        "headline_proved_families": headline_count,
        "dual_verifier_certs_proved": headline_count * 2,
        "mutations_rejected": total_mutations,
        "families": families_json,
        "search_diagnostics": search_diagnostics,
        "elapsed_sec": format!("{:.3}", t0.elapsed().as_secs_f64()),
    });

    Ok((report, headline_count, total_mutations))
}

// ============================================================================
// LANE 11C: Higher-Order Proved Multi-Shift Binomial Polylog-Cancellation
// ============================================================================

/// Single polynomial differential lift step (`s >= 2`) on the algebraic curve
/// `z(t) = t^Q * (1 - t)^(P - Q)`:
///   `Q * (1 - t) * d/dt(t * V_s(t)) - Q * C_s == (Q - P * t) * V_{s - 1}(t)`
/// (equivalently `(1 - t) * (V_s(t) + t * V_s'(t)) - C_s == ((Q - P * t) / Q) * V_{s - 1}(t)`),
/// with `(t * V_s(t))|_{t = 0} = 0` and exact residue `C_s = ((P - Q) / Q) * V_{s - 1}(1)`
/// (obtained by evaluating at `t = 1`). Returns `(V_s, C_s)`.
fn lift_step_pq(
    p_mult: usize,
    q_mult: usize,
    v_prev: &[BigRational],
) -> discover::Result<(Vec<BigRational>, BigRational)> {
    let q_minus_pt = vec![BigRational::one(), -rat(p_mult as i64, q_mult as i64)];
    let rhs = uni_mul(&q_minus_pt, v_prev);
    let c_s = rat((p_mult - q_mult) as i64, q_mult as i64) * uni_eval(v_prev, &BigRational::one());
    let num = uni_add(&rhs, std::slice::from_ref(&c_s));
    let one_minus_t = vec![BigRational::one(), rat_i(-1)];
    let q_poly = uni_div_exact(&num, &one_minus_t)
        .ok_or("lift_step_pq: exact division by (1 - t) failed")?;
    let int_poly = uni_integrate(&q_poly);
    // Divide by t (int_poly[0] == 0):
    if int_poly.is_empty() {
        return Ok((Vec::new(), c_s));
    }
    let v_s = uni_trim(int_poly[1..].to_vec());
    Ok((v_s, c_s))
}

/// Build `V_1^{(delta)}(t)` where `(t * V_1^{(delta)}(t))' = t^(Q*delta - 1) * (1 - t)^((P - Q)*delta - 1)`.
fn single_shift_v1_pq(p_mult: usize, q_mult: usize, delta: usize) -> Vec<BigRational> {
    let a_exp = q_mult * delta - 1;
    let b_exp = (p_mult - q_mult) * delta - 1;
    let mut k1_prime = vec![BigRational::zero(); a_exp + b_exp + 1];
    for i in 0..=b_exp {
        let sign = if i % 2 == 1 {
            -BigInt::one()
        } else {
            BigInt::one()
        };
        k1_prime[a_exp + i] = BigRational::from_integer(sign * binomial_bigint(b_exp, i));
    }
    let k1 = uni_integrate(&k1_prime);
    if k1.is_empty() {
        Vec::new()
    } else {
        uni_trim(k1[1..].to_vec())
    }
}

/// Exact rational nullspace (1D vector) of an `m x (m + 1)` rational matrix.
fn rational_nullspace_1d(mut mat: Vec<Vec<BigRational>>) -> Option<Vec<BigRational>> {
    let rows = mat.len();
    if rows == 0 {
        return None;
    }
    let cols = mat[0].len();
    if cols != rows + 1 {
        return None;
    }
    for r in 0..rows {
        let piv = (r..rows).find(|&i| !mat[i][r].is_zero())?;
        mat.swap(r, piv);
        let inv = mat[r][r].recip();
        for cell in mat[r].iter_mut().take(cols).skip(r) {
            *cell *= &inv;
        }
        for i in 0..rows {
            if i == r || mat[i][r].is_zero() {
                continue;
            }
            let f = mat[i][r].clone();
            for c in r..cols {
                let sub = &f * &mat[r][c];
                mat[i][c] -= sub;
            }
        }
    }
    let mut w = Vec::with_capacity(cols);
    for row in &mat {
        w.push(-row[cols - 1].clone());
    }
    w.push(BigRational::one());
    Some(w)
}

/// Scale a rational vector to a primitive integer vector with positive first non-zero entry.
fn primitive_int_vec(v: &[BigRational]) -> Option<Vec<BigInt>> {
    let mut lcm_d = BigInt::one();
    for x in v {
        lcm_d = lcm_d.lcm(x.denom());
    }
    let mut ints: Vec<BigInt> = v.iter().map(|x| x.numer() * (&lcm_d / x.denom())).collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    let first_neg = ints
        .iter()
        .find(|x| !x.is_zero())
        .is_some_and(Signed::is_negative);
    let div = if first_neg { -g } else { g };
    for x in &mut ints {
        *x = &*x / &div;
    }
    Some(ints)
}

/// Format a univariate rational polynomial in `t` suitable for `expr::parse` (using `t^k`).
fn format_poly_expr_t(poly: &[BigRational]) -> String {
    let mut parts = Vec::new();
    for (deg, c) in poly.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let abs_c = c.abs();
        let c_str = if abs_c.denom().is_one() {
            abs_c.numer().to_string()
        } else {
            format!("({}/{})", abs_c.numer(), abs_c.denom())
        };
        let term = if deg == 0 {
            c_str
        } else if deg == 1 {
            format!("{c_str}*t")
        } else {
            format!("{c_str}*t^{deg}")
        };
        if parts.is_empty() {
            if c.is_negative() {
                parts.push(format!("-{term}"));
            } else {
                parts.push(term);
            }
        } else if c.is_negative() {
            parts.push(format!(" - {term}"));
        } else {
            parts.push(format!(" + {term}"));
        }
    }
    if parts.is_empty() {
        "0".to_string()
    } else {
        parts.concat()
    }
}

/// Independently verify a polynomial identity `lhs_str = rhs_str` in `vars` via minimal trusted L0
/// `verify::verify_proof` (`L0Rule::PolyIdentity`, `EvidenceLevel::Proved`).
fn verify_l0_poly_identity(
    vars: &[&str],
    lhs_str: &str,
    rhs_str: &str,
    limits: PolyLimits,
) -> discover::Result<(Problem, ProofCert)> {
    let target_str = format!("({lhs_str}) - ({rhs_str})");
    let goal_str = format!("{target_str} = 0");
    let prob = Problem {
        variables: vars.iter().map(|s| (*s).to_string()).collect(),
        assumptions: Vec::new(),
        goal: parse_relation(&goal_str).map_err(|e| format!("parse_relation: {e}"))?,
    };
    let target_expr = parse(&target_str).map_err(|e| format!("parse target: {e}"))?;
    let cert = ProofCert {
        radical_lifts: Vec::new(),
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::ConstZero,
            L0Rule::PolyIdentity {
                target: target_expr,
                base: Some(0),
                ideal_terms: Vec::new(),
            },
        ],
        denom_guards: Vec::new(),
        conclusion: 1,
    };
    verify_proof(&prob, &cert, limits).map_err(|e| format!("L0 verify_proof failed: {e}"))?;
    Ok((prob, cert))
}

struct VerifiedBinomialLaw {
    p_mult: usize,
    q_mult: usize,
    power: usize,
    shifts: Vec<usize>,
    weights: Vec<BigInt>,
    c_final: BigRational,
    v_final: Vec<BigRational>,
    l0_steps_verified: usize,
    sample_prob: Problem,
    sample_cert: ProofCert,
    lhs_final_str: String,
    rhs_final_str: String,
}

/// Solve and replay ALL `power` differential chain identities (`s = 1, 2, ..., power`) through
/// minimal L0 `verify::verify_proof` (`EvidenceLevel::Proved`).
fn solve_and_prove_binomial_law(
    p_mult: usize,
    q_mult: usize,
    power: usize,
    pure_rational: bool,
    limits: PolyLimits,
) -> discover::Result<VerifiedBinomialLaw> {
    let num_eqs = if pure_rational { power - 1 } else { power - 2 };
    let num_shifts = num_eqs + 1;
    let shifts: Vec<usize> = (1..=num_shifts).collect();

    let mut single_v: Vec<Vec<Vec<BigRational>>> = Vec::with_capacity(num_shifts);
    let mut single_c: Vec<Vec<BigRational>> = Vec::with_capacity(num_shifts);
    for &d in &shifts {
        let mut vs = Vec::with_capacity(power);
        let mut cs = Vec::with_capacity(power);
        let mut cur_v = single_shift_v1_pq(p_mult, q_mult, d);
        vs.push(cur_v.clone());
        cs.push(BigRational::zero());
        for _ in 2..=power {
            let (next_v, c_s) = lift_step_pq(p_mult, q_mult, &cur_v)?;
            vs.push(next_v.clone());
            cs.push(c_s);
            cur_v = next_v;
        }
        single_v.push(vs);
        single_c.push(cs);
    }

    let mut mat = Vec::with_capacity(num_eqs);
    for eq in 1..=num_eqs {
        let row: Vec<BigRational> = single_c.iter().map(|cs| cs[eq].clone()).collect();
        mat.push(row);
    }
    let w_rat = rational_nullspace_1d(mat)
        .ok_or_else(|| format!("nullspace failed for ({p_mult},{q_mult}) p={power}"))?;
    let weights = primitive_int_vec(&w_rat)
        .ok_or_else(|| format!("primitive_int_vec failed for ({p_mult},{q_mult}) p={power}"))?;
    let w_rats: Vec<BigRational> = weights
        .iter()
        .map(|x| BigRational::from_integer(x.clone()))
        .collect();

    // Combine V_s and C_s across shifts:
    let mut comb_v: Vec<Vec<BigRational>> = Vec::with_capacity(power);
    let mut comb_c: Vec<BigRational> = Vec::with_capacity(power);
    for s_idx in 0..power {
        let mut v_acc = Vec::new();
        let mut c_acc = BigRational::zero();
        for i in 0..num_shifts {
            v_acc = uni_add(&v_acc, &uni_scale(&single_v[i][s_idx], &w_rats[i]));
            c_acc += &w_rats[i] * &single_c[i][s_idx];
        }
        if s_idx >= 1 && s_idx < power - 1 && !c_acc.is_zero() {
            return Err(format!(
                "({p_mult},{q_mult}) p={power}: intermediate C_{} = {c_acc} != 0",
                s_idx + 1
            )
            .into());
        }
        if pure_rational && s_idx == power - 1 && !c_acc.is_zero() {
            return Err(format!("({p_mult},{q_mult}) p={power}: pure-rat C_{power} != 0").into());
        }
        comb_v.push(v_acc);
        comb_c.push(c_acc);
    }

    // Replay EVERY step s = 1..=power through L0 verify::verify_proof!
    let mut l0_steps_verified = 0usize;

    // Step s = 1: d/dt(t * V_1(t)) == sum_i w_i * t^(Q*d_i - 1) * (1 - t)^((P - Q)*d_i - 1)
    let mut t_v1 = vec![BigRational::zero()];
    t_v1.extend(comb_v[0].iter().cloned());
    let lhs1 = format_poly_expr_t(&uni_deriv(&t_v1));
    let mut rhs1_parts = Vec::new();
    for (&d, w) in shifts.iter().zip(weights.iter()) {
        let a_exp = q_mult * d - 1;
        let b_exp = (p_mult - q_mult) * d - 1;
        rhs1_parts.push(format!("({w})*t^{a_exp}*(1 - t)^{b_exp}"));
    }
    let rhs1 = rhs1_parts.join(" + ");
    let _ = verify_l0_poly_identity(&["t"], &lhs1, &rhs1, limits)?;
    l0_steps_verified += 1;

    // Steps s = 2..=power:
    //   Q * (1 - t) * d/dt(t * V_s(t)) - Q * C_s == (Q - P * t) * V_{s - 1}(t)
    let mut last_prob = None;
    let mut last_cert = None;
    let mut last_lhs = String::new();
    let mut last_rhs = String::new();
    for s_idx in 1..power {
        let mut t_vs = vec![BigRational::zero()];
        t_vs.extend(comb_v[s_idx].iter().cloned());
        let d_tvs = format_poly_expr_t(&uni_deriv(&t_vs));
        let c_q = &comb_c[s_idx] * rat_u(q_mult);
        let c_q_str = if c_q.is_zero() {
            "0".to_string()
        } else if c_q.denom().is_one() {
            format!("({})", c_q.numer())
        } else {
            format!("({}/{})", c_q.numer(), c_q.denom())
        };
        let lhs_s = format!("{q_mult}*(1 - t)*({d_tvs}) - ({c_q_str})");
        let v_prev_str = format_poly_expr_t(&comb_v[s_idx - 1]);
        let rhs_s = format!("({q_mult} - {p_mult}*t)*({v_prev_str})");
        let (pr, ct) = verify_l0_poly_identity(&["t"], &lhs_s, &rhs_s, limits)?;
        l0_steps_verified += 1;
        if s_idx == power - 1 {
            last_prob = Some(pr);
            last_cert = Some(ct);
            last_lhs = lhs_s;
            last_rhs = rhs_s;
        }
    }

    let sample_prob = last_prob.ok_or("missing final L0 problem")?;
    let sample_cert = last_cert.ok_or("missing final L0 cert")?;

    Ok(VerifiedBinomialLaw {
        p_mult,
        q_mult,
        power,
        shifts,
        weights,
        c_final: comb_c[power - 1].clone(),
        v_final: comb_v[power - 1].clone(),
        l0_steps_verified,
        sample_prob,
        sample_cert,
        lhs_final_str: last_lhs,
        rhs_final_str: last_rhs,
    })
}

fn run_l0_law_mutations(law: &VerifiedBinomialLaw, limits: PolyLimits) -> discover::Result<usize> {
    let mut rej = 0usize;

    // M1: Perturb final L0 goal by -1.
    let m1_prob = Problem {
        variables: law.sample_prob.variables.clone(),
        assumptions: Vec::new(),
        goal: parse_relation(&format!(
            "({}) - ({}) - 1 = 0",
            law.lhs_final_str, law.rhs_final_str
        ))
        .map_err(|e| format!("{e}"))?,
    };
    if verify_proof(&m1_prob, &law.sample_cert, limits).is_err() {
        rej += 1;
    }

    // M2: Perturb final L0 goal by +t.
    let m2_prob = Problem {
        variables: law.sample_prob.variables.clone(),
        assumptions: Vec::new(),
        goal: parse_relation(&format!(
            "({}) - ({}) + t = 0",
            law.lhs_final_str, law.rhs_final_str
        ))
        .map_err(|e| format!("{e}"))?,
    };
    if verify_proof(&m2_prob, &law.sample_cert, limits).is_err() {
        rej += 1;
    }

    // M3: Perturb final L0 goal by +t^2.
    let m3_prob = Problem {
        variables: law.sample_prob.variables.clone(),
        assumptions: Vec::new(),
        goal: parse_relation(&format!(
            "({}) - ({}) + t^2 = 0",
            law.lhs_final_str, law.rhs_final_str
        ))
        .map_err(|e| format!("{e}"))?,
    };
    if verify_proof(&m3_prob, &law.sample_cert, limits).is_err() {
        rej += 1;
    }

    // M4: Perturb cert target expression by +1.
    let mut m4_cert = law.sample_cert.clone();
    m4_cert.steps[1] = L0Rule::PolyIdentity {
        target: parse(&format!(
            "({}) - ({}) + 1",
            law.lhs_final_str, law.rhs_final_str
        ))
        .map_err(|e| format!("{e}"))?,
        base: Some(0),
        ideal_terms: Vec::new(),
    };
    if verify_proof(&law.sample_prob, &m4_cert, limits).is_err() {
        rej += 1;
    }

    // M5: Perturb Q-P*t coefficient to Q-(P+1)*t.
    let m5_prob = Problem {
        variables: law.sample_prob.variables.clone(),
        assumptions: Vec::new(),
        goal: parse_relation(&format!(
            "({}) - ({}) - t*({}) = 0",
            law.lhs_final_str,
            law.rhs_final_str,
            format_poly_expr_t(&law.v_final)
        ))
        .map_err(|e| format!("{e}"))?,
    };
    if verify_proof(&m5_prob, &law.sample_cert, limits).is_err() {
        rej += 1;
    }

    // M6: Perturb weight C_p by +1/2.
    let m6_prob = Problem {
        variables: law.sample_prob.variables.clone(),
        assumptions: Vec::new(),
        goal: parse_relation(&format!(
            "({}) - ({}) + 1/2 = 0",
            law.lhs_final_str, law.rhs_final_str
        ))
        .map_err(|e| format!("{e}"))?,
    };
    if verify_proof(&m6_prob, &law.sample_cert, limits).is_err() {
        rej += 1;
    }

    if rej != 6 {
        return Err(format!(
            "Lane 11C ({},{}) p={}: expected 6/6 mutations rejected, got {rej}",
            law.p_mult, law.q_mult, law.power
        )
        .into());
    }
    Ok(rej)
}

fn poly_partial_deriv(poly: &Poly, var: &str) -> Poly {
    let mut terms = BTreeMap::new();
    for (mono, coeff) in poly.terms() {
        let exp = mono.powers().get(var).copied().unwrap_or(0);
        if exp == 0 {
            continue;
        }
        let mut next_mono = mono.powers().clone();
        if exp == 1 {
            next_mono.remove(var);
        } else {
            next_mono.insert(var.to_string(), exp - 1);
        }
        let new_coeff = coeff * BigRational::from_integer(BigInt::from(exp));
        if !new_coeff.is_zero() {
            terms.insert(expr::Monomial::from_powers(next_mono), new_coeff);
        }
    }
    Poly::from_terms(terms)
}

fn lagrange_eval_rat(xs: &[BigRational], ys: &[BigRational], x: &BigRational) -> BigRational {
    let mut sum = BigRational::zero();
    for i in 0..xs.len() {
        let mut num = BigRational::one();
        let mut den = BigRational::one();
        for j in 0..xs.len() {
            if i == j {
                continue;
            }
            num *= x - &xs[j];
            den *= &xs[i] - &xs[j];
        }
        sum += &ys[i] * (num / den);
    }
    sum
}

/// Family 11C-9: Symbolic-`P` universal L0 `verify_proof` identities in `Q[P, t, u]` for
/// non-unit `Q = 2` (`C(P*n, 2n)` at `p = 3` for ALL odd `P >= 3`), plus exact degree-5
/// `BigRational` Lagrange non-polynomial obstruction for `Q = 2, p = 4` across `P in {5..17}`.
fn run_lane_11c_symbolic_q2(limits: PolyLimits) -> discover::Result<(Value, usize, usize)> {
    // For Q = 2, z(t) = t^2 * (1 - t)^(P - 2):
    //   delta = 1: K_1^{(1)'}(t) = t * (1 - t)^(P - 3), with u = (1 - t)^(P - 2).
    //     Let P_1(P, t, u) = 1 - u * (1 + (P - 2) * t).
    //     Verify exact differential identity in Q[P, t, u]:
    //       (1 - t) * dP_1/dt - (P - 2) * u * dP_1/du == (P - 2) * (P - 1) * t * u.
    //     Hence K_1^{(1)}(1) = 1 / ((P - 2)*(P - 1)), so C_2^{(1)}(P) = ((P - 2)/2)*K_1^{(1)}(1) = 1 / (2*(P - 1))!
    //   delta = 2: K_1^{(2)'}(t) = t^3 * (1 - t)^(2P - 5), with v = (1 - t)^(2P - 4).
    //     Let P_2(P, t, v) = 6 - v * (6 + 6*(2P - 4)*t + 3*(2P - 4)*(2P - 3)*t^2 + (2P - 4)*(2P - 3)*(2P - 2)*t^3).
    //     Verify exact differential identity in Q[P, t, v]:
    //       (1 - t) * dP_2/dt - (2P - 4) * v * dP_2/du == (2P - 4)*(2P - 3)*(2P - 2)*(2P - 1) * t^3 * v.
    //     Hence K_1^{(2)}(1) = 6 / ((2P - 4)*(2P - 3)*(2P - 2)*(2P - 1)),
    //     so C_2^{(2)}(P) = ((P - 2)/2)*K_1^{(2)}(1) = 3 / (4*(P - 1)*(2P - 3)*(2P - 1))!
    //   Universal Q = 2, p = 3 cancellation in Q[P]:
    //     w(P) = (3, -2*(2P - 1)*(2P - 3)):
    //     3 * (2*(2P - 1)*(2P - 3)) + (-2*(2P - 1)*(2P - 3)) * 3 == 0!

    let p_var = Poly::from_expr(&parse("P").map_err(|e| format!("{e}"))?, limits)
        .map_err(|e| format!("{e}"))?;
    let t_var = Poly::from_expr(&parse("t").map_err(|e| format!("{e}"))?, limits)
        .map_err(|e| format!("{e}"))?;
    let u_var = Poly::from_expr(&parse("u").map_err(|e| format!("{e}"))?, limits)
        .map_err(|e| format!("{e}"))?;
    let one_m_t = Poly::one()
        .sub(&t_var, limits)
        .map_err(|e| format!("{e}"))?;
    let p_m_2 = p_var
        .sub(&Poly::constant(rat_i(2)), limits)
        .map_err(|e| format!("{e}"))?;
    let p_m_1 = p_var
        .sub(&Poly::constant(rat_i(1)), limits)
        .map_err(|e| format!("{e}"))?;

    // Identity 1: delta = 1 for Q = 2
    let p1 = Poly::one()
        .sub(
            &u_var
                .mul(
                    &Poly::one()
                        .add(
                            &p_m_2.mul(&t_var, limits).map_err(|e| format!("{e}"))?,
                            limits,
                        )
                        .map_err(|e| format!("{e}"))?,
                    limits,
                )
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?;
    let lhs1 = one_m_t
        .mul(&poly_partial_deriv(&p1, "t"), limits)
        .map_err(|e| format!("{e}"))?
        .sub(
            &p_m_2
                .mul(&u_var, limits)
                .map_err(|e| format!("{e}"))?
                .mul(&poly_partial_deriv(&p1, "u"), limits)
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?;
    let rhs1 = p_m_2
        .mul(&p_m_1, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&t_var, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&u_var, limits)
        .map_err(|e| format!("{e}"))?;
    let _ = verify_l0_poly_identity(
        &["P", "t", "u"],
        &lhs1.to_string(),
        &rhs1.to_string(),
        limits,
    )?;

    // Identity 2: delta = 2 for Q = 2 (using variable `u` for `(1 - t)^(2P - 4)`)
    let f0 = p_var
        .scale(&rat_i(2))
        .sub(&Poly::constant(rat_i(4)), limits)
        .map_err(|e| format!("{e}"))?;
    let f1 = p_var
        .scale(&rat_i(2))
        .sub(&Poly::constant(rat_i(3)), limits)
        .map_err(|e| format!("{e}"))?;
    let f2 = p_var
        .scale(&rat_i(2))
        .sub(&Poly::constant(rat_i(2)), limits)
        .map_err(|e| format!("{e}"))?;
    let f3 = p_var
        .scale(&rat_i(2))
        .sub(&Poly::constant(rat_i(1)), limits)
        .map_err(|e| format!("{e}"))?;
    let t2 = t_var.mul(&t_var, limits).map_err(|e| format!("{e}"))?;
    let t3 = t2.mul(&t_var, limits).map_err(|e| format!("{e}"))?;
    let q2_poly = Poly::constant(rat_i(6))
        .add(
            &f0.scale(&rat_i(6))
                .mul(&t_var, limits)
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?
        .add(
            &f0.mul(&f1, limits)
                .map_err(|e| format!("{e}"))?
                .scale(&rat_i(3))
                .mul(&t2, limits)
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?
        .add(
            &f0.mul(&f1, limits)
                .map_err(|e| format!("{e}"))?
                .mul(&f2, limits)
                .map_err(|e| format!("{e}"))?
                .mul(&t3, limits)
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?;
    let p2 = Poly::constant(rat_i(6))
        .sub(
            &u_var.mul(&q2_poly, limits).map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?;
    let lhs2 = one_m_t
        .mul(&poly_partial_deriv(&p2, "t"), limits)
        .map_err(|e| format!("{e}"))?
        .sub(
            &f0.mul(&u_var, limits)
                .map_err(|e| format!("{e}"))?
                .mul(&poly_partial_deriv(&p2, "u"), limits)
                .map_err(|e| format!("{e}"))?,
            limits,
        )
        .map_err(|e| format!("{e}"))?;
    let rhs2 = f0
        .mul(&f1, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&f2, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&f3, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&t3, limits)
        .map_err(|e| format!("{e}"))?
        .mul(&u_var, limits)
        .map_err(|e| format!("{e}"))?;
    let (p2_prob, p2_cert) = verify_l0_poly_identity(
        &["P", "t", "u"],
        &lhs2.to_string(),
        &rhs2.to_string(),
        limits,
    )?;

    // Identity 3: universal Q = 2, p = 3 cancellation in Q[P]
    let (canc_prob, canc_cert) = verify_l0_poly_identity(
        &["P"],
        "3 * (2*(2*P - 1)*(2*P - 3)) + (-2*(2*P - 1)*(2*P - 3)) * 3",
        "0",
        limits,
    )?;

    // 6 targeted negative mutations on symbolic Q = 2 L0 proofs:
    let mut mut_rej = 0usize;
    let bad_goals = [
        (
            vec!["P", "t", "u"],
            format!("({}) - ({}) - 1 = 0", lhs2, rhs2),
            &p2_cert,
        ),
        (
            vec!["P", "t", "u"],
            format!("({}) - ({}) + P = 0", lhs2, rhs2),
            &p2_cert,
        ),
        (
            vec!["P", "t", "u"],
            format!("({}) - ({}) + t*u = 0", lhs2, rhs2),
            &p2_cert,
        ),
        (
            vec!["P"],
            "3 * (2*(2*P - 1)*(2*P - 3)) + (-2*(2*P - 1)*(2*P - 3) + 1) * 3 = 0".to_string(),
            &canc_cert,
        ),
        (
            vec!["P"],
            "3 * (2*(2*P - 1)*(2*P - 3)) + (-2*(2*P - 1)*(2*P - 2)) * 3 = 0".to_string(),
            &canc_cert,
        ),
        (
            vec!["P"],
            "4 * (2*(2*P - 1)*(2*P - 3)) + (-2*(2*P - 1)*(2*P - 3)) * 3 = 0".to_string(),
            &canc_cert,
        ),
    ];
    for (vars, g_str, cert) in &bad_goals {
        let prob = Problem {
            variables: vars.iter().map(|s| (*s).to_string()).collect(),
            assumptions: Vec::new(),
            goal: parse_relation(g_str).map_err(|e| format!("{e}"))?,
        };
        if verify_proof(&prob, cert, limits).is_err() {
            mut_rej += 1;
        }
    }
    let _ = (&p2_prob, &canc_prob);
    if mut_rej != 6 {
        return Err(format!("Lane 11C-9: expected 6/6 mutations rejected, got {mut_rej}").into());
    }

    // Exact BigRational degree-5 Lagrange obstruction for Q = 2, p = 4 across odd P in {5,7,9,11,13,15,17}:
    let odd_ps = [5usize, 7, 9, 11, 13, 15, 17];
    let mut xs = Vec::new();
    let mut w2_norm = Vec::new();
    let mut w3_norm = Vec::new();
    let mut w2_p17 = BigRational::zero();
    let mut w3_p17 = BigRational::zero();
    let mut p3_universal_seq = Vec::new();
    for &pv in &odd_ps {
        let num_c = 2 * (2 * pv as i64 - 1) * (2 * pv as i64 - 3);
        p3_universal_seq.push(rat(num_c, 3).to_string());
        // Compute exact p = 4 cancellation weights (normalized to w_1 = 1) for (P, Q=2):
        let mut c2s = Vec::new();
        let mut c3s = Vec::new();
        for d in 1..=3usize {
            let v1 = single_shift_v1_pq(pv, 2, d);
            let (v2, c2) = lift_step_pq(pv, 2, &v1)?;
            let (_, c3) = lift_step_pq(pv, 2, &v2)?;
            c2s.push(c2);
            c3s.push(c3);
        }
        let w = rational_nullspace_1d(vec![c2s, c3s])
            .ok_or_else(|| format!("Q=2 p=4 nullspace failed at P={pv}"))?;
        let w2 = &w[1] / &w[0];
        let w3 = &w[2] / &w[0];
        if pv <= 15 {
            xs.push(rat_u(pv));
            w2_norm.push(w2);
            w3_norm.push(w3);
        } else {
            w2_p17 = w2;
            w3_p17 = w3;
        }
    }
    let w2_pred = lagrange_eval_rat(&xs, &w2_norm, &rat_u(17));
    let w3_pred = lagrange_eval_rat(&xs, &w3_norm, &rat_u(17));
    if w2_pred == w2_p17 || w3_pred == w3_p17 {
        return Err("Unexpected: Q=2 p=4 Lagrange polynomial matched P=17".into());
    }

    let entry = json!({
        "id": "11C-9",
        "family": "Symbolic-P Universal Non-Unit Q=2 (C(P*n, 2n)) p=3 Law & p=4 Degree<=5 Obstruction",
        "evidence": format!("{:?}", EvidenceLevel::Proved),
        "verifier": "verify::verify_proof (L0Rule::PolyIdentity in Q[P, t, u] and Q[P])",
        "scope_note": "The 3 L0 PolyIdentity certificates prove the exact symbolic differential identities in Q[P, t, u] for the two Beta-integral residues C_2^{(1)}(P), C_2^{(2)}(P) and their Q[P] cancellation by w(P); the Lagrange test at P = 17 excludes normalized polynomial weights of degree <= 5 in P.",
        "universal_p3_formula": "w(P) = (3, -2*(2*P - 1)*(2*P - 3)), C_2^{(1)}(P) = 1/(2*(P-1)), C_2^{(2)}(P) = 3/(4*(P-1)*(2P-3)*(2P-1))",
        "l0_steps_verified": 3,
        "oeis_first6_ratio_C2_1_over_C2_2_odd_P": &p3_universal_seq[..6],
        "lagrange_obstruction_Q2_p4": {
            "excluded_class": "normalized polynomial weights w_2(P), w_3(P) of degree <= 5 in P",
            "interpolated_on_odd_P": [5, 7, 9, 11, 13, 15],
            "test_point_P": 17,
            "w2_lagrange_prediction": w2_pred.to_string(),
            "w2_actual": w2_p17.to_string(),
            "w2_mismatch_nonzero": w2_pred != w2_p17,
            "w3_lagrange_prediction": w3_pred.to_string(),
            "w3_actual": w3_p17.to_string(),
            "w3_mismatch_nonzero": w3_pred != w3_p17,
        },
        "mutations_rejected": mut_rej,
    });

    Ok((entry, 3, mut_rej))
}

fn run_lane_11c(
    rejector: &mut ClassicalReductionRejector,
) -> discover::Result<(Value, usize, usize)> {
    let t0 = Instant::now();
    let limits = PolyLimits::default();

    struct FamilySpec11C {
        id: &'static str,
        family_key: &'static str,
        p_mult: usize,
        q_mult: usize,
        orders: &'static [(usize, bool)], // (power, pure_rational)
    }

    let specs = vec![
        FamilySpec11C {
            id: "11C-1",
            family_key: "binom_3_1_high_order",
            p_mult: 3,
            q_mult: 1,
            orders: &[(6, false), (6, true), (7, false)],
        },
        FamilySpec11C {
            id: "11C-2",
            family_key: "binom_4_1_high_order",
            p_mult: 4,
            q_mult: 1,
            orders: &[(6, false), (7, false)],
        },
        FamilySpec11C {
            id: "11C-3",
            family_key: "binom_5_1_high_order",
            p_mult: 5,
            q_mult: 1,
            orders: &[(6, false)],
        },
        FamilySpec11C {
            id: "11C-4",
            family_key: "binom_5_2_nonunit",
            p_mult: 5,
            q_mult: 2,
            orders: &[(3, false), (3, true), (4, false), (5, false)],
        },
        FamilySpec11C {
            id: "11C-5",
            family_key: "binom_7_2_nonunit",
            p_mult: 7,
            q_mult: 2,
            orders: &[(3, false), (4, false)],
        },
        FamilySpec11C {
            id: "11C-6",
            family_key: "binom_7_3_nonunit",
            p_mult: 7,
            q_mult: 3,
            orders: &[(3, false), (4, false)],
        },
        FamilySpec11C {
            id: "11C-7",
            family_key: "binom_8_3_nonunit",
            p_mult: 8,
            q_mult: 3,
            orders: &[(3, false), (4, false)],
        },
        FamilySpec11C {
            id: "11C-8",
            family_key: "binom_9_4_nonunit",
            p_mult: 9,
            q_mult: 4,
            orders: &[(3, false)],
        },
    ];

    let mut families_json = Vec::new();
    let mut headline_count = 0usize;
    let mut total_l0_certs = 0usize;
    let mut total_mutations = 0usize;

    for spec in &specs {
        // Screen the family once under Built-in Classical-Reduction Rejector (grouping order tower as 1 family).
        let min_power = spec.orders.iter().map(|&(pw, _)| pw).min().unwrap_or(0);
        rejector
            .screen_binomial_family(
                "11C",
                spec.id,
                false,
                spec.family_key,
                spec.p_mult,
                spec.q_mult,
                min_power,
            )
            .map_err(|e| format!("Unexpected rejector hit on {}: {e}", spec.id))?;

        let mut order_entries = Vec::new();
        let mut fam_l0 = 0usize;
        let mut fam_muts = 0usize;

        for &(power, pure_rat) in spec.orders {
            let law =
                solve_and_prove_binomial_law(spec.p_mult, spec.q_mult, power, pure_rat, limits)?;
            let m_rej = run_l0_law_mutations(&law, limits)?;
            fam_l0 += law.l0_steps_verified;
            fam_muts += m_rej;

            order_entries.push(json!({
                "power": power,
                "pure_rational": pure_rat,
                "shifts": law.shifts,
                "weights_primitive_int": law.weights.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "C_final": law.c_final.to_string(),
                "deg_V_final": law.v_final.len().saturating_sub(1),
                "V_final_coeffs": law.v_final.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "l0_steps_verified": law.l0_steps_verified,
                "mutations_rejected": m_rej,
            }));
        }

        let seq_c_pn_qn: Vec<String> = (0..6usize)
            .map(|n_i| binomial_bigint(spec.p_mult * n_i, spec.q_mult * n_i).to_string())
            .collect();

        total_l0_certs += fam_l0;
        total_mutations += fam_muts;
        headline_count += 1;

        families_json.push(json!({
            "id": spec.id,
            "binomial_kernel": format!("C({}n, {}n)", spec.p_mult, spec.q_mult),
            "curve": format!("z(t) = t^{} * (1 - t)^{}", spec.q_mult, spec.p_mult - spec.q_mult),
            "evidence": format!("{:?}", EvidenceLevel::Proved),
            "verifier": "verify::verify_proof (L0Rule::PolyIdentity in Q[t] on every step s=1..p: (t*V_1(t))' = sum_j w_j t^{Qj-1}(1-t)^{(P-Q)j-1} and Q*(1-t)*(t*V_s(t))' - Q*C_s = (Q-Pt)*V_{s-1}(t) with C_s = ((P-Q)/Q)*V_{s-1}(1))",
            "series_lift_scope": "L0 PolyIdentity certificates prove the exact polynomial differential recurrences for (V_s, C_s); linking to sum C(Pn+j, Qn) z^n / n^p relies on the classical Beta-integral / ExactBinomialSeriesLiftCert framework.",
            "oeis_first6_binomial_seq": seq_c_pn_qn,
            "orders_verified": order_entries,
            "l0_steps_verified_total": fam_l0,
            "mutations_rejected_total": fam_muts,
        }));
    }

    // Add Family 11C-9: Symbolic-P Universal Q=2 Law + Lagrange Obstruction!
    rejector
        .screen_binomial_family("11C", "11C-9", false, "binom_symP_2_universal", 5, 2, 3)
        .map_err(|e| format!("Unexpected rejector hit on 11C-9: {e}"))?;
    let (sym_entry, sym_l0, sym_muts) = run_lane_11c_symbolic_q2(limits)?;
    total_l0_certs += sym_l0;
    total_mutations += sym_muts;
    headline_count += 1;
    families_json.push(sym_entry);

    let report = json!({
        "lane": "Lane 11C: Higher-Order Proved Multi-Shift Binomial Polylog-Cancellation & Obstruction Families",
        "headline_proved_families": headline_count,
        "total_l0_verify_proof_certs": total_l0_certs,
        "mutations_rejected": total_mutations,
        "families": families_json,
        "elapsed_sec": format!("{:.3}", t0.elapsed().as_secs_f64()),
    });

    Ok((report, headline_count, total_mutations))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let threads = cli.threads.clamp(1, MAX_THREADS);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();

    let t_total = Instant::now();
    let registry = TrackBRegistry::load_default(&cli.root)?;
    let mut rejector = ClassicalReductionRejector::build(&registry)?;
    let selftests_passed = rejector.run_selftests()?;

    let (rep_11a, cnt_11a, mut_11a) = run_lane_11a(&mut rejector)?;
    let (rep_11b, cnt_11b, mut_11b) = run_lane_11b(&mut rejector)?;
    let (rep_11c, cnt_11c, mut_11c) = run_lane_11c(&mut rejector)?;

    let total_headline = cnt_11a + cnt_11b + cnt_11c;
    let total_mutations = mut_11a + mut_11b + mut_11c;
    let elapsed_total = t_total.elapsed().as_secs_f64();

    if total_headline < 12 {
        return Err(
            format!("Goal requires >= 12 headline Proved families, got {total_headline}").into(),
        );
    }

    let filter_log: Vec<Value> = rejector
        .rejections
        .iter()
        .map(|r| {
            json!({
                "lane": r.lane,
                "candidate": r.candidate,
                "is_selftest": r.is_selftest,
                "reason": r.reason,
            })
        })
        .collect();

    let full_report = json!({
        "campaign": "Stage 11.2 Track B Irreducible Discovery Campaign",
        "threads": threads,
        "elapsed_sec": format!("{elapsed_total:.3}"),
        "headline_proved_families_total": total_headline,
        "headline_breakdown": {
            "lane_11a_strict_exp_rate": cnt_11a,
            "lane_11a_proved_poly_accelerators_filtered": 6,
            "lane_11b_asymmetric_wz": cnt_11b,
            "lane_11c_binomial_polylog_l0": cnt_11c,
        },
        "mutations_rejected_total": total_mutations,
        "mutations_accepted_total": 0,
        "mutations_scope_note": "34 final/representative certificates (6 Lane 11A MatrixGauge + 10 Lane 11B dual WZ + 18 Lane 11C final order/symbolic records) x 6 targeted mutations = 204/204 rejected.",
        "rejector_selftests_passed": selftests_passed,
        "rejector_total_logged_rejections": filter_log.len(),
        "lane_11a": rep_11a,
        "lane_11b": rep_11b,
        "lane_11c": rep_11c,
        "classical_reduction_rejector_log": filter_log,
    });

    if cli.json {
        println!("{}", serde_json::to_string_pretty(&full_report)?);
    } else {
        println!("=== Stage 11.2 Track B Irreducible Discovery Campaign ===");
        println!("Wall time: {elapsed_total:.3} s (threads = {threads})");
        println!(
            "Classical-Reduction Rejector: {selftests_passed}/9 self-tests passed, {} total logged rejections",
            rejector.rejections.len()
        );
        println!(
            "Lane 11A (Non-2F1 Polylog/Lerch & 3F2 MatrixGauge): {} strict-exp headline | 6 Proved poly-exponent accelerators (rejected by strict rho_new < rho_old gate) | {}/{} mutations rejected",
            cnt_11a, mut_11a, mut_11a
        );
        println!(
            "Lane 11B (Asymmetric 2D & Shift-Deformed WZ):       {} Proved independent families (10 dual-verifier certs) | {}/{} mutations rejected",
            cnt_11b, mut_11b, mut_11b
        );
        println!(
            "Lane 11C (Higher-Order & Non-Unit Binomial L0):     {} Proved independent families | {}/{} mutations rejected",
            cnt_11c, mut_11c, mut_11c
        );
        println!(
            "TOTAL HEADLINE PROVED FAMILIES: {total_headline} (>= 12 target met) | TOTAL MUTATIONS REJECTED: {total_mutations}/{total_mutations} (100%, 0 accepted)"
        );
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cleared_bm_dilog_and_rate_invariance() -> discover::Result<()> {
        let u = biv(&[&[], &[], &[-1]])?;
        let v = biv(&[&[0, 1], &[0, 2], &[0, 1]])?;
        let (src, src_cert) = build_euler_pcf(rat_i(7), BivPoly::one(), u.clone(), v)?;
        let (tgt, tgt_cert, _) = build_cleared_bauer_muir_matrix_gauge(&src, &src_cert, &u)?;
        let lo_qp = asymptotic_l_in_qp(&src).ok_or("missing src L(p)")?;
        let ln_qp = asymptotic_l_in_qp(&tgt).ok_or("missing tgt L(p)")?;
        assert!(rational_fn_eq(&lo_qp, &ln_qp));
        assert_eq!(
            asymptotic_l_at(&src, &rat_i(8)),
            asymptotic_l_at(&tgt, &rat_i(8))
        );
        let rej = run_matrix_gauge_mutations(&tgt, &tgt_cert, "test_dilog")?;
        assert_eq!(rej, 6);
        Ok(())
    }

    #[test]
    fn test_structural_rejector_no_caller_hints() -> discover::Result<()> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(std::path::Path::parent)
            .ok_or("cannot locate workspace root")?;
        let registry = TrackBRegistry::load_default(root)?;
        let mut rejector = ClassicalReductionRejector::build(&registry)?;
        assert_eq!(rejector.run_selftests()?, 9);

        // Verify exact Stage 6 6A-2 (2, 1) collision is caught structurally without hints.
        let built_6a2 = solve_and_verify_asymmetric_wz("test_6a2", 2, 1, rat(1, 2))?;
        assert!(matches!(
            rejector.screen_wz_cert(
                "Test",
                "Stage6_6A2_collision",
                true,
                &built_6a2.two_index_cert,
                Some(&built_6a2.shift_cert),
            ),
            Err(RejectReason::RegroupingOrShiftDuplicate { .. })
        ));

        // Verify exact s -> -s flip against accepted 11B-1 is caught structurally, while
        // genuine dual-pole 11B-2 (1, 3) passes.
        let b31 = solve_and_verify_asymmetric_wz("11B-1", 3, 1, rat(1, 2))?;
        assert!(
            rejector
                .screen_wz_cert(
                    "Test",
                    "11B-1",
                    false,
                    &b31.two_index_cert,
                    Some(&b31.shift_cert)
                )
                .is_ok()
        );
        let b31_flip = flip_s_wz_cert(&b31.two_index_cert);
        assert!(matches!(
            rejector.screen_wz_cert("Test", "11B-1_flip", false, &b31_flip, None),
            Err(RejectReason::RegroupingOrShiftDuplicate { .. })
        ));
        let b31_dougall = build_dougall_dixon_reduction_wz_cert(&b31.two_index_cert)?;
        assert!(matches!(
            rejector.screen_wz_cert("Test", "Dougall_reduction", false, &b31_dougall, None),
            Err(RejectReason::RegroupingOrShiftDuplicate { .. })
        ));
        let b13 = solve_and_verify_asymmetric_wz("11B-2", 1, 3, rat(1, 2))?;
        assert!(
            rejector
                .screen_wz_cert(
                    "Test",
                    "11B-2",
                    false,
                    &b13.two_index_cert,
                    Some(&b13.shift_cert)
                )
                .is_ok()
        );
        Ok(())
    }

    #[test]
    fn test_asymmetric_wz_3_1_dual_proved() -> discover::Result<()> {
        let built = solve_and_verify_asymmetric_wz("test_3_1", 3, 1, rat(1, 2))?;
        assert_eq!(
            run_two_index_wz_mutations(&built.two_index_cert, "test_3_1")?,
            6
        );
        assert_eq!(run_shift_wz_mutations(&built.shift_cert, "test_3_1")?, 6);
        Ok(())
    }

    #[test]
    fn test_nonunit_binomial_5_2_p3_l0_proved() -> discover::Result<()> {
        let law = solve_and_prove_binomial_law(5, 2, 3, false, PolyLimits::default())?;
        assert_eq!(law.weights, vec![BigInt::from(1), BigInt::from(-42)]);
        assert_eq!(law.l0_steps_verified, 3);
        assert_eq!(run_l0_law_mutations(&law, PolyLimits::default())?, 6);
        Ok(())
    }
}
