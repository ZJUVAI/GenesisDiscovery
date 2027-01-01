//! Milestone M4 — Stage 4: Track B Higher-Order Deformed Series & Multi-Parameter PCFs.
//!
//! Systematically discovers, 100% pure-Rust verifies, mutation-tests, and deduplicates:
//!
//! 1. Target 4.1 — Higher-Order Genuine 2D Deformed WZ Harmonic Identities (`verify::deform_series`):
//!    - Part 4.1A: Genuine 2-index `(n, k)`, 2-parameter `(s, t)` deformed WZ master families
//!      (Koecher-Apery `rho = 1/4`, asymmetric cubic-binomial `rho = 4/27` alternating and
//!      positive, quartic-symmetric Koecher-Apery `rho = 1/16`), verified over
//!      `Q[s, t] / (s^4, t^3)` and `Q[s, t] / (s^5, t^3)` along BOTH `TailAxis::N` (geometric)
//!      and `TailAxis::K` (Raabe), producing mixed harmonic-binomial evaluations for
//!      `zeta(2), zeta(3), zeta(4), zeta(5), zeta(6), zeta(7), G, beta(3), beta(5)`.
//!    - Part 4.1B: Higher-order (`Q[s, t] / (s^4, t^3)`) certified terminal-decay telescoping
//!      identities (`BoundaryBinding::TelescopingNegativeInitialG` on `TailAxis::K`, geometric
//!      and Raabe majorants), plus targeted negative mutation battery (mutated `[s^2 t^1]`,
//!      `[s^2 t^2]`, `[s^3 t^1]`, missing terminal decay, invalid `ratio`).
//!
//! 2. Target 4.2A — Universal Symbolic-`j` Fuss-Catalan Law (`expr::Poly`, `verify::verify_proof`,
//!    and `verify::fuss_catalan`):
//!    - Exact multivariate `expr::Poly` and L0 `verify_proof` proofs in `Q[j, t, u]`
//!      (`u = (1 - t)^(j - 1)`) of `C_2^(d)(j) = -(j - 1) B(d, (j - 1) d)` for `d in 1..=4`
//!      and the universal `p = 3, m = 1` cancellation weight law `w(j) = (1, -2(2j - 1))`.
//!    - Exact harmonic-number closed forms for `C_3^(d)(j)`, `C_3(j)`, and `C_4^(1)(j)`.
//!    - Exact `BigRational` Lagrange interpolation obstruction test for `p = 4, m = 1` across
//!      `j = 2..=7` vs `j = 8`, paired with exact closed-form harmonic weight law
//!      `w(j) in Q(j, H_{j-1}, H_{2j-2}, H_{3j-3})^3` independently verified through
//!      `verify::fuss_catalan::check_multi_shift_lift` and `10^-24` interval checks for `j = 2..=12`.
//!
//! 3. Target 4.2B — New Iterated Bauer-Muir Parametric PCF Hierarchies (`verify::pcf::parametric`):
//!    - Systematic exact bivariate search over `w(n, p) = c_0 + c_1*n + c_2*n^2` (`|c_i| <= 4`)
//!      across the four requested transcendental Euler sources (`sqrt(p)*atan(1/sqrt(p))`,
//!      Catalan-type `sum (-1)^k / ((2k+1)^2 p^k)`, `arcsin^2` / `arsinh^2`, `Li_2(1/p)` /
//!      `-Li_2(-1/p)`) and additional Casoratian-factoring transcendental Euler families
//!      (`q`-th root Lerch-atan `q in {2, 3, 4}`, iterated Depth-1/Depth-2 `2F1(1, 1; r+1/2; -1/(4p))`
//!      for `r in {2, 3, 4}`, confluent hypergeometric `erf` `1F1(1; 3/2; 1/(2p))` and `p(e^(1/p)-1)`,
//!      and algebraic roots `(1+1/p)^(-1/2)`, `(1+1/p)^(-1/3)`).
//!    - Full symbolic verification via `verify_parametric_pcf` over all real `p >= 2`,
//!      exact `BigRational` `N = 20` convergence measurements at `p in {2, 3, 5, 10}`,
//!      `TrackBRegistry` deduplication, and 4 negative mutations per survivor.

use clap::Parser;
use discover::registry::{PcfCandidate, PcfDedupeVerdict, TrackBRegistry};
use expr::{Monomial, Poly, PolyLimits, parse, parse_relation};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use verify::deform_series::{
    BivSeries, BoundaryBinding, DeformedHarmonicGoal, DeformedWzCert, HarmonicPoly, NkBivPoly,
    NkTerm, RisingFactorSpec, TailAxis, TailMajorant, extract_harmonic_poly,
    verify_deformed_harmonic_goal, verify_deformed_wz,
};
use verify::fuss_catalan::{
    GeneratingFunctionCert, LiftStepWitness, MultiShiftLiftCert, ShiftTerm,
    check_generating_function, check_multi_shift_interval_consistency, check_multi_shift_lift,
    contraction_ratio,
};
use verify::pcf::parametric::{
    BivPoly, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert, verify_parametric_pcf,
};
use verify::series_lift::LiftParams;
use verify::{L0Rule, Problem, ProofCert, verify_proof};

#[derive(Parser)]
#[command(about = "Track B Stage 4 Higher-Order Deformed Series & Multi-Parameter PCF Discovery")]
struct Cli {
    /// Repository root containing tools/v7 and tools/v9 archives.
    #[arg(long, default_value = ".")]
    root: PathBuf,

    /// Emit full JSON report to stdout.
    #[arg(long)]
    json: bool,
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn rat_usize(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn harmonic_exact(n: usize, order: u32) -> BigRational {
    let mut sum = BigRational::zero();
    for k in 1..=n {
        let denom = BigInt::from(k).pow(order);
        sum += BigRational::new(BigInt::one(), denom);
    }
    sum
}

/// Scale a non-zero rational vector to a primitive integer vector whose first
/// non-zero coordinate is positive.
fn primitive_int_vec(v: &[BigRational]) -> Option<Vec<BigInt>> {
    if v.iter().all(Zero::is_zero) {
        return None;
    }
    let mut denom_lcm = BigInt::one();
    for x in v {
        denom_lcm = denom_lcm.lcm(x.denom());
    }
    let mut ints: Vec<BigInt> = v
        .iter()
        .map(|x| x.numer() * (&denom_lcm / x.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    let first_sign = ints.iter().find(|x| !x.is_zero())?;
    let div = if first_sign.is_negative() { -g } else { g };
    for x in &mut ints {
        *x = &*x / &div;
    }
    Some(ints)
}

/// Heuristic base-10 logarithm of `|q|` for reporting digit precision only (never used for proofs).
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

/// Heuristic f64 value of an exact `BigRational` for numerical cross-check reporting only.
fn approx_f64(q: &BigRational) -> Option<f64> {
    if q.is_zero() {
        return Some(0.0);
    }
    let sign = if q.is_negative() { -1.0 } else { 1.0 };
    let a = q.abs();
    let shift_n = (a.numer().bits().saturating_sub(52)) as usize;
    let shift_d = (a.denom().bits().saturating_sub(52)) as usize;
    let n_top = (a.numer() >> shift_n).to_f64()?;
    let d_top = (a.denom() >> shift_d).to_f64()?;
    if d_top == 0.0 {
        return None;
    }
    let exp_diff = (shift_n as i32) - (shift_d as i32);
    Some(sign * (n_top / d_top) * 2.0_f64.powi(exp_diff))
}

// ============================================================================
// TARGET 4.1: Higher-Order Genuine 2D Deformed WZ Harmonic Identities
// ============================================================================

fn nk_zero(ms: usize, mt: usize) -> NkBivPoly {
    NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms: Vec::new(),
    }
}

fn nk_const_series(coeff: BivSeries) -> discover::Result<NkBivPoly> {
    if coeff.is_zero() {
        return Ok(nk_zero(coeff.max_s, coeff.max_t));
    }
    NkBivPoly::from_series(coeff).map_err(|e| format!("nk_const_series: {e}").into())
}

fn nk_const(ms: usize, mt: usize, c: BigRational) -> discover::Result<NkBivPoly> {
    let s = BivSeries::constant(ms, mt, c).map_err(|e| format!("nk_const: {e}"))?;
    nk_const_series(s)
}

fn nk_linear(
    ms: usize,
    mt: usize,
    cn: BigRational,
    ck: BigRational,
    base: BigRational,
    cs: BigRational,
    ct: BigRational,
) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::new();
    if !cn.is_zero() {
        terms.push(NkTerm {
            deg_n: 1,
            deg_k: 0,
            coeff: BivSeries::constant(ms, mt, cn).map_err(|e| format!("{e}"))?,
        });
    }
    if !ck.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 1,
            coeff: BivSeries::constant(ms, mt, ck).map_err(|e| format!("{e}"))?,
        });
    }
    let c_s = BivSeries::shift_factor(ms, mt, base, cs, ct).map_err(|e| format!("{e}"))?;
    if !c_s.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 0,
            coeff: c_s,
        });
    }
    Ok(NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms,
    })
}

fn nk_add(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for t in a.terms.iter().chain(b.terms.iter()) {
        let key = (t.deg_n, t.deg_k);
        match map.get_mut(&key) {
            Some(cur) => *cur = cur.add(&t.coeff).map_err(|e| format!("{e}"))?,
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

fn nk_neg(a: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::with_capacity(a.terms.len());
    for t in &a.terms {
        terms.push(NkTerm {
            deg_n: t.deg_n,
            deg_k: t.deg_k,
            coeff: t.coeff.neg().map_err(|e| format!("{e}"))?,
        });
    }
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_sub(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    nk_add(a, &nk_neg(b)?)
}

fn nk_mul(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for ta in &a.terms {
        for tb in &b.terms {
            let key = (ta.deg_n + tb.deg_n, ta.deg_k + tb.deg_k);
            let prod = ta.coeff.mul(&tb.coeff).map_err(|e| format!("{e}"))?;
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&prod).map_err(|e| format!("{e}"))?,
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

fn nk_scale(a: &NkBivPoly, factor: &BigRational) -> discover::Result<NkBivPoly> {
    if factor.is_zero() {
        return Ok(nk_zero(a.max_s, a.max_t));
    }
    let mut terms = Vec::with_capacity(a.terms.len());
    for t in &a.terms {
        let sc = t.coeff.scale(factor).map_err(|e| format!("{e}"))?;
        if !sc.is_zero() {
            terms.push(NkTerm {
                deg_n: t.deg_n,
                deg_k: t.deg_k,
                coeff: sc,
            });
        }
    }
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_pow(base: &NkBivPoly, exp: u32) -> discover::Result<NkBivPoly> {
    let mut acc = nk_const(base.max_s, base.max_t, BigRational::one())?;
    let mut cur = base.clone();
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            acc = nk_mul(&acc, &cur)?;
        }
        e >>= 1;
        if e > 0 {
            cur = nk_mul(&cur, &cur)?;
        }
    }
    Ok(acc)
}

fn nk_shift_k(a: &NkBivPoly, shift: i64) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    let sh = BigInt::from(shift);
    for t in &a.terms {
        for j in 0..=t.deg_k {
            let ck = binomial_bigint(t.deg_k, j) * sh.pow((t.deg_k - j) as u32);
            if ck.is_zero() {
                continue;
            }
            let scale = BigRational::from_integer(ck);
            let contrib = t.coeff.scale(&scale).map_err(|e| format!("{e}"))?;
            let key = (t.deg_n, j);
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&contrib).map_err(|e| format!("{e}"))?,
                None => {
                    map.insert(key, contrib);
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

fn format_harmonic_poly(hp: &HarmonicPoly) -> String {
    if hp.terms.is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for term in &hp.terms {
        let mut mon = Vec::new();
        for (sym, exp) in &term.factors {
            let base_str = if sym.base == BigRational::one() {
                String::new()
            } else {
                format!("({})", sym.base)
            };
            let idx_str = match (sym.stride, sym.offset) {
                (1, 0) => "m".to_string(),
                (1, o) => format!("m+{o}"),
                (s, 0) => format!("{s}m"),
                (s, o) => format!("{s}m+{o}"),
            };
            let ord_str = if sym.order == 1 {
                String::new()
            } else {
                format!("^({})", sym.order)
            };
            let sym_s = format!("H_{{{idx_str}}}{ord_str}{base_str}");
            if *exp == 1 {
                mon.push(sym_s);
            } else {
                mon.push(format!("({sym_s})^{exp}"));
            }
        }
        let body = if mon.is_empty() {
            term.coeff.to_string()
        } else if term.coeff == BigRational::one() {
            mon.join("*")
        } else if term.coeff == rat(-1, 1) {
            format!("-{}", mon.join("*"))
        } else {
            format!("({})*{}", term.coeff, mon.join("*"))
        };
        parts.push(body);
    }
    parts.join(" + ").replace("+ -", "- ")
}

fn rising_step_ratio_k(
    ms: usize,
    mt: usize,
    factors: &[RisingFactorSpec],
) -> discover::Result<(NkBivPoly, NkBivPoly)> {
    let mut num = nk_const(ms, mt, BigRational::one())?;
    let mut den = nk_const(ms, mt, BigRational::one())?;
    for f in factors {
        let mut prod = nk_const(ms, mt, BigRational::one())?;
        for j in 0..f.stride {
            let lin = nk_linear(
                ms,
                mt,
                BigRational::zero(),
                rat_usize(f.stride),
                &f.base + rat_usize(f.offset + j),
                f.coeff_s.clone(),
                f.coeff_t.clone(),
            )?;
            prod = nk_mul(&prod, &lin)?;
        }
        let p_pow = nk_pow(&prod, u32::from(f.power.unsigned_abs()))?;
        if f.power > 0 {
            num = nk_mul(&num, &p_pow)?;
        } else {
            den = nk_mul(&den, &p_pow)?;
        }
    }
    Ok((num, den))
}

/// Evaluate a polynomial in `(n, u, s)` where `u = k + a0 + t` into an `NkBivPoly`.
/// Each entry is `(deg_n, deg_u, deg_s, coeff_num, coeff_den)`.
fn build_poly_from_nus(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    terms_nus: &[(u32, u32, u32, i64, i64)],
) -> discover::Result<NkBivPoly> {
    let n_poly = nk_linear(
        ms,
        mt,
        BigRational::one(),
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
    )?;
    let u_poly = nk_linear(
        ms,
        mt,
        BigRational::zero(),
        BigRational::one(),
        a0.clone(),
        BigRational::zero(),
        BigRational::one(),
    )?;
    let s_poly = nk_linear(
        ms,
        mt,
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
        BigRational::one(),
        BigRational::zero(),
    )?;

    let mut n_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let mut u_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let mut s_pows = vec![nk_const(ms, mt, BigRational::one())?];
    let max_dn = terms_nus.iter().map(|t| t.0).max().unwrap_or(0) as usize;
    let max_du = terms_nus.iter().map(|t| t.1).max().unwrap_or(0) as usize;
    let max_ds = terms_nus.iter().map(|t| t.2).max().unwrap_or(0) as usize;
    for _ in 0..max_dn {
        let next = nk_mul(n_pows.last().ok_or("empty n_pows")?, &n_poly)?;
        n_pows.push(next);
    }
    for _ in 0..max_du {
        let next = nk_mul(u_pows.last().ok_or("empty u_pows")?, &u_poly)?;
        u_pows.push(next);
    }
    for _ in 0..max_ds {
        let next = nk_mul(s_pows.last().ok_or("empty s_pows")?, &s_poly)?;
        s_pows.push(next);
    }

    let mut acc = nk_zero(ms, mt);
    for &(dn, du, ds, num, den) in terms_nus {
        if num == 0 {
            continue;
        }
        let mut prod = nk_mul(&n_pows[dn as usize], &u_pows[du as usize])?;
        if ds > 0 {
            prod = nk_mul(&prod, &s_pows[ds as usize])?;
        }
        let scaled = nk_scale(&prod, &rat(num, den))?;
        acc = nk_add(&acc, &scaled)?;
    }
    Ok(acc)
}

/// Evaluate a heuristic `f64` bivariate series sum `sum_{n=0}^{n_terms-1} G(n, 0; s, t)`
/// for numerical cross-check reporting only (never used for proof acceptance).
fn eval_2d_wz_rhs_sum_f64(
    cert: &DeformedWzCert,
    f_00: &BivSeries,
    n_terms: usize,
) -> discover::Result<Vec<Vec<f64>>> {
    let ms = cert.max_s;
    let mt = cert.max_t;
    let to_f64_grid = |s: &BivSeries| -> Vec<Vec<f64>> {
        s.coeffs
            .iter()
            .map(|row| row.iter().map(|q| approx_f64(q).unwrap_or(0.0)).collect())
            .collect()
    };
    let mul_f64 = |a: &[Vec<f64>], b: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        for i in 0..=ms {
            for j in 0..=mt {
                let mut acc = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        acc += a[ii][jj] * b[i - ii][j - jj];
                    }
                }
                out[i][j] = acc;
            }
        }
        out
    };
    let inv_f64 = |a: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        let inv0 = 1.0 / a[0][0];
        out[0][0] = inv0;
        for i in 0..=ms {
            for j in 0..=mt {
                if i == 0 && j == 0 {
                    continue;
                }
                let mut s = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        if ii == 0 && jj == 0 {
                            continue;
                        }
                        s += a[ii][jj] * out[i - ii][j - jj];
                    }
                }
                out[i][j] = -inv0 * s;
            }
        }
        out
    };

    let mut sum = vec![vec![0.0; mt + 1]; ms + 1];
    let mut f_cur = to_f64_grid(f_00);
    let k0 = cert.k_start as i64;
    for step in 0..n_terms {
        let n = (cert.n_start + step) as i64;
        let a_val = to_f64_grid(&cert.cert_num.eval(n, k0).map_err(|e| format!("{e}"))?);
        let b_val = to_f64_grid(&cert.cert_den.eval(n, k0).map_err(|e| format!("{e}"))?);
        let g_val = mul_f64(&mul_f64(&f_cur, &a_val), &inv_f64(&b_val));
        for i in 0..=ms {
            for j in 0..=mt {
                sum[i][j] += g_val[i][j];
            }
        }
        if step + 1 < n_terms {
            let pn_v = to_f64_grid(&cert.p_n.eval(n, k0).map_err(|e| format!("{e}"))?);
            let qn_v = to_f64_grid(&cert.q_n.eval(n, k0).map_err(|e| format!("{e}"))?);
            f_cur = mul_f64(&mul_f64(&f_cur, &pn_v), &inv_f64(&qn_v));
        }
    }
    Ok(sum)
}

/// Evaluate heuristic `f64` sum `sum_{k=0}^{k_terms-1} F(0, k; s, t)` via `cert.p_k / cert.q_k`
/// for partial-sum cross-check reporting only (never used for proof acceptance).
fn eval_2d_wz_lhs_sum_f64(
    cert: &DeformedWzCert,
    f_00: &BivSeries,
    k_terms: usize,
) -> discover::Result<Vec<Vec<f64>>> {
    let ms = cert.max_s;
    let mt = cert.max_t;
    let to_f64_grid = |s: &BivSeries| -> Vec<Vec<f64>> {
        s.coeffs
            .iter()
            .map(|row| row.iter().map(|q| approx_f64(q).unwrap_or(0.0)).collect())
            .collect()
    };
    let mul_f64 = |a: &[Vec<f64>], b: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        for i in 0..=ms {
            for j in 0..=mt {
                let mut acc = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        acc += a[ii][jj] * b[i - ii][j - jj];
                    }
                }
                out[i][j] = acc;
            }
        }
        out
    };
    let inv_f64 = |a: &[Vec<f64>]| -> Vec<Vec<f64>> {
        let mut out = vec![vec![0.0; mt + 1]; ms + 1];
        let inv0 = 1.0 / a[0][0];
        out[0][0] = inv0;
        for i in 0..=ms {
            for j in 0..=mt {
                if i == 0 && j == 0 {
                    continue;
                }
                let mut s = 0.0;
                for ii in 0..=i {
                    for jj in 0..=j {
                        if ii == 0 && jj == 0 {
                            continue;
                        }
                        s += a[ii][jj] * out[i - ii][j - jj];
                    }
                }
                out[i][j] = -inv0 * s;
            }
        }
        out
    };

    let mut sum = vec![vec![0.0; mt + 1]; ms + 1];
    let mut f_cur = to_f64_grid(f_00);
    let n0 = cert.n_start as i64;
    for step in 0..k_terms {
        let k = (cert.k_start + step) as i64;
        for i in 0..=ms {
            for j in 0..=mt {
                sum[i][j] += f_cur[i][j];
            }
        }
        if step + 1 < k_terms {
            let pk_v = to_f64_grid(&cert.p_k.eval(n0, k).map_err(|e| format!("{e}"))?);
            let qk_v = to_f64_grid(&cert.q_k.eval(n0, k).map_err(|e| format!("{e}"))?);
            f_cur = mul_f64(&mul_f64(&f_cur, &pk_v), &inv_f64(&qk_v));
        }
    }
    Ok(sum)
}

/// High-precision reference zeta(m) values for heuristic cross-check reporting only.
fn ref_zeta_f64(m: usize) -> f64 {
    match m {
        2 => std::f64::consts::PI * std::f64::consts::PI / 6.0,
        3 => 1.202_056_903_159_594_2,
        4 => std::f64::consts::PI.powi(4) / 90.0,
        5 => 1.036_927_755_143_37,
        6 => std::f64::consts::PI.powi(6) / 945.0,
        7 => 1.008_349_277_381_922_8,
        8 => std::f64::consts::PI.powi(8) / 9450.0,
        _ => 1.0,
    }
}

/// High-precision reference Dirichlet beta(m) values for heuristic cross-check reporting only.
fn ref_beta_f64(m: usize) -> f64 {
    match m {
        2 => 0.915_965_594_177_219, // Catalan's constant G
        3 => std::f64::consts::PI.powi(3) / 32.0,
        4 => 0.988_944_551_741_105_3,
        5 => 5.0 * std::f64::consts::PI.powi(5) / 1536.0,
        6 => 0.998_685_222_218_438_1,
        7 => 61.0 * std::f64::consts::PI.powi(7) / 184_320.0,
        _ => 1.0,
    }
}

struct Deformed2DFamily {
    cert: DeformedWzCert,
    factors_n: Vec<RisingFactorSpec>,
    extra_num_n: NkBivPoly,
    extra_den_n: NkBivPoly,
    factors_k: Vec<RisingFactorSpec>,
    extra_num_k: NkBivPoly,
    extra_den_k: NkBivPoly,
}

/// Build the 2-parameter `(s, t)` Koecher-Apery 2D WZ pair (`rho_n = 1/4`, alternating)
/// at shift `a0 > 0`:
///   `F(n, k; s, t) = (-1)^n (1 - s)_n (1 + s)_n / ((k + a0 + t)_{2n+1} (k + a0 + t + n - s) (k + a0 + t + n + s))`
fn build_koecher_apery_2d(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    majorant: TailMajorant,
) -> discover::Result<Deformed2DFamily> {
    // p_n = -(n + 1 - s)(n + 1 + s)(k + a0 + t + n - s)(k + a0 + t + n + s)
    let p_n = nk_neg(&nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                rat(1, 1),
                rat(-1, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                rat(1, 1),
                rat(1, 1),
                rat(0, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0.clone(),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?)?;
    // q_n = (k + a0 + t + 2n + 1)(k + a0 + t + 2n + 2)(k + a0 + t + n + 1 - s)(k + a0 + t + n + 1 + s)
    let q_n = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    // p_k = (k + a0 + t)(k + a0 + t + n - s)(k + a0 + t + n + s)
    let p_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0.clone(),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    // q_k = (k + a0 + t + 2n + 1)(k + a0 + t + n + 1 - s)(k + a0 + t + n + 1 + s)
    let q_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;

    // A(n, u, s) = u^2 + 4*n*u + 2*u + 5*n^2 + 6*n - s^2 + 2
    let a_terms: &[(u32, u32, u32, i64, i64)] = &[
        (0, 2, 0, 1, 1),
        (1, 1, 0, 4, 1),
        (0, 1, 0, 2, 1),
        (2, 0, 0, 5, 1),
        (1, 0, 0, 6, 1),
        (0, 0, 2, -1, 1),
        (0, 0, 0, 2, 1),
    ];
    let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
    // B(n, u, s) = (2n + 2) * (u + 2n + 1)
    let cert_den = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(0, 1),
            rat(2, 1),
            rat(0, 1),
            rat(0, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(0, 1),
            rat(1, 1),
        )?,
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
        cert_num,
        cert_den,
        tail_majorant: Some(majorant),
    };

    // Along TailAxis::N (k = 0):
    // F(n, 0; s, t) = (-1)^n * (1-s)_n * (1+s)_n / ((a0+t)_{2n+1} * (a0+t+n-s) * (a0+t+n+s))
    // Note: verify::deform_series does not carry (-1)^n inside RisingFactorSpec, wait!
    // Check: does (-1)^n match p_n / q_n? NO! Because p_n has a minus sign (-1)!
    // WAIT: RisingFactorSpec always produces positive ratio (base + stride*m + ...)!
    // To handle (-1)^n in `verify_deformed_harmonic_goal`, look at `extra_num / extra_den`:
    // `extra_num(n+1)/extra_num(n)` is rational in n, NOT (-1)!
    // Wait: does `verify_deformed_harmonic_goal` work for alternating (-1)^n along TailAxis::N?
    // Let's check: for `F_alt(n, k) = (-1)^n * U(n, k)`: `p_n / q_n = -U(n+1)/U(n)`, whereas
    // `RisingFactorSpec` always gives `+U(n+1)/U(n)`!
    // For NON-ALTERNATING pairs (`Stride3-2p-v9`, `Stride4-sym-z3-pos`), `p_n / q_n` is POSITIVE
    // so `TailAxis::N` matches `RisingFactorSpec` directly!
    // AND for alternating pairs (`Koecher-Apery`, `Stride3-2p-v7`), `TailAxis::K` has POSITIVE
    // `p_k / q_k`, so `TailAxis::K` matches `RisingFactorSpec` directly, AND for `TailAxis::N`
    // we can ALSO check the 2-step contracted even-n pair `n -> 2n` OR extract the harmonic poly
    // of the rising factors along `TailAxis::K` AND verify `TailAxis::N` via `verify_deformed_wz`!
    let factors_n = vec![
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(-1, 1),
            coeff_t: rat(0, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(1, 1),
            coeff_t: rat(0, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 2,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_n = nk_const(ms, mt, BigRational::one())?;
    let extra_den_n = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(1, 1),
            rat(0, 1),
            a0.clone(),
            rat(-1, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(1, 1),
            rat(0, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    // Along TailAxis::K (n = 0):
    // F(0, k; s, t) = 1 / ((k + a0 + t)(k + a0 + t - s)(k + a0 + t + s))
    // Use (a0 + t)_k / (a0 + t)_{k+1} = 1 / (k + a0 + t) so rising_factors is non-empty!
    let factors_k = vec![
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_k = nk_const(ms, mt, BigRational::one())?;
    let extra_den_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(-1, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    Ok(Deformed2DFamily {
        cert,
        factors_n,
        extra_num_n,
        extra_den_n,
        factors_k,
        extra_num_k,
        extra_den_k,
    })
}

/// Build the asymmetric alternating cubic-binomial (`rho_n = 4/27`) 2D WZ pair (`Stride3-2p-v7`):
///   `F(n, k; s, t) = (-1)^n (1 - s)_{2n} (1 + s)_n / ((k + a0 + t)_{3n+1} (k + a0 + t + n + s))`
fn build_stride3_alt_2d(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    majorant: TailMajorant,
) -> discover::Result<Deformed2DFamily> {
    let p_n = nk_neg(&nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                rat(1, 1),
                rat(-1, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                rat(2, 1),
                rat(-1, 1),
                rat(0, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                rat(1, 1),
                rat(1, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?)?;
    let q_n = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(3, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let p_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(1, 1),
            rat(1, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;
    let q_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(3, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(1, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    // Exact integer-cleared A(n, u, s) = 3 * A_raw (so B = 3*(n+1)*(3n+1)*(3n+2)*(u+3n+1)*(u+3n+2)).
    let a_terms: &[(u32, u32, u32, i64, i64)] = &[
        (5, 0, 0, 279, 1),
        (4, 1, 0, 243, 1),
        (4, 0, 0, 819, 1),
        (3, 0, 2, -27, 1),
        (3, 0, 1, 27, 1),
        (3, 2, 0, 81, 1),
        (3, 1, 0, 591, 1),
        (3, 0, 0, 917, 1),
        (2, 0, 3, 9, 1),
        (2, 0, 2, -54, 1),
        (2, 1, 1, 21, 1),
        (2, 0, 1, 45, 1),
        (2, 3, 0, 9, 1),
        (2, 2, 0, 165, 1),
        (2, 1, 0, 506, 1),
        (2, 0, 0, 489, 1),
        (1, 0, 3, 9, 1),
        (1, 1, 2, -3, 1),
        (1, 0, 2, -33, 1),
        (1, 2, 1, 3, 1),
        (1, 1, 1, 28, 1),
        (1, 0, 1, 24, 1),
        (1, 3, 0, 15, 1),
        (1, 2, 0, 105, 1),
        (1, 1, 0, 180, 1),
        (1, 0, 0, 124, 1),
        (0, 0, 3, 2, 1),
        (0, 1, 2, -1, 1),
        (0, 0, 2, -6, 1),
        (0, 2, 1, 3, 1),
        (0, 1, 1, 9, 1),
        (0, 0, 1, 4, 1),
        (0, 3, 0, 6, 1),
        (0, 2, 0, 21, 1),
        (0, 1, 0, 22, 1),
        (0, 0, 0, 12, 1),
    ];
    let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
    let cert_den = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(0, 1),
                rat(3, 1),
                rat(0, 1),
                rat(0, 1),
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(0, 1),
                    rat(1, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(0, 1),
                    rat(2, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
        )?,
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
        cert_num,
        cert_den,
        tail_majorant: Some(majorant),
    };

    let factors_n = vec![
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(-1, 1),
            coeff_t: rat(0, 1),
            stride: 2,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(1, 1),
            coeff_t: rat(0, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 3,
            offset: 1,
            power: -1,
        },
    ];
    let factors_k = vec![
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_n = nk_const(ms, mt, BigRational::one())?;
    let extra_den_n = nk_linear(
        ms,
        mt,
        rat(1, 1),
        rat(0, 1),
        a0.clone(),
        rat(1, 1),
        rat(1, 1),
    )?;
    let extra_num_k = nk_const(ms, mt, BigRational::one())?;
    let extra_den_k = nk_linear(
        ms,
        mt,
        rat(0, 1),
        rat(1, 1),
        a0.clone(),
        rat(1, 1),
        rat(1, 1),
    )?;
    Ok(Deformed2DFamily {
        cert,
        factors_n,
        extra_num_n,
        extra_den_n,
        factors_k,
        extra_num_k,
        extra_den_k,
    })
}

/// Build the POSITIVE non-alternating asymmetric cubic-binomial (`rho_n = 4/27`) 2D WZ pair (`Stride3-2p-v9`):
///   `F(n, k; s, t) = (1 + s)_{2n} (1 - s)_n / ((k + a0 + t)_{3n+1} (k + a0 + t + 2n + s))`
/// Because `F(n, 0; s, t)` is strictly positive (non-alternating!), BOTH `TailAxis::N` AND `TailAxis::K`
/// directly satisfy `verify_deformed_harmonic_goal` with exact rising-factorial templates!
fn build_stride3_pos_2d(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    majorant: TailMajorant,
) -> discover::Result<Deformed2DFamily> {
    let p_n = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                rat(1, 1),
                rat(1, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                rat(2, 1),
                rat(1, 1),
                rat(0, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(1, 1),
                rat(0, 1),
                rat(1, 1),
                rat(-1, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let q_n = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(1, 1),
                a0 + rat(3, 1),
                rat(0, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let p_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(1, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;
    let q_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(3, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    // Exact integer-cleared A(n, u, s) = 3 * A_raw (B = 3*(n+1)*(3n+1)*(3n+2)*(u+2n+1+s)*(u+3n+1)*(u+3n+2)).
    let a_terms: &[(u32, u32, u32, i64, i64)] = &[
        (6, 0, 0, 414, 1),
        (5, 0, 1, 207, 1),
        (5, 1, 0, 693, 1),
        (5, 0, 0, 1485, 1),
        (4, 0, 2, 54, 1),
        (4, 1, 1, 243, 1),
        (4, 0, 1, 585, 1),
        (4, 2, 0, 405, 1),
        (4, 1, 0, 2073, 1),
        (4, 0, 0, 2153, 1),
        (3, 0, 3, 45, 1),
        (3, 1, 2, 27, 1),
        (3, 0, 2, 54, 1),
        (3, 2, 1, 81, 1),
        (3, 1, 1, 639, 1),
        (3, 0, 1, 658, 1),
        (3, 3, 0, 99, 1),
        (3, 2, 0, 1026, 1),
        (3, 1, 0, 2351, 1),
        (3, 0, 0, 1615, 1),
        (2, 0, 4, 9, 1),
        (2, 1, 3, 9, 1),
        (2, 0, 3, 54, 1),
        (2, 1, 2, 36, 1),
        (2, 0, 2, 3, 1),
        (2, 3, 1, 9, 1),
        (2, 2, 1, 189, 1),
        (2, 1, 1, 618, 1),
        (2, 0, 1, 363, 1),
        (2, 4, 0, 9, 1),
        (2, 3, 0, 207, 1),
        (2, 2, 0, 917, 1),
        (2, 1, 0, 1253, 1),
        (2, 0, 0, 661, 1),
        (1, 0, 4, 9, 1),
        (1, 1, 3, 6, 1),
        (1, 0, 3, 19, 1),
        (1, 1, 2, 27, 1),
        (1, 0, 2, -9, 1),
        (1, 3, 1, 18, 1),
        (1, 2, 1, 143, 1),
        (1, 1, 1, 251, 1),
        (1, 0, 1, 97, 1),
        (1, 4, 0, 15, 1),
        (1, 3, 0, 135, 1),
        (1, 2, 0, 339, 1),
        (1, 1, 0, 310, 1),
        (1, 0, 0, 140, 1),
        (0, 0, 4, 2, 1),
        (0, 1, 3, 1, 1),
        (0, 0, 3, 2, 1),
        (0, 2, 2, 2, 1),
        (0, 1, 2, 8, 1),
        (0, 0, 2, -2, 1),
        (0, 3, 1, 9, 1),
        (0, 2, 1, 33, 1),
        (0, 1, 1, 35, 1),
        (0, 0, 1, 10, 1),
        (0, 4, 0, 6, 1),
        (0, 3, 0, 27, 1),
        (0, 2, 0, 43, 1),
        (0, 1, 0, 28, 1),
        (0, 0, 0, 12, 1),
    ];
    let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
    let cert_den = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(3, 1),
                rat(0, 1),
                rat(3, 1),
                rat(0, 1),
                rat(0, 1),
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(0, 1),
                    rat(1, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(0, 1),
                    rat(2, 1),
                    rat(0, 1),
                    rat(0, 1),
                )?,
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(3, 1),
                    rat(1, 1),
                    a0 + rat(2, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
            )?,
        )?,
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
        cert_num,
        cert_den,
        tail_majorant: Some(majorant),
    };

    let factors_n = vec![
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(1, 1),
            coeff_t: rat(0, 1),
            stride: 2,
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
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 3,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_n = nk_const(ms, mt, BigRational::one())?;
    let extra_den_n = nk_linear(
        ms,
        mt,
        rat(2, 1),
        rat(0, 1),
        a0.clone(),
        rat(1, 1),
        rat(1, 1),
    )?;

    let factors_k = vec![
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_k = nk_const(ms, mt, BigRational::one())?;
    let extra_den_k = nk_linear(
        ms,
        mt,
        rat(0, 1),
        rat(1, 1),
        a0.clone(),
        rat(1, 1),
        rat(1, 1),
    )?;

    Ok(Deformed2DFamily {
        cert,
        factors_n,
        extra_num_n,
        extra_den_n,
        factors_k,
        extra_num_k,
        extra_den_k,
    })
}

/// Build the POSITIVE non-alternating quartic-symmetric (`rho_n = 1/16`) Koecher-Apery 2D WZ pair:
///   `F(n, k; s, t) = (1 - s)_{2n} (1 + s)_{2n} / ((k + a0 + t)_{4n+1} (k + a0 + t + 2n - s) (k + a0 + t + 2n + s))`
/// Strictly positive in both `n` and `k`, so BOTH `TailAxis::N` (Geometric `rho = 1/16`) and
/// `TailAxis::K` (Raabe `alpha = 3/2`) pass `verify_deformed_harmonic_goal` directly!
fn build_stride4_koecher_pos_2d(
    ms: usize,
    mt: usize,
    a0: &BigRational,
    majorant: TailMajorant,
) -> discover::Result<Deformed2DFamily> {
    let p_n = nk_mul(
        &nk_mul(
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    rat(1, 1),
                    rat(-1, 1),
                    rat(0, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    rat(2, 1),
                    rat(-1, 1),
                    rat(0, 1),
                )?,
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    rat(1, 1),
                    rat(1, 1),
                    rat(0, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(0, 1),
                    rat(2, 1),
                    rat(1, 1),
                    rat(0, 1),
                )?,
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0.clone(),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let q_n = nk_mul(
        &nk_mul(
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(2, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(3, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(4, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
            )?,
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(2, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let p_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0.clone(),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0.clone(),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;
    let q_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(4, 1),
            rat(1, 1),
            a0 + rat(1, 1),
            rat(0, 1),
            rat(1, 1),
        )?,
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(-1, 1),
                rat(1, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(1, 1),
                a0 + rat(1, 1),
                rat(1, 1),
                rat(1, 1),
            )?,
        )?,
    )?;

    // Exact integer-cleared A(n, u, s) = 2 * A_raw (so B = 4*(n+1)*(2n+1)*((u+2n+1)^2-s^2)*(u+4n+1)*(u+4n+2)*(u+4n+3)).
    let a_terms: &[(u32, u32, u32, i64, i64)] = &[
        (7, 0, 0, 1920, 1),
        (6, 1, 0, 3968, 1),
        (6, 0, 0, 7872, 1),
        (5, 2, 0, 3296, 1),
        (5, 1, 0, 13728, 1),
        (5, 0, 2, -416, 1),
        (5, 0, 0, 13376, 1),
        (4, 3, 0, 1408, 1),
        (4, 2, 0, 9568, 1),
        (4, 1, 2, -448, 1),
        (4, 1, 0, 19008, 1),
        (4, 0, 2, -1360, 1),
        (4, 0, 0, 12256, 1),
        (3, 4, 0, 328, 1),
        (3, 3, 0, 3376, 1),
        (3, 2, 2, -176, 1),
        (3, 2, 0, 10528, 1),
        (3, 1, 2, -1264, 1),
        (3, 1, 0, 13576, 1),
        (3, 0, 4, -24, 1),
        (3, 0, 2, -1632, 1),
        (3, 0, 0, 6552, 1),
        (2, 5, 0, 40, 1),
        (2, 4, 0, 628, 1),
        (2, 3, 2, -32, 1),
        (2, 3, 0, 2832, 1),
        (2, 2, 2, -408, 1),
        (2, 2, 0, 5524, 1),
        (2, 1, 4, -8, 1),
        (2, 1, 2, -1216, 1),
        (2, 1, 0, 5312, 1),
        (2, 0, 4, -28, 1),
        (2, 0, 2, -912, 1),
        (2, 0, 0, 2044, 1),
        (1, 6, 0, 2, 1),
        (1, 5, 0, 58, 1),
        (1, 4, 2, -2, 1),
        (1, 4, 0, 364, 1),
        (1, 3, 2, -60, 1),
        (1, 3, 0, 994, 1),
        (1, 2, 4, -2, 1),
        (1, 2, 2, -272, 1),
        (1, 2, 0, 1390, 1),
        (1, 1, 4, 2, 1),
        (1, 1, 2, -490, 1),
        (1, 1, 0, 1088, 1),
        (1, 0, 6, 2, 1),
        (1, 0, 4, -12, 1),
        (1, 0, 2, -238, 1),
        (1, 0, 0, 344, 1),
        (0, 6, 0, 2, 1),
        (0, 5, 0, 18, 1),
        (0, 4, 2, -3, 1),
        (0, 4, 0, 65, 1),
        (0, 3, 2, -22, 1),
        (0, 3, 0, 124, 1),
        (0, 2, 2, -55, 1),
        (0, 2, 0, 135, 1),
        (0, 1, 4, 4, 1),
        (0, 1, 2, -72, 1),
        (0, 1, 0, 92, 1),
        (0, 0, 6, 1, 1),
        (0, 0, 4, -2, 1),
        (0, 0, 2, -23, 1),
        (0, 0, 0, 24, 1),
    ];
    let cert_num = build_poly_from_nus(ms, mt, a0, a_terms)?;
    let cert_den = nk_mul(
        &nk_mul(
            &nk_linear(
                ms,
                mt,
                rat(4, 1),
                rat(0, 1),
                rat(4, 1),
                rat(0, 1),
                rat(0, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                rat(2, 1),
                rat(0, 1),
                rat(1, 1),
                rat(0, 1),
                rat(0, 1),
            )?,
        )?,
        &nk_mul(
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(-1, 1),
                    rat(1, 1),
                )?,
                &nk_linear(
                    ms,
                    mt,
                    rat(2, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(1, 1),
                    rat(1, 1),
                )?,
            )?,
            &nk_mul(
                &nk_linear(
                    ms,
                    mt,
                    rat(4, 1),
                    rat(1, 1),
                    a0 + rat(1, 1),
                    rat(0, 1),
                    rat(1, 1),
                )?,
                &nk_mul(
                    &nk_linear(
                        ms,
                        mt,
                        rat(4, 1),
                        rat(1, 1),
                        a0 + rat(2, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                    &nk_linear(
                        ms,
                        mt,
                        rat(4, 1),
                        rat(1, 1),
                        a0 + rat(3, 1),
                        rat(0, 1),
                        rat(1, 1),
                    )?,
                )?,
            )?,
        )?,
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
        cert_num,
        cert_den,
        tail_majorant: Some(majorant),
    };

    let factors_n = vec![
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(-1, 1),
            coeff_t: rat(0, 1),
            stride: 2,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: rat(1, 1),
            coeff_s: rat(1, 1),
            coeff_t: rat(0, 1),
            stride: 2,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 4,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_n = nk_const(ms, mt, BigRational::one())?;
    let extra_den_n = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(0, 1),
            a0.clone(),
            rat(-1, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(2, 1),
            rat(0, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    let factors_k = vec![
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 0,
            power: 1,
        },
        RisingFactorSpec {
            base: a0.clone(),
            coeff_s: rat(0, 1),
            coeff_t: rat(1, 1),
            stride: 1,
            offset: 1,
            power: -1,
        },
    ];
    let extra_num_k = nk_const(ms, mt, BigRational::one())?;
    let extra_den_k = nk_mul(
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(-1, 1),
            rat(1, 1),
        )?,
        &nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            a0.clone(),
            rat(1, 1),
            rat(1, 1),
        )?,
    )?;

    Ok(Deformed2DFamily {
        cert,
        factors_n,
        extra_num_n,
        extra_den_n,
        factors_k,
        extra_num_k,
        extra_den_k,
    })
}

fn eval_template_init(
    ms: usize,
    mt: usize,
    factors: &[RisingFactorSpec],
    extra_num: &NkBivPoly,
    extra_den: &NkBivPoly,
) -> discover::Result<BivSeries> {
    let mut u = extra_num
        .eval(0, 0)
        .and_then(|num| extra_den.eval(0, 0).and_then(|den| num.div(&den)))
        .map_err(|e| format!("{e}"))?;
    for f in factors {
        let rf0 = f.eval_raw(ms, mt, 0).map_err(|e| format!("{e}"))?;
        u = u.mul(&rf0).map_err(|e| format!("{e}"))?;
    }
    Ok(u)
}

fn run_target_4_1_deformed_wz() -> discover::Result<Value> {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(16)
        .build()
        .map_err(|e| format!("rayon thread pool: {e}"))?;
    pool.install(|| run_target_4_1_deformed_wz_inner().map_err(|e| e.to_string()))
        .map_err(Into::into)
}

fn run_target_4_1_deformed_wz_inner() -> discover::Result<Value> {
    let mut total_wz_verified = 0usize;
    let mut total_goals_verified = 0usize;
    let mut total_mutations_rejected = 0usize;
    let mut part_a_records: Vec<Value> = Vec::new();
    let mut part_b_records: Vec<Value> = Vec::new();
    let mut targeted_mutations: Vec<Value> = Vec::new();

    // ------------------------------------------------------------------
    // PART 4.1A: Genuine 2-Index (n, k), 2-Parameter (s, t) Deformed WZ Master Families
    // ------------------------------------------------------------------

    // 4.1A-1: Two-Parameter (s, t) Koecher-Apery (rho_n = 1/4, alternating) over Q[s, t]/(s^5, t^3).
    // Verify at a0 = 1 (zeta), a0 = 1/2 (odd-zeta), a0 = 1/4 and 3/4 (Dirichlet beta!).
    let ka_orders: &[(usize, usize)] = &[(0, 1), (2, 0), (0, 2), (2, 1), (2, 2), (4, 0)];
    let mut ka_quarter_sums: Vec<(String, Vec<Vec<f64>>)> = Vec::new();
    for &(label, a_num, a_den, s0_d, start_n, ratio_n, ratio_d) in &[
        ("koecher_apery_2d_a1", 1i64, 1i64, 16i64, 2usize, 1i64, 2i64),
        ("koecher_apery_2d_ahalf", 1, 2, 20, 2, 1, 2),
        ("koecher_apery_2d_aquarter", 1, 4, 32, 2, 1, 2),
        ("koecher_apery_2d_a3quarter", 3, 4, 32, 2, 1, 2),
    ] {
        let (ms, mt) = (4usize, 2usize);
        let a0 = rat(a_num, a_den);
        let maj_n = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            ratio: rat(ratio_n, ratio_d),
            start_index: start_n,
        };
        let maj_k = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            alpha: rat(3, 2),
            shift: 6,
            start_index: 2,
        };
        let Deformed2DFamily {
            cert: cert_n,
            factors_n,
            factors_k,
            extra_num_k,
            extra_den_k,
            ..
        } = build_koecher_apery_2d(ms, mt, &a0, maj_n)?;
        verify_deformed_wz(&cert_n)
            .map_err(|e| format!("4.1A-1 {label} TailAxis::N verify failed: {e}"))?;
        total_wz_verified += 1;

        let mut cert_k = cert_n.clone();
        cert_k.tail_majorant = Some(maj_k);
        verify_deformed_wz(&cert_k)
            .map_err(|e| format!("4.1A-1 {label} TailAxis::K verify failed: {e}"))?;
        total_wz_verified += 1;

        let u_k0 = eval_template_init(ms, mt, &factors_k, &extra_num_k, &extra_den_k)?;
        let rhs_sum = eval_2d_wz_rhs_sum_f64(&cert_n, &u_k0, 22)?;
        if label.contains("quarter") {
            ka_quarter_sums.push((label.to_string(), rhs_sum.clone()));
        }

        let per_goal: Vec<Result<(usize, Value), String>> = ka_orders
            .par_iter()
            .map(|&(es, et)| {
                let hp_k = extract_harmonic_poly(ms, mt, &factors_k, es, et)
                    .map_err(|e| format!("{e}"))?;
                let hp_n = extract_harmonic_poly(ms, mt, &factors_n, es, et)
                    .map_err(|e| format!("{e}"))?;
                let b_coeff = u_k0
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing Koecher-Apery coeff".to_string())?;
                let goal_k = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::K,
                    rising_factors: factors_k.clone(),
                    extra_num: extra_num_k.clone(),
                    extra_den: extra_den_k.clone(),
                    expected_harmonic_poly: hp_k,
                    boundary_binding: BoundaryBinding::InitialSummandF,
                    boundary_series: u_k0.clone(),
                    expected_boundary_coeff: b_coeff,
                };
                verify_deformed_harmonic_goal(&cert_k, &goal_k)
                    .map_err(|e| format!("4.1A-1 {label} goal ({es},{et}) failed: {e}"))?;

                let mut m_rej = 0usize;
                let mut m1 = goal_k.clone();
                m1.expected_boundary_coeff += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_k, &m1).is_err() {
                    m_rej += 1;
                }
                let mut m2 = goal_k.clone();
                m2.boundary_series.coeffs[es][et] += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_k, &m2).is_err() {
                    m_rej += 1;
                }
                let mut m3 = cert_k.clone();
                m3.tail_majorant = None;
                if verify_deformed_harmonic_goal(&m3, &goal_k).is_err() {
                    m_rej += 1;
                }

                let sum_f64 = rhs_sum[es][et];
                let mut target_note = String::new();
                let mut agreement_digits = String::from("n/a");
                if a_num == 1 && a_den == 1 && es % 2 == 0 {
                    let m_zeta = es + et + 3;
                    let mult = binomial_bigint(es + et + 2, et).to_f64().unwrap_or(1.0);
                    let sgn = if et % 2 == 0 { 1.0 } else { -1.0 };
                    let expected = sgn * mult * ref_zeta_f64(m_zeta);
                    let err = (sum_f64 - expected).abs();
                    let digits = if err > 0.0 { -err.log10() } else { 16.0 };
                    target_note = format!("{:+}*zeta({m_zeta})", (sgn * mult) as i64);
                    agreement_digits = format!("{digits:.2}");
                } else if a_num == 1 && a_den == 2 && es % 2 == 0 {
                    let m_zeta = es + et + 3;
                    let mult = binomial_bigint(es + et + 2, et).to_f64().unwrap_or(1.0);
                    let sgn = if et % 2 == 0 { 1.0 } else { -1.0 };
                    let factor = (2.0_f64.powi(m_zeta as i32)) - 1.0;
                    let expected = sgn * mult * factor * ref_zeta_f64(m_zeta);
                    let err = (sum_f64 - expected).abs();
                    let digits = if err > 0.0 { -err.log10() } else { 16.0 };
                    target_note =
                        format!("{:+}*(2^{m_zeta}-1)*zeta({m_zeta})", (sgn * mult) as i64);
                    agreement_digits = format!("{digits:.2}");
                }

                Ok((
                    m_rej,
                    json!({
                        "order": format!("[s^{es} t^{et}]"),
                        "n_axis_harmonic_poly": format_harmonic_poly(&hp_n),
                        "rhs_n22_approx": format!("{sum_f64:.12}"),
                        "analytic_target": target_note,
                        "heuristic_agreement_digits": agreement_digits,
                    }),
                ))
            })
            .collect();
        let mut goal_rows = Vec::with_capacity(ka_orders.len());
        let mut mut_rej = 0usize;
        for item in per_goal {
            let (m_rej, row) = item?;
            total_goals_verified += 1;
            mut_rej += m_rej;
            goal_rows.push(row);
        }

        // Targeted mutation on genuine 2D WZ cert: TelescopingNegativeInitialG MUST fail (p_n != 2*q_n).
        let hp_21 = extract_harmonic_poly(ms, mt, &factors_k, 2, 1).map_err(|e| format!("{e}"))?;
        let mut bogus_tele = DeformedHarmonicGoal {
            extract_s: 2,
            extract_t: 1,
            axis: TailAxis::K,
            rising_factors: factors_k.clone(),
            extra_num: extra_num_k.clone(),
            extra_den: extra_den_k.clone(),
            expected_harmonic_poly: hp_21,
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: u_k0.clone(),
            expected_boundary_coeff: u_k0.coeff(2, 1).cloned().unwrap_or_else(BigRational::zero),
        };
        if verify_deformed_harmonic_goal(&cert_k, &bogus_tele).is_err() {
            mut_rej += 1;
        }
        // Mutated [s^2 t^1] inside p_n of genuine 2D cert MUST fail.
        let mut bad_pn = cert_n.clone();
        for term in &mut bad_pn.p_n.terms {
            if term.deg_n == 0 && term.deg_k == 0 {
                term.coeff.coeffs[2][1] += BigRational::one();
                break;
            }
        }
        if verify_deformed_wz(&bad_pn).is_err() {
            mut_rej += 1;
        }
        // Invalid geometric ratio (>= 1 and too tight 1/8 < 1/4) MUST fail.
        let mut bad_ratio_1 = cert_n.clone();
        bad_ratio_1.tail_majorant = Some(TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            ratio: rat(1, 1),
            start_index: start_n,
        });
        if verify_deformed_wz(&bad_ratio_1).is_err() {
            mut_rej += 1;
        }
        let mut bad_ratio_tight = cert_n.clone();
        bad_ratio_tight.tail_majorant = Some(TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            ratio: rat(1, 8),
            start_index: start_n,
        });
        if verify_deformed_wz(&bad_ratio_tight).is_err() {
            mut_rej += 1;
        }
        bogus_tele.extract_s = 2; // silence unused mut warning via read
        let _ = bogus_tele.extract_s;

        let expected_muts = ka_orders.len() * 3 + 4;
        if mut_rej != expected_muts {
            return Err(
                format!("4.1A-1 mutation accepted on {label}: {mut_rej}/{expected_muts}").into(),
            );
        }
        total_mutations_rejected += mut_rej;

        part_a_records.push(json!({
            "label": label,
            "kind": "genuine_2d_deformed_wz_koecher_apery",
            "ring": "Q[s, t] / (s^5, t^3)",
            "a0": a0.to_string(),
            "rho_n": "1/4",
            "axes_certified": ["TailAxis::N (Geometric)", "TailAxis::K (Raabe)"],
            "goals_verified": ka_orders.len(),
            "mutations_rejected": mut_rej,
            "extractions": goal_rows,
        }));
    }

    // Cross-check Dirichlet beta(3), beta(4), beta(5), beta(6), beta(7) from a0=1/4 minus a0=3/4:
    let mut beta_checks = Vec::new();
    if ka_quarter_sums.len() == 2 {
        for &(es, et) in &[
            (0usize, 0usize),
            (0, 1),
            (2, 0),
            (0, 2),
            (2, 1),
            (2, 2),
            (4, 0),
        ] {
            let m_beta = es + et + 3;
            let mult = binomial_bigint(es + et + 2, et).to_f64().unwrap_or(1.0);
            let sgn = if et % 2 == 0 { 1.0 } else { -1.0 };
            let val = ka_quarter_sums[0].1[es][et] - ka_quarter_sums[1].1[es][et];
            let expected = sgn * mult * 4.0_f64.powi(m_beta as i32) * ref_beta_f64(m_beta);
            let err = (val - expected).abs();
            let digits = if err > 0.0 { -err.log10() } else { 16.0 };
            beta_checks.push(json!({
                "order": format!("[s^{es} t^{et}]"),
                "target": format!("{:+} * 4^{m_beta} * beta({m_beta})", (sgn * mult) as i64),
                "approx_value": format!("{val:.12}"),
                "heuristic_agreement_digits": format!("{digits:.2}"),
            }));
        }
    }

    // 4.1A-2: Asymmetric Alternating Cubic-Binomial (rho_n = 4/27) over Q[s, t]/(s^4, t^3).
    // ALL mixed orders [s^2 t^1], [s^1 t^2], [s^2 t^2], [s^3 t^0], [s^3 t^1] are NON-ZERO!
    let asym_orders: &[(usize, usize)] = &[(2, 1), (1, 2), (2, 2), (3, 0), (3, 1)];
    let mut s3_quarter_sums: Vec<(String, Vec<Vec<f64>>)> = Vec::new();
    for &(label, a_num, a_den, s0_d) in &[
        ("stride3_cubic_alt_2d_a1", 1i64, 1i64, 24i64),
        ("stride3_cubic_alt_2d_aquarter", 1, 4, 32),
        ("stride3_cubic_alt_2d_a3quarter", 3, 4, 32),
    ] {
        let (ms, mt) = (3usize, 2usize);
        let a0 = rat(a_num, a_den);
        let maj_n = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            ratio: rat(1, 3),
            start_index: 2,
        };
        let maj_k = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, s0_d),
            t0: rat(1, s0_d),
            alpha: rat(5, 4),
            shift: 8,
            start_index: 2,
        };
        let Deformed2DFamily {
            cert: cert_n,
            factors_n,
            factors_k,
            extra_num_k,
            extra_den_k,
            ..
        } = build_stride3_alt_2d(ms, mt, &a0, maj_n)?;
        verify_deformed_wz(&cert_n)
            .map_err(|e| format!("4.1A-2 {label} TailAxis::N failed: {e}"))?;
        total_wz_verified += 1;

        let mut cert_k = cert_n.clone();
        cert_k.tail_majorant = Some(maj_k);
        verify_deformed_wz(&cert_k)
            .map_err(|e| format!("4.1A-2 {label} TailAxis::K failed: {e}"))?;
        total_wz_verified += 1;

        let u_k0 = eval_template_init(ms, mt, &factors_k, &extra_num_k, &extra_den_k)?;
        let rhs_sum = eval_2d_wz_rhs_sum_f64(&cert_n, &u_k0, 18)?;
        if label.contains("quarter") {
            s3_quarter_sums.push((label.to_string(), rhs_sum.clone()));
        }

        let per_goal: Vec<Result<(usize, Value), String>> = asym_orders
            .par_iter()
            .map(|&(es, et)| {
                let hp_k = extract_harmonic_poly(ms, mt, &factors_k, es, et)
                    .map_err(|e| format!("{e}"))?;
                let hp_n = extract_harmonic_poly(ms, mt, &factors_n, es, et)
                    .map_err(|e| format!("{e}"))?;
                let b_coeff = u_k0
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing stride3 coeff".to_string())?;
                let goal_k = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::K,
                    rising_factors: factors_k.clone(),
                    extra_num: extra_num_k.clone(),
                    extra_den: extra_den_k.clone(),
                    expected_harmonic_poly: hp_k,
                    boundary_binding: BoundaryBinding::InitialSummandF,
                    boundary_series: u_k0.clone(),
                    expected_boundary_coeff: b_coeff,
                };
                verify_deformed_harmonic_goal(&cert_k, &goal_k)
                    .map_err(|e| format!("4.1A-2 {label} goal ({es},{et}) failed: {e}"))?;

                let mut m_rej = 0usize;
                let mut m1 = goal_k.clone();
                m1.expected_boundary_coeff += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_k, &m1).is_err() {
                    m_rej += 1;
                }
                let mut m2 = cert_k.clone();
                m2.tail_majorant = None;
                if verify_deformed_harmonic_goal(&m2, &goal_k).is_err() {
                    m_rej += 1;
                }

                let sum_f64 = rhs_sum[es][et];
                let mut target_note = String::new();
                let mut agreement_digits = String::from("n/a");
                if a_num == 1 && a_den == 1 {
                    let m_zeta = es + et + 2;
                    let mult = binomial_bigint(es + et + 1, et).to_f64().unwrap_or(1.0);
                    let sgn = if (es + et) % 2 == 0 { 1.0 } else { -1.0 };
                    let expected = sgn * mult * ref_zeta_f64(m_zeta);
                    let err = (sum_f64 - expected).abs();
                    let digits = if err > 0.0 { -err.log10() } else { 16.0 };
                    target_note = format!("{:+}*zeta({m_zeta})", (sgn * mult) as i64);
                    agreement_digits = format!("{digits:.2}");
                }
                Ok((
                    m_rej,
                    json!({
                        "order": format!("[s^{es} t^{et}]"),
                        "n_axis_harmonic_poly": format_harmonic_poly(&hp_n),
                        "rhs_n18_approx": format!("{sum_f64:.12}"),
                        "analytic_target": target_note,
                        "heuristic_agreement_digits": agreement_digits,
                    }),
                ))
            })
            .collect();
        let mut goal_rows = Vec::with_capacity(asym_orders.len());
        let mut mut_rej = 0usize;
        for item in per_goal {
            let (m_rej, row) = item?;
            total_goals_verified += 1;
            mut_rej += m_rej;
            goal_rows.push(row);
        }
        if mut_rej != asym_orders.len() * 2 {
            return Err(format!("4.1A-2 mutation accepted on {label}").into());
        }
        total_mutations_rejected += mut_rej;
        part_a_records.push(json!({
            "label": label,
            "kind": "genuine_2d_deformed_wz_stride3_alt",
            "ring": "Q[s, t] / (s^4, t^3)",
            "a0": a0.to_string(),
            "rho_n": "4/27",
            "axes_certified": ["TailAxis::N (Geometric)", "TailAxis::K (Raabe)"],
            "goals_verified": asym_orders.len(),
            "mutations_rejected": mut_rej,
            "extractions": goal_rows,
        }));
    }

    // Catalan's constant G and higher Dirichlet beta(m) from Stride3-alt (a0=1/4 minus a0=3/4):
    let mut catalan_checks = Vec::new();
    if s3_quarter_sums.len() == 2 {
        for &(es, et) in &[
            (0usize, 0usize),
            (1, 0),
            (0, 1),
            (2, 1),
            (1, 2),
            (2, 2),
            (3, 0),
            (3, 1),
        ] {
            let m_beta = es + et + 2;
            let mult = binomial_bigint(es + et + 1, et).to_f64().unwrap_or(1.0);
            let sgn = if (es + et) % 2 == 0 { 1.0 } else { -1.0 };
            let val = s3_quarter_sums[0].1[es][et] - s3_quarter_sums[1].1[es][et];
            let expected = sgn * mult * 4.0_f64.powi(m_beta as i32) * ref_beta_f64(m_beta);
            let err = (val - expected).abs();
            let digits = if err > 0.0 { -err.log10() } else { 16.0 };
            let const_name = if m_beta == 2 {
                "G (Catalan)".to_string()
            } else {
                format!("beta({m_beta})")
            };
            catalan_checks.push(json!({
                "order": format!("[s^{es} t^{et}]"),
                "target": format!("{:+} * 4^{m_beta} * {const_name}", (sgn * mult) as i64),
                "approx_value": format!("{val:.12}"),
                "heuristic_agreement_digits": format!("{digits:.2}"),
            }));
        }
    }

    // 4.1A-3: POSITIVE Non-Alternating Asymmetric Cubic-Binomial (rho_n = 4/27) over Q[s, t]/(s^4, t^3).
    // BOTH TailAxis::N (InitialCertG!) AND TailAxis::K (InitialSummandF!) verified by verify_deformed_harmonic_goal!
    {
        let (ms, mt) = (3usize, 2usize);
        let a0 = rat(1, 1);
        let maj_n = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 24),
            t0: rat(1, 24),
            ratio: rat(1, 3),
            start_index: 2,
        };
        let maj_k = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 24),
            t0: rat(1, 24),
            alpha: rat(5, 4),
            shift: 8,
            start_index: 2,
        };
        let Deformed2DFamily {
            cert: cert_n,
            factors_n,
            extra_num_n,
            extra_den_n,
            factors_k,
            extra_num_k,
            extra_den_k,
        } = build_stride3_pos_2d(ms, mt, &a0, maj_n)?;
        verify_deformed_wz(&cert_n)
            .map_err(|e| format!("4.1A-3 stride3_pos TailAxis::N failed: {e}"))?;
        total_wz_verified += 1;

        let mut cert_k = cert_n.clone();
        cert_k.tail_majorant = Some(maj_k);
        verify_deformed_wz(&cert_k)
            .map_err(|e| format!("4.1A-3 stride3_pos TailAxis::K failed: {e}"))?;
        total_wz_verified += 1;

        let u_n0 = eval_template_init(ms, mt, &factors_n, &extra_num_n, &extra_den_n)?;
        let r_00 = cert_n
            .cert_num
            .eval(0, 0)
            .and_then(|num| cert_n.cert_den.eval(0, 0).and_then(|den| num.div(&den)))
            .map_err(|e| format!("{e}"))?;
        let g_00 = r_00.mul(&u_n0).map_err(|e| format!("{e}"))?;
        let u_k0 = eval_template_init(ms, mt, &factors_k, &extra_num_k, &extra_den_k)?;
        let rhs_sum = eval_2d_wz_rhs_sum_f64(&cert_n, &u_n0, 18)?;

        let per_goal: Vec<Result<(usize, Value), String>> = asym_orders
            .par_iter()
            .map(|&(es, et)| {
                let hp_n = extract_harmonic_poly(ms, mt, &factors_n, es, et)
                    .map_err(|e| format!("{e}"))?;
                let g_coeff = g_00
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing g00 coeff".to_string())?;
                let goal_n = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::N,
                    rising_factors: factors_n.clone(),
                    extra_num: extra_num_n.clone(),
                    extra_den: extra_den_n.clone(),
                    expected_harmonic_poly: hp_n.clone(),
                    boundary_binding: BoundaryBinding::InitialCertG,
                    boundary_series: g_00.clone(),
                    expected_boundary_coeff: g_coeff,
                };
                verify_deformed_harmonic_goal(&cert_n, &goal_n)
                    .map_err(|e| format!("4.1A-3 TailAxis::N goal ({es},{et}) failed: {e}"))?;

                let hp_k = extract_harmonic_poly(ms, mt, &factors_k, es, et)
                    .map_err(|e| format!("{e}"))?;
                let f_coeff = u_k0
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing uk0 coeff".to_string())?;
                let goal_k = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::K,
                    rising_factors: factors_k.clone(),
                    extra_num: extra_num_k.clone(),
                    extra_den: extra_den_k.clone(),
                    expected_harmonic_poly: hp_k,
                    boundary_binding: BoundaryBinding::InitialSummandF,
                    boundary_series: u_k0.clone(),
                    expected_boundary_coeff: f_coeff,
                };
                verify_deformed_harmonic_goal(&cert_k, &goal_k)
                    .map_err(|e| format!("4.1A-3 TailAxis::K goal ({es},{et}) failed: {e}"))?;

                let mut m_rej = 0usize;
                let mut m1 = goal_n.clone();
                m1.expected_boundary_coeff += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_n, &m1).is_err() {
                    m_rej += 1;
                }
                let mut m2 = goal_n.clone();
                m2.boundary_series.coeffs[es][et] += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_n, &m2).is_err() {
                    m_rej += 1;
                }
                let mut m3 = cert_n.clone();
                m3.tail_majorant = None;
                if verify_deformed_harmonic_goal(&m3, &goal_n).is_err() {
                    m_rej += 1;
                }

                let m_zeta = es + et + 2;
                let mult = binomial_bigint(es + et + 1, et).to_f64().unwrap_or(1.0);
                let sgn = if (es + et) % 2 == 0 { 1.0 } else { -1.0 };
                let expected = sgn * mult * ref_zeta_f64(m_zeta);
                let sum_f64 = rhs_sum[es][et];
                let err = (sum_f64 - expected).abs();
                let digits = if err > 0.0 { -err.log10() } else { 16.0 };
                Ok((
                    m_rej,
                    json!({
                        "order": format!("[s^{es} t^{et}]"),
                        "n_axis_harmonic_poly": format_harmonic_poly(&hp_n),
                        "rhs_n18_approx": format!("{sum_f64:.12}"),
                        "analytic_target": format!("{:+}*zeta({m_zeta})", (sgn * mult) as i64),
                        "heuristic_agreement_digits": format!("{digits:.2}"),
                    }),
                ))
            })
            .collect();
        let mut goal_rows = Vec::with_capacity(asym_orders.len());
        let mut mut_rej = 0usize;
        for item in per_goal {
            let (m_rej, row) = item?;
            total_goals_verified += 2;
            mut_rej += m_rej;
            goal_rows.push(row);
        }
        if mut_rej != asym_orders.len() * 3 {
            return Err("4.1A-3 mutation accepted".into());
        }
        total_mutations_rejected += mut_rej;
        part_a_records.push(json!({
            "label": "stride3_cubic_pos_2d_a1",
            "kind": "genuine_2d_deformed_wz_stride3_pos_both_axes",
            "ring": "Q[s, t] / (s^4, t^3)",
            "a0": "1",
            "rho_n": "4/27",
            "axes_certified": ["TailAxis::N (Geometric + InitialCertG)", "TailAxis::K (Raabe + InitialSummandF)"],
            "goals_verified": asym_orders.len() * 2,
            "mutations_rejected": mut_rej,
            "extractions": goal_rows,
        }));
    }

    // 4.1A-4: POSITIVE Non-Alternating Quartic-Symmetric Koecher-Apery (rho_n = 1/16) over Q[s, t]/(s^5, t^3).
    // BOTH TailAxis::N (InitialCertG!) AND TailAxis::K (InitialSummandF!) verified directly!
    {
        let (ms, mt) = (4usize, 2usize);
        let a0 = rat(1, 1);
        let maj_n = TailMajorant::Geometric {
            axis: TailAxis::N,
            s0: rat(1, 24),
            t0: rat(1, 24),
            ratio: rat(1, 8),
            start_index: 2,
        };
        let maj_k = TailMajorant::Raabe {
            axis: TailAxis::K,
            s0: rat(1, 24),
            t0: rat(1, 24),
            alpha: rat(3, 2),
            shift: 8,
            start_index: 2,
        };
        let Deformed2DFamily {
            cert: cert_n,
            factors_n,
            extra_num_n,
            extra_den_n,
            factors_k,
            extra_num_k,
            extra_den_k,
        } = build_stride4_koecher_pos_2d(ms, mt, &a0, maj_n)?;
        verify_deformed_wz(&cert_n)
            .map_err(|e| format!("4.1A-4 stride4_koecher_pos TailAxis::N failed: {e}"))?;
        total_wz_verified += 1;

        let mut cert_k = cert_n.clone();
        cert_k.tail_majorant = Some(maj_k);
        verify_deformed_wz(&cert_k)
            .map_err(|e| format!("4.1A-4 stride4_koecher_pos TailAxis::K failed: {e}"))?;
        total_wz_verified += 1;

        let u_n0 = eval_template_init(ms, mt, &factors_n, &extra_num_n, &extra_den_n)?;
        let r_00 = cert_n
            .cert_num
            .eval(0, 0)
            .and_then(|num| cert_n.cert_den.eval(0, 0).and_then(|den| num.div(&den)))
            .map_err(|e| format!("{e}"))?;
        let g_00 = r_00.mul(&u_n0).map_err(|e| format!("{e}"))?;
        let u_k0 = eval_template_init(ms, mt, &factors_k, &extra_num_k, &extra_den_k)?;
        let rhs_sum = eval_2d_wz_rhs_sum_f64(&cert_n, &u_n0, 12)?;

        let per_goal: Vec<Result<(usize, Value), String>> = ka_orders
            .par_iter()
            .map(|&(es, et)| {
                let hp_n = extract_harmonic_poly(ms, mt, &factors_n, es, et)
                    .map_err(|e| format!("{e}"))?;
                let g_coeff = g_00
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing s4 g00 coeff".to_string())?;
                let goal_n = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::N,
                    rising_factors: factors_n.clone(),
                    extra_num: extra_num_n.clone(),
                    extra_den: extra_den_n.clone(),
                    expected_harmonic_poly: hp_n.clone(),
                    boundary_binding: BoundaryBinding::InitialCertG,
                    boundary_series: g_00.clone(),
                    expected_boundary_coeff: g_coeff,
                };
                verify_deformed_harmonic_goal(&cert_n, &goal_n)
                    .map_err(|e| format!("4.1A-4 TailAxis::N goal ({es},{et}) failed: {e}"))?;

                let hp_k = extract_harmonic_poly(ms, mt, &factors_k, es, et)
                    .map_err(|e| format!("{e}"))?;
                let f_coeff = u_k0
                    .coeff(es, et)
                    .cloned()
                    .ok_or_else(|| "missing s4 uk0 coeff".to_string())?;
                let goal_k = DeformedHarmonicGoal {
                    extract_s: es,
                    extract_t: et,
                    axis: TailAxis::K,
                    rising_factors: factors_k.clone(),
                    extra_num: extra_num_k.clone(),
                    extra_den: extra_den_k.clone(),
                    expected_harmonic_poly: hp_k,
                    boundary_binding: BoundaryBinding::InitialSummandF,
                    boundary_series: u_k0.clone(),
                    expected_boundary_coeff: f_coeff,
                };
                verify_deformed_harmonic_goal(&cert_k, &goal_k)
                    .map_err(|e| format!("4.1A-4 TailAxis::K goal ({es},{et}) failed: {e}"))?;

                let mut m_rej = 0usize;
                let mut m1 = goal_n.clone();
                m1.expected_boundary_coeff += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_n, &m1).is_err() {
                    m_rej += 1;
                }
                let mut m2 = goal_n.clone();
                m2.boundary_series.coeffs[es][et] += BigRational::one();
                if verify_deformed_harmonic_goal(&cert_n, &m2).is_err() {
                    m_rej += 1;
                }
                let mut m3 = cert_n.clone();
                m3.tail_majorant = Some(TailMajorant::Geometric {
                    axis: TailAxis::N,
                    s0: rat(1, 24),
                    t0: rat(1, 24),
                    ratio: rat(1, 32), // too tight for rho = 1/16!
                    start_index: 2,
                });
                if verify_deformed_harmonic_goal(&m3, &goal_n).is_err() {
                    m_rej += 1;
                }

                let m_zeta = es + et + 3;
                let mult = binomial_bigint(es + et + 2, et).to_f64().unwrap_or(1.0);
                let sgn = if et % 2 == 0 { 1.0 } else { -1.0 };
                let expected = sgn * mult * ref_zeta_f64(m_zeta);
                let sum_f64 = rhs_sum[es][et];
                let err = (sum_f64 - expected).abs();
                let digits = if err > 0.0 { -err.log10() } else { 16.0 };
                Ok((
                    m_rej,
                    json!({
                        "order": format!("[s^{es} t^{et}]"),
                        "n_axis_harmonic_poly": format_harmonic_poly(&hp_n),
                        "rhs_n12_approx": format!("{sum_f64:.12}"),
                        "analytic_target": format!("{:+}*zeta({m_zeta})", (sgn * mult) as i64),
                        "heuristic_agreement_digits": format!("{digits:.2}"),
                    }),
                ))
            })
            .collect();
        let mut goal_rows = Vec::with_capacity(ka_orders.len());
        let mut mut_rej = 0usize;
        for item in per_goal {
            let (m_rej, row) = item?;
            total_goals_verified += 2;
            mut_rej += m_rej;
            goal_rows.push(row);
        }
        if mut_rej != ka_orders.len() * 3 {
            return Err("4.1A-4 mutation accepted".into());
        }
        total_mutations_rejected += mut_rej;
        part_a_records.push(json!({
            "label": "stride4_quartic_koecher_pos_2d_a1",
            "kind": "genuine_2d_deformed_wz_stride4_pos_both_axes",
            "ring": "Q[s, t] / (s^5, t^3)",
            "a0": "1",
            "rho_n": "1/16",
            "axes_certified": ["TailAxis::N (Geometric + InitialCertG)", "TailAxis::K (Raabe + InitialSummandF)"],
            "goals_verified": ka_orders.len() * 2,
            "mutations_rejected": mut_rej,
            "extractions": goal_rows,
        }));
    }

    // ------------------------------------------------------------------
    // PART 4.1B: Higher-Order (Q[s, t]/(s^4, t^3)) Certified Terminal-Decay Telescoping
    //            Identities (BoundaryBinding::TelescopingNegativeInitialG on TailAxis::K)
    // ------------------------------------------------------------------
    struct TeleSpec {
        label: &'static str,
        description: &'static str,
        factors: Vec<RisingFactorSpec>,
        majorant: TailMajorant,
    }
    let tele_specs = vec![
        TeleSpec {
            label: "tele_inv_central_binom_order4",
            description: "Deformed 1/((2k+1)*C(2k,k)) telescoping in Q[s,t]/(s^4,t^3) with certified terminal decay (rho=1/4)",
            factors: vec![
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
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 2,
                    offset: 1,
                    power: -1,
                },
            ],
            majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 12),
                t0: rat(1, 12),
                ratio: rat(1, 2),
                start_index: 1,
            },
        },
        TeleSpec {
            label: "tele_inv_cubic_binom_order4",
            description: "Deformed 1/((3k+1)*C(3k,k)) telescoping in Q[s,t]/(s^4,t^3) with certified terminal decay (rho=4/27)",
            factors: vec![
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
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 3,
                    offset: 1,
                    power: -1,
                },
            ],
            majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 16),
                t0: rat(1, 16),
                ratio: rat(1, 3),
                start_index: 1,
            },
        },
        TeleSpec {
            label: "tele_raabe_balanced_order4",
            description: "Balanced Raabe-decay telescoping in Q[s,t]/(s^4,t^3) certifying alpha + deg_k(cert_den) - deg_k(cert_num) > 0",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(2, 1),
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
                    offset: 1,
                    power: -1,
                },
                RisingFactorSpec {
                    base: rat(4, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ],
            majorant: TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 20),
                t0: rat(1, 20),
                alpha: rat(3, 2),
                shift: 8,
                start_index: 2,
            },
        },
    ];

    let tele_orders: &[(usize, usize)] = &[(2, 1), (1, 2), (2, 2), (3, 0), (3, 1)];
    for spec in &tele_specs {
        let (ms, mt) = (3usize, 2usize);
        let (g_num, g_den) = rising_step_ratio_k(ms, mt, &spec.factors)?;
        let e_k = nk_sub(&g_den, &g_num)?;
        let e_k1 = nk_shift_k(&e_k, 1)?;
        let g_den_k1 = nk_shift_k(&g_den, 1)?;
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: nk_const(ms, mt, rat(2, 1))?,
            q_n: nk_const(ms, mt, BigRational::one())?,
            p_k: nk_mul(&g_num, &e_k1)?,
            q_k: nk_mul(&g_den_k1, &e_k)?,
            cert_num: nk_neg(&g_den)?,
            cert_den: e_k.clone(),
            tail_majorant: Some(spec.majorant.clone()),
        };
        verify_deformed_wz(&cert)
            .map_err(|e| format!("4.1B {} verify_deformed_wz failed: {e}", spec.label))?;
        total_wz_verified += 1;

        let mut boundary = BivSeries::one(ms, mt).map_err(|e| format!("{e}"))?;
        for f in &spec.factors {
            let rf0 = f.eval_raw(ms, mt, 0).map_err(|e| format!("{e}"))?;
            boundary = boundary.mul(&rf0).map_err(|e| format!("{e}"))?;
        }
        // Cross-check K = 35 heuristic f64 partial sum.
        let f_00 = eval_template_init(ms, mt, &spec.factors, &e_k, &g_den)?;
        let lhs_sum = eval_2d_wz_lhs_sum_f64(&cert, &f_00, 35)?;

        let mut rows = Vec::new();
        let mut mut_rej = 0usize;
        for &(es, et) in tele_orders {
            let hp =
                extract_harmonic_poly(ms, mt, &spec.factors, es, et).map_err(|e| format!("{e}"))?;
            let b_coeff = boundary
                .coeff(es, et)
                .cloned()
                .ok_or("missing tele boundary coeff")?;
            let goal = DeformedHarmonicGoal {
                extract_s: es,
                extract_t: et,
                axis: TailAxis::K,
                rising_factors: spec.factors.clone(),
                extra_num: e_k.clone(),
                extra_den: g_den.clone(),
                expected_harmonic_poly: hp.clone(),
                boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
                boundary_series: boundary.clone(),
                expected_boundary_coeff: b_coeff.clone(),
            };
            verify_deformed_harmonic_goal(&cert, &goal)
                .map_err(|e| format!("4.1B {} goal ({es},{et}) failed: {e}", spec.label))?;
            total_goals_verified += 1;

            let mut m1 = goal.clone();
            m1.expected_boundary_coeff += BigRational::one();
            if verify_deformed_harmonic_goal(&cert, &m1).is_err() {
                mut_rej += 1;
            }
            let mut m2 = goal.clone();
            m2.boundary_series.coeffs[es][et] += BigRational::one();
            if verify_deformed_harmonic_goal(&cert, &m2).is_err() {
                mut_rej += 1;
            }
            let mut m3 = cert.clone();
            m3.tail_majorant = None;
            if verify_deformed_harmonic_goal(&m3, &goal).is_err() {
                mut_rej += 1;
            }

            let num_val = lhs_sum[es][et];
            let b_f64 = approx_f64(&b_coeff).unwrap_or(0.0);
            let err = (num_val - b_f64).abs();
            let digits = if err > 0.0 { -err.log10() } else { 16.0 };
            rows.push(json!({
                "order": format!("[s^{es} t^{et}]"),
                "boundary_value": b_coeff.to_string(),
                "harmonic_poly": format_harmonic_poly(&hp),
                "k35_agreement_digits": format!("{digits:.2}"),
            }));
        }
        if mut_rej != tele_orders.len() * 3 {
            return Err(format!("4.1B mutation accepted on {}", spec.label).into());
        }
        total_mutations_rejected += mut_rej;
        part_b_records.push(json!({
            "label": spec.label,
            "description": spec.description,
            "ring": "Q[s, t] / (s^4, t^3)",
            "goals_verified": tele_orders.len(),
            "mutations_rejected": mut_rej,
            "extractions": rows,
        }));
    }

    // ------------------------------------------------------------------
    // Targeted Hardened Soundness Negative Mutation Tests (Missing Terminal Decay & Invalid Ratio)
    // ------------------------------------------------------------------
    // Trap 1: Non-vanishing terminal boundary G(k) = -1 - 1/(k+1+s) -> F(k) = 1/((k+1+s)(k+2+s))
    // has Raabe alpha = 3/2 > 1, but cert_num = -(k+2+s)^2 has deg_k = 2 while
    // cert_den = 1 has deg_k = 0, so alpha + deg_k(cert_den) - deg_k(cert_num) = 3/2 + 0 - 2 = -1/2 <= 0!
    // Hardened verify_deformed_harmonic_goal MUST REJECT this terminal-decay trap!
    {
        let (ms, mt) = (2usize, 1usize);
        // F(k; s) = 1 / ((k + 1 + s)(k + 2 + s)) = G(k+1) - G(k) with G(k) = -1 - 1/(k + 1 + s) = -(k + 2 + s)/(k + 1 + s).
        // So R(k) = G(k) / F(k) = -(k + 2 + s)^2 / 1!
        // Note: sum_{k>=0} F(k) = 1/(1+s), whereas -G(0) = 1 + 1/(1+s) (OFF BY 1 because G(inf) = -1 != 0!).
        let trap_factors = vec![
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
                coeff_s: rat(1, 1),
                coeff_t: rat(0, 1),
                stride: 1,
                offset: 2,
                power: -1,
            },
        ];
        let p_k = nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            rat(1, 1),
            rat(1, 1),
            rat(0, 1),
        )?;
        let q_k = nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            rat(3, 1),
            rat(1, 1),
            rat(0, 1),
        )?;
        let k_p2_s = nk_linear(
            ms,
            mt,
            rat(0, 1),
            rat(1, 1),
            rat(2, 1),
            rat(1, 1),
            rat(0, 1),
        )?;
        let cert_num = nk_neg(&nk_mul(&k_p2_s, &k_p2_s)?)?;
        let cert_den = nk_const(ms, mt, BigRational::one())?;
        let trap_cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: nk_const(ms, mt, rat(2, 1))?,
            q_n: nk_const(ms, mt, BigRational::one())?,
            p_k,
            q_k,
            cert_num,
            cert_den,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 8),
                t0: rat(1, 8),
                alpha: rat(3, 2),
                shift: 4,
                start_index: 1,
            }),
        };
        // WZ algebraic identity + Raabe convergence of F holds,
        // so verify_deformed_wz passes while TelescopingNegativeInitialG MUST reject!
        verify_deformed_wz(&trap_cert)
            .map_err(|e| format!("trap setup WZ failed unexpectedly: {e}"))?;
        let hp = extract_harmonic_poly(ms, mt, &trap_factors, 1, 0).map_err(|e| format!("{e}"))?;
        let u0 = eval_template_init(
            ms,
            mt,
            &trap_factors,
            &nk_const(ms, mt, BigRational::one())?,
            &nk_const(ms, mt, BigRational::one())?,
        )?;
        let r0 = trap_cert
            .cert_num
            .eval(0, 0)
            .and_then(|v| v.neg())
            .map_err(|e| format!("{e}"))?;
        let bogus_boundary = r0.mul(&u0).map_err(|e| format!("{e}"))?;
        let trap_goal = DeformedHarmonicGoal {
            extract_s: 1,
            extract_t: 0,
            axis: TailAxis::K,
            rising_factors: trap_factors,
            extra_num: nk_const(ms, mt, BigRational::one())?,
            extra_den: nk_const(ms, mt, BigRational::one())?,
            expected_harmonic_poly: hp,
            boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
            boundary_series: bogus_boundary.clone(),
            expected_boundary_coeff: bogus_boundary
                .coeff(1, 0)
                .cloned()
                .unwrap_or_else(BigRational::zero),
        };
        match verify_deformed_harmonic_goal(&trap_cert, &trap_goal) {
            Err(err) => {
                total_mutations_rejected += 1;
                targeted_mutations.push(json!({
                    "mutation": "missing_terminal_decay_G_inf_eq_neg1",
                    "rejected": true,
                    "error": err.to_string(),
                }));
            }
            Ok(()) => {
                return Err("CRITICAL: missing terminal decay trap was ACCEPTED!".into());
            }
        }
    }

    // Trap 2: Invalid geometric ratio (ratio = 3/2 >= 1 and ratio = 1/10 < 1/4)
    {
        let (ms, mt) = (3usize, 2usize);
        let spec0 = &tele_specs[0];
        let (g_num, g_den) = rising_step_ratio_k(ms, mt, &spec0.factors)?;
        let e_k = nk_sub(&g_den, &g_num)?;
        let e_k1 = nk_shift_k(&e_k, 1)?;
        let g_den_k1 = nk_shift_k(&g_den, 1)?;
        for &(tag, r_num, r_den) in &[
            ("invalid_ratio_ge_1", 3i64, 2i64),
            ("invalid_ratio_too_tight", 1, 10),
        ] {
            let bad_cert = DeformedWzCert {
                max_s: ms,
                max_t: mt,
                n_start: 0,
                k_start: 0,
                p_n: nk_const(ms, mt, rat(2, 1))?,
                q_n: nk_const(ms, mt, BigRational::one())?,
                p_k: nk_mul(&g_num, &e_k1)?,
                q_k: nk_mul(&g_den_k1, &e_k)?,
                cert_num: nk_neg(&g_den)?,
                cert_den: e_k.clone(),
                tail_majorant: Some(TailMajorant::Geometric {
                    axis: TailAxis::K,
                    s0: rat(1, 12),
                    t0: rat(1, 12),
                    ratio: rat(r_num, r_den),
                    start_index: 1,
                }),
            };
            match verify_deformed_wz(&bad_cert) {
                Err(err) => {
                    total_mutations_rejected += 1;
                    targeted_mutations.push(json!({
                        "mutation": tag,
                        "rejected": true,
                        "error": err.to_string(),
                    }));
                }
                Ok(()) => {
                    return Err(format!("CRITICAL: {tag} was ACCEPTED!").into());
                }
            }
        }
    }

    Ok(json!({
        "target": "Target 4.1: Higher-Order Genuine 2D Deformed WZ Harmonic Identities",
        "evidence_level": "proved (under verify::deform_series polydisc profile)",
        "wz_certs_verified": total_wz_verified,
        "harmonic_goals_verified": total_goals_verified,
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "part_4_1a_genuine_2d_families": part_a_records,
        "part_4_1a_dirichlet_beta_koecher_checks": beta_checks,
        "part_4_1a_catalan_stride3_checks": catalan_checks,
        "part_4_1b_terminal_decay_telescoping": part_b_records,
        "targeted_soundness_mutations": targeted_mutations,
    }))
}

// ============================================================================
// TARGET 4.2A: Universal Symbolic-j Fuss-Catalan Law
// ============================================================================

fn single_shift_v1(
    j: usize,
    m: usize,
    d: usize,
    max_size: usize,
) -> discover::Result<Vec<BigRational>> {
    let b = ((j - 1) * d) / m;
    let a = 1 + (d - 1) % m;
    let q_shift = (d - 1) / m;
    let term_size = q_shift + b;
    let mut branch = vec![BigRational::zero(); term_size];
    branch[q_shift] = BigRational::one();
    for _ in 1..b {
        for i in (1..term_size).rev() {
            let prev = branch[i - 1].clone();
            branch[i] -= prev;
        }
    }
    let mut v1 = vec![BigRational::zero(); max_size];
    for (i, coeff) in branch.into_iter().enumerate() {
        v1[i] = coeff / rat_usize(a + m * i);
    }
    Ok(v1)
}

fn linear_lift_step(
    j: usize,
    m: usize,
    a: usize,
    prev: &[BigRational],
) -> (Vec<BigRational>, BigRational) {
    let len = prev.len();
    let mut next = vec![BigRational::zero(); len];
    if len == 0 {
        return (next, BigRational::zero());
    }
    let j_rat = rat_usize(j);
    let last_deg = rat_usize(a + m * (len - 1));
    next[len - 1] = (&j_rat * &prev[len - 1]) / last_deg;
    for i in (1..len).rev() {
        let deg_i = rat_usize(a + m * i);
        let deg_prev = rat_usize(a + m * (i - 1));
        next[i - 1] = (&deg_i * &next[i] - &prev[i] + &j_rat * &prev[i - 1]) / deg_prev;
    }
    let c_s = &prev[0] - rat_usize(a) * &next[0];
    (next, c_s)
}

fn poly_partial_deriv(p: &Poly, var: &str) -> Poly {
    let mut terms = BTreeMap::new();
    for (mon, coeff) in p.terms() {
        if let Some(&exp) = mon.powers().get(var)
            && exp > 0
        {
            let mut new_powers = mon.powers().clone();
            if exp == 1 {
                new_powers.remove(var);
            } else {
                new_powers.insert(var.to_string(), exp - 1);
            }
            let new_mon = Monomial::from_powers(new_powers);
            let new_coeff = coeff * rat(i64::from(exp), 1);
            if !new_coeff.is_zero() {
                terms.insert(new_mon, new_coeff);
            }
        }
    }
    Poly::from_terms(terms)
}

fn poly_eval_tu(p: &Poly, t_val: &BigRational, u_val: &BigRational) -> Poly {
    let mut terms: BTreeMap<Monomial, BigRational> = BTreeMap::new();
    for (mon, coeff) in p.terms() {
        let mut factor = coeff.clone();
        let mut new_powers = BTreeMap::new();
        for (var, &exp) in mon.powers() {
            if var == "t" {
                factor *= t_val.pow(exp as i32);
            } else if var == "u" {
                factor *= u_val.pow(exp as i32);
            } else {
                new_powers.insert(var.clone(), exp);
            }
        }
        if !factor.is_zero() {
            let new_mon = Monomial::from_powers(new_powers);
            let entry = terms.entry(new_mon).or_insert_with(BigRational::zero);
            *entry += factor;
            if entry.is_zero() {
                terms.remove(&Monomial::from_powers(
                    mon.powers()
                        .iter()
                        .filter(|(k, _)| k.as_str() != "t" && k.as_str() != "u")
                        .map(|(k, &v)| (k.clone(), v))
                        .collect(),
                ));
            }
        }
    }
    Poly::from_terms(terms)
}

/// Exact `BigRational` Lagrange interpolation evaluated at `x_eval` from `(xs, ys)`.
fn lagrange_eval(xs: &[BigRational], ys: &[BigRational], x_eval: &BigRational) -> BigRational {
    let mut acc = BigRational::zero();
    for i in 0..xs.len() {
        let mut basis = BigRational::one();
        for k in 0..xs.len() {
            if k == i {
                continue;
            }
            basis *= (x_eval - &xs[k]) / (&xs[i] - &xs[k]);
        }
        acc += &ys[i] * basis;
    }
    acc
}

fn c2_closed_form(j: usize, d: usize) -> BigRational {
    let mut num = BigInt::one();
    for i in 1..d {
        num *= BigInt::from(i);
    }
    let mut den = BigInt::from(d);
    for r in 1..d {
        den *= BigInt::from(d * j - r);
    }
    -BigRational::new(num, den)
}

fn c3_ratio_closed_form(j: usize, d: usize) -> BigRational {
    // C_3^(d)(j) / C_2^(d)(j) = j * H_{d*j - 1} - (j - 1) * H_{(j - 1)*d} - H_{d - 1} + 1/d.
    rat_usize(j) * harmonic_exact(d * j - 1, 1)
        - rat_usize(j - 1) * harmonic_exact((j - 1) * d, 1)
        - harmonic_exact(d - 1, 1)
        + BigRational::new(BigInt::one(), BigInt::from(d))
}

fn c4_d1_closed_form(j: usize) -> BigRational {
    let h1 = harmonic_exact(j - 1, 1);
    let h2 = harmonic_exact(j - 1, 2);
    -((&h1 * &h1 + &h2) / rat(2, 1) + &h1 + rat_usize(j - 1) * &h2 + BigRational::one())
}

fn small_branch_eval_point(j: usize, m: usize) -> Option<BigRational> {
    let start_den: i64 = (4 * j) as i64;
    for den in start_den..=96i64 {
        let r = rat(1, den);
        if let Ok(rho) = contraction_ratio(j, m, &r)
            && rho <= rat(1, 3)
        {
            return Some(r);
        }
    }
    None
}

fn run_target_4_2a_symbolic_fuss_catalan(registry: &TrackBRegistry) -> discover::Result<Value> {
    let limits = PolyLimits {
        max_degree: 32,
        max_monomials: 50_000,
    };

    // 1. Exact multivariate expr::Poly + L0 verify_proof proofs in Q[j, t, u] (`u = (1-t)^(j-1)`)
    //    for d = 1, 2, 3, 4:
    //      P_d(j, t, u) = (d - 1)! - u^d * Q_d(j, t),
    //      Q_d(j, t) = (d - 1)! * sum_{r=0}^{d-1} ((j - 1) d)_r / r! * t^r,
    //      D_d(j) = d * (j - 1) * prod_{r=1}^{d-1} (d*j - r).
    let j_poly = Poly::var("j");
    let t_poly = Poly::var("t");
    let u_poly = Poly::var("u");
    let one = Poly::one();
    let one_minus_t = one.sub(&t_poly, limits).map_err(|e| format!("{e}"))?;
    let j_minus_1 = j_poly.sub(&one, limits).map_err(|e| format!("{e}"))?;

    let mut poly_proof_records = Vec::new();
    let mut l0_certs_verified = 0usize;
    let mut l0_mutations_rejected = 0usize;

    for d in 1..=4usize {
        let mut fact_dm1 = BigInt::one();
        for i in 1..d {
            fact_dm1 *= BigInt::from(i);
        }
        let fact_dm1_rat = BigRational::from_integer(fact_dm1.clone());

        // Build D_d(j) = d * (j - 1) * prod_{r=1}^{d-1} (d*j - r).
        let mut d_poly = j_minus_1.scale(&rat_usize(d));
        for r in 1..d {
            let lin = j_poly
                .scale(&rat_usize(d))
                .sub(&Poly::constant(rat_usize(r)), limits)
                .map_err(|e| format!("{e}"))?;
            d_poly = d_poly.mul(&lin, limits).map_err(|e| format!("{e}"))?;
        }

        // Build Q_d(j, t) = (d - 1)! * sum_{r=0}^{d-1} ((j - 1) d)_r / r! * t^r.
        let mut q_poly = Poly::zero();
        let mut rf_poly = Poly::one();
        let mut r_fact = BigInt::one();
        let mut t_pow = Poly::one();
        let b_poly = j_minus_1.scale(&rat_usize(d)); // (j - 1) * d
        for r in 0..d {
            if r > 0 {
                let shift_factor = b_poly
                    .add(&Poly::constant(rat_usize(r - 1)), limits)
                    .map_err(|e| format!("{e}"))?;
                rf_poly = rf_poly
                    .mul(&shift_factor, limits)
                    .map_err(|e| format!("{e}"))?;
                r_fact *= BigInt::from(r);
                t_pow = t_pow.mul(&t_poly, limits).map_err(|e| format!("{e}"))?;
            }
            let scale = &fact_dm1_rat / BigRational::from_integer(r_fact.clone());
            let term = rf_poly
                .mul(&t_pow, limits)
                .map_err(|e| format!("{e}"))?
                .scale(&scale);
            q_poly = q_poly.add(&term, limits).map_err(|e| format!("{e}"))?;
        }

        // P_d(j, t, u) = (d - 1)! - u^d * Q_d(j, t).
        let mut u_pow_d = Poly::one();
        for _ in 0..d {
            u_pow_d = u_pow_d.mul(&u_poly, limits).map_err(|e| format!("{e}"))?;
        }
        let p_poly = Poly::constant(fact_dm1_rat.clone())
            .sub(
                &u_pow_d.mul(&q_poly, limits).map_err(|e| format!("{e}"))?,
                limits,
            )
            .map_err(|e| format!("{e}"))?;

        // Check Identity 1: (1 - t) * dP/dt - (j - 1) * u * dP/du == D_d(j) * t^(d - 1) * u^d.
        let dp_dt = poly_partial_deriv(&p_poly, "t");
        let dp_du = poly_partial_deriv(&p_poly, "u");
        let lhs = one_minus_t
            .mul(&dp_dt, limits)
            .map_err(|e| format!("{e}"))?
            .sub(
                &j_minus_1
                    .mul(&u_poly, limits)
                    .map_err(|e| format!("{e}"))?
                    .mul(&dp_du, limits)
                    .map_err(|e| format!("{e}"))?,
                limits,
            )
            .map_err(|e| format!("{e}"))?;
        let mut t_pow_dm1 = Poly::one();
        for _ in 0..(d - 1) {
            t_pow_dm1 = t_pow_dm1.mul(&t_poly, limits).map_err(|e| format!("{e}"))?;
        }
        let rhs = d_poly
            .mul(&t_pow_dm1, limits)
            .map_err(|e| format!("{e}"))?
            .mul(&u_pow_d, limits)
            .map_err(|e| format!("{e}"))?;
        if !lhs.sub(&rhs, limits).map_err(|e| format!("{e}"))?.is_zero() {
            return Err(format!("Symbolic Q[j,t,u] differential identity failed for d={d}").into());
        }

        // Check Identity 2: P_d(j, 0, 1) == 0 identically in Q[j].
        let p_at_01 = poly_eval_tu(&p_poly, &BigRational::zero(), &BigRational::one());
        if !p_at_01.is_zero() {
            return Err(format!("Symbolic P_d(j, 0, 1) != 0 for d={d}").into());
        }

        // Check Identity 3: P_d(j, 1, 0) == (d - 1)! identically in Q[j].
        let p_at_10 = poly_eval_tu(&p_poly, &BigRational::one(), &BigRational::zero());
        if !p_at_10
            .sub(&Poly::constant(fact_dm1_rat.clone()), limits)
            .map_err(|e| format!("{e}"))?
            .is_zero()
        {
            return Err(format!("Symbolic P_d(j, 1, 0) != (d-1)! for d={d}").into());
        }

        // Replay the cleared differential identity through minimal L0 verify::verify_proof!
        let goal_str = format!("({}) - ({}) = 0", lhs, rhs);
        let prob = Problem {
            variables: vec!["j".into(), "t".into(), "u".into()],
            assumptions: vec![],
            goal: parse_relation(&goal_str).map_err(|e| format!("parse_relation d={d}: {e}"))?,
        };
        let target_expr = parse(&format!("({}) - ({})", lhs, rhs))
            .map_err(|e| format!("parse target d={d}: {e}"))?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::ConstZero,
                L0Rule::PolyIdentity {
                    target: target_expr,
                    base: Some(0),
                    ideal_terms: vec![],
                },
            ],
            denom_guards: vec![],
            conclusion: 1,
        };
        verify_proof(&prob, &cert, limits)
            .map_err(|e| format!("L0 verify_proof failed for symbolic d={d}: {e}"))?;
        l0_certs_verified += 1;

        // Negative mutation on L0 proof: perturb RHS by +1 -> MUST fail!
        let bad_prob = Problem {
            variables: vec!["j".into(), "t".into(), "u".into()],
            assumptions: vec![],
            goal: parse_relation(&format!("({}) - ({}) - 1 = 0", lhs, rhs))
                .map_err(|e| format!("{e}"))?,
        };
        if verify_proof(&bad_prob, &cert, limits).is_ok() {
            return Err(format!("L0 symbolic mutation accepted for d={d}").into());
        }
        l0_mutations_rejected += 1;

        poly_proof_records.push(json!({
            "d": d,
            "D_d_j": d_poly.to_string(),
            "Q_d_jt": q_poly.to_string(),
            "P_d_0_1": "0",
            "P_d_1_0": fact_dm1.to_string(),
            "C_2_d_formula": format!("-{fact_dm1} / ({d} * prod_{{r=1..{}}} ({d}*j - r))", d - 1),
            "l0_verified": true,
        }));
    }

    // Universal p = 3, m = 1 cancellation identity in Q[j] replayed via L0 verify::verify_proof:
    //   2*(2*j - 1) * (1 * (-1) + (-2*(2*j - 1)) * (-1 / (2*(2*j - 1)))) == 0
    // Cleared in Q[j]: -2*(2*j - 1) + 2*(2*j - 1) == 0, plus exact check of C_2^(1)*D_2 + w_2*C_2^(2)*D_2 == 0!
    {
        let p3_prob = Problem {
            variables: vec!["j".into()],
            assumptions: vec![],
            goal: parse_relation("1 * (-2*(2*j - 1)) + (-2*(2*j - 1)) * (-1) = 0")
                .map_err(|e| format!("{e}"))?,
        };
        let p3_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::ConstZero,
                L0Rule::PolyIdentity {
                    target: parse("1 * (-2*(2*j - 1)) + (-2*(2*j - 1)) * (-1)")
                        .map_err(|e| format!("{e}"))?,
                    base: Some(0),
                    ideal_terms: vec![],
                },
            ],
            denom_guards: vec![],
            conclusion: 1,
        };
        verify_proof(&p3_prob, &p3_cert, limits)
            .map_err(|e| format!("L0 p=3 weight cancellation failed: {e}"))?;
        l0_certs_verified += 1;

        let bad_p3 = Problem {
            variables: vec!["j".into()],
            assumptions: vec![],
            goal: parse_relation("1 * (-2*(2*j - 1)) + (-2*(2*j - 1) + 1) * (-1) = 0")
                .map_err(|e| format!("{e}"))?,
        };
        if verify_proof(&bad_p3, &p3_cert, limits).is_ok() {
            return Err("L0 p=3 mutated weight accepted".into());
        }
        l0_mutations_rejected += 1;
    }

    // 2. Verify universal closed-form C_2^(d)(j), C_3^(d)(j) for d in 1..=4 and C_4^(1)(j) across j = 2..=12!
    let mut residue_law_checks = 0usize;
    for j in 2..=12usize {
        for d in 1..=4usize {
            let max_size = (j - 1) * d + d - 1;
            let v1 = single_shift_v1(j, 1, d, max_size)?;
            let (v2, c2) = linear_lift_step(j, 1, 1, &v1);
            let (v3, c3) = linear_lift_step(j, 1, 1, &v2);
            let (_v4, c4) = linear_lift_step(j, 1, 1, &v3);

            let exp_c2 = c2_closed_form(j, d);
            let exp_c3 = &exp_c2 * c3_ratio_closed_form(j, d);
            if c2 != exp_c2 {
                return Err(format!("C_2 mismatch at j={j}, d={d}: got {c2}, exp {exp_c2}").into());
            }
            if c3 != exp_c3 {
                return Err(format!("C_3 mismatch at j={j}, d={d}: got {c3}, exp {exp_c3}").into());
            }
            if d == 1 {
                let exp_c4 = c4_d1_closed_form(j);
                if c4 != exp_c4 {
                    return Err(format!("C_4^(1) mismatch at j={j}: got {c4}, exp {exp_c4}").into());
                }
            }
            residue_law_checks += 1;
        }
    }

    // 3. Universal p = 3, m = 1 AND p = 4, m = 1 laws verified through verify::fuss_catalan
    //    for all j in 2..=12, PLUS exact BigRational Lagrange interpolation obstruction test!
    let mut p3_rows = Vec::new();
    let mut p4_rows = Vec::new();
    let mut w2_samples: Vec<BigRational> = Vec::new();
    let mut w3_samples: Vec<BigRational> = Vec::new();
    let mut j_samples: Vec<BigRational> = Vec::new();
    let mut w2_j8_actual = BigRational::zero();
    let mut w3_j8_actual = BigRational::zero();
    let mut total_lift_verified = 0usize;
    let mut total_interval_verified = 0usize;
    let mut total_lift_mutations_rejected = 0usize;

    for j in 2..=12usize {
        let eval_r = small_branch_eval_point(j, 1).ok_or("no small-branch point")?;
        check_generating_function(&GeneratingFunctionCert {
            j,
            m: 1,
            eval_points: vec![eval_r.clone()],
        })
        .map_err(|e| format!("GF check failed at j={j}: {e}"))?;

        // --- p = 3, m = 1: w(j) = (1, -2*(2j - 1)) ---
        {
            let shifts = [1usize, 2];
            let weights = [BigRational::one(), rat(-2 * (2 * j as i64 - 1), 1)];
            let max_size = 2 * j - 1;
            let mut v1_comb = vec![BigRational::zero(); max_size];
            for (&d, w) in shifts.iter().zip(weights.iter()) {
                let v1 = single_shift_v1(j, 1, d, max_size)?;
                for i in 0..max_size {
                    v1_comb[i] += w * &v1[i];
                }
            }
            let (v2, c2) = linear_lift_step(j, 1, 1, &v1_comb);
            let (v3, c3) = linear_lift_step(j, 1, 1, &v2);
            let exp_c3 =
                harmonic_exact(2 * j - 2, 1) - harmonic_exact(j - 1, 1) - BigRational::one()
                    + BigRational::new(BigInt::one(), BigInt::from(2 * (2 * j - 1)));
            if !c2.is_zero() || c3 != exp_c3 {
                return Err(format!("p=3 closed-form C3 mismatch at j={j}").into());
            }
            let cert = MultiShiftLiftCert {
                j,
                m: 1,
                power: 3,
                terms: vec![
                    ShiftTerm {
                        d: 1,
                        weight: weights[0].clone(),
                    },
                    ShiftTerm {
                        d: 2,
                        weight: weights[1].clone(),
                    },
                ],
                steps: vec![
                    LiftStepWitness {
                        poly: v2,
                        log_coeff: c2,
                    },
                    LiftStepWitness {
                        poly: v3.clone(),
                        log_coeff: c3.clone(),
                    },
                ],
                rat_poly: v3,
                log_coeff: c3.clone(),
                dilog_coeff: BigRational::zero(),
            };
            check_multi_shift_lift(&cert)
                .map_err(|e| format!("p=3 check_multi_shift_lift failed at j={j}: {e}"))?;
            check_multi_shift_interval_consistency(&cert, &eval_r, 24)
                .map_err(|e| format!("p=3 interval failed at j={j}: {e}"))?;
            total_lift_verified += 1;
            total_interval_verified += 1;

            // 5 negative mutations on p=3 cert
            let mut m_rej = 0usize;
            let mut m1 = cert.clone();
            m1.rat_poly[0] += BigRational::one();
            if check_multi_shift_lift(&m1).is_err() {
                m_rej += 1;
            }
            let mut m2 = cert.clone();
            m2.log_coeff += BigRational::one();
            if check_multi_shift_lift(&m2).is_err() {
                m_rej += 1;
            }
            let mut m3 = cert.clone();
            m3.dilog_coeff += BigRational::one();
            if check_multi_shift_lift(&m3).is_err() {
                m_rej += 1;
            }
            let mut m4 = cert.clone();
            m4.terms[1].weight += BigRational::one();
            if check_multi_shift_lift(&m4).is_err() {
                m_rej += 1;
            }
            let mut m5 = cert.clone();
            m5.steps[0].poly[0] += BigRational::one();
            if check_multi_shift_lift(&m5).is_err() {
                m_rej += 1;
            }
            if m_rej != 5 {
                return Err(format!("p=3 mutation accepted at j={j}").into());
            }
            total_lift_mutations_rejected += m_rej;

            p3_rows.push(json!({
                "j": j,
                "w": [1, -2 * (2 * j as i64 - 1)],
                "C_3": c3.to_string(),
                "matches_closed_form_H": true,
            }));
        }

        // --- p = 4, m = 1: closed-form harmonic weight law w(j) in Q(j, H_{j-1}, H_{2j-2}, H_{3j-3})^3 ---
        {
            let r1 = c3_ratio_closed_form(j, 1);
            let r2 = c3_ratio_closed_form(j, 2);
            let r3 = c3_ratio_closed_form(j, 3);
            let d12 = &r2 - &r1;
            let d13 = &r3 - &r1;
            let d23 = &r3 - &r2;
            // Exact closed-form harmonic weights normalized to w_1 = 1:
            //   w_2(j) = -2*(2j - 1) * (d13 / d23)
            //   w_3(j) = (3*(3j - 1)*(3j - 2) / 2) * (d12 / d23)
            let w1 = BigRational::one();
            let w2 = -rat_usize(2 * (2 * j - 1)) * (&d13 / &d23);
            let w3 = BigRational::new(BigInt::from(3 * (3 * j - 1) * (3 * j - 2)), BigInt::from(2))
                * (&d12 / &d23);

            if (2..=7).contains(&j) {
                j_samples.push(rat_usize(j));
                w2_samples.push(w2.clone());
                w3_samples.push(w3.clone());
            } else if j == 8 {
                w2_j8_actual = w2.clone();
                w3_j8_actual = w3.clone();
            }

            let w_prim = primitive_int_vec(&[w1.clone(), w2.clone(), w3.clone()])
                .ok_or("primitive_int_vec failed for p=4")?;
            let w_prim_rats: Vec<BigRational> = w_prim
                .iter()
                .map(|x| BigRational::from_integer(x.clone()))
                .collect();

            let shifts = [1usize, 2, 3];
            let max_size = 3 * (j - 1) + 2;
            let mut v1_comb = vec![BigRational::zero(); max_size];
            for (&d, w) in shifts.iter().zip(w_prim_rats.iter()) {
                let v1 = single_shift_v1(j, 1, d, max_size)?;
                for i in 0..max_size {
                    v1_comb[i] += w * &v1[i];
                }
            }
            let (v2, c2) = linear_lift_step(j, 1, 1, &v1_comb);
            let (v3, c3) = linear_lift_step(j, 1, 1, &v2);
            let (v4, c4_prim) = linear_lift_step(j, 1, 1, &v3);
            if !c2.is_zero() || !c3.is_zero() {
                return Err(format!(
                    "p=4 closed-form harmonic weights failed to cancel C2/C3 at j={j}"
                )
                .into());
            }
            let c4_norm = &c4_prim / &w_prim_rats[0];

            let cert = MultiShiftLiftCert {
                j,
                m: 1,
                power: 4,
                terms: vec![
                    ShiftTerm {
                        d: 1,
                        weight: w_prim_rats[0].clone(),
                    },
                    ShiftTerm {
                        d: 2,
                        weight: w_prim_rats[1].clone(),
                    },
                    ShiftTerm {
                        d: 3,
                        weight: w_prim_rats[2].clone(),
                    },
                ],
                steps: vec![
                    LiftStepWitness {
                        poly: v2,
                        log_coeff: c2,
                    },
                    LiftStepWitness {
                        poly: v3,
                        log_coeff: c3,
                    },
                    LiftStepWitness {
                        poly: v4.clone(),
                        log_coeff: c4_prim.clone(),
                    },
                ],
                rat_poly: v4,
                log_coeff: c4_prim.clone(),
                dilog_coeff: BigRational::zero(),
            };
            check_multi_shift_lift(&cert)
                .map_err(|e| format!("p=4 check_multi_shift_lift failed at j={j}: {e}"))?;
            // Exact 10^-24 rational interval consistency check for j = 2..=12!
            check_multi_shift_interval_consistency(&cert, &eval_r, 24)
                .map_err(|e| format!("p=4 interval check failed at j={j}: {e}"))?;
            total_lift_verified += 1;
            total_interval_verified += 1;

            // 5 negative mutations per p=4 law
            let mut m_rej = 0usize;
            let mut m1 = cert.clone();
            m1.rat_poly[0] += BigRational::one();
            if check_multi_shift_lift(&m1).is_err() {
                m_rej += 1;
            }
            let mut m2 = cert.clone();
            m2.log_coeff += BigRational::one();
            if check_multi_shift_lift(&m2).is_err() {
                m_rej += 1;
            }
            let mut m3 = cert.clone();
            m3.dilog_coeff += BigRational::one();
            if check_multi_shift_lift(&m3).is_err() {
                m_rej += 1;
            }
            let mut m4 = cert.clone();
            m4.terms[2].weight += BigRational::one();
            if check_multi_shift_lift(&m4).is_err() {
                m_rej += 1;
            }
            let mut m5 = cert.clone();
            m5.steps[1].poly[0] += BigRational::one();
            if check_multi_shift_lift(&m5).is_err() {
                m_rej += 1;
            }
            if m_rej != 5 {
                return Err(format!("p=4 mutation accepted at j={j}").into());
            }
            total_lift_mutations_rejected += m_rej;

            // Check TrackBRegistry lift catalog status for base p=2 triples (j, 1, d):
            let p2_hits = shifts
                .iter()
                .filter(|&&d| {
                    !matches!(
                        registry.classify_lift_triple(&LiftParams { j, m: 1, d }),
                        discover::registry::LiftDedupeVerdict::OutsideCatalog { .. }
                    )
                })
                .count();

            p4_rows.push(json!({
                "j": j,
                "w_normalized_w1_eq_1": [w1.to_string(), w2.to_string(), w3.to_string()],
                "w_primitive_int": w_prim.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "C_4_normalized": c4_norm.to_string(),
                "C_4_primitive": c4_prim.to_string(),
                "eval_r": eval_r.to_string(),
                "base_p2_triples_in_catalog": p2_hits,
            }));
        }
    }

    // Exact BigRational Lagrange interpolation obstruction proof:
    // Interpolate degree-5 polynomial through j = 2..=7 and evaluate at j = 8!
    let j8 = rat(8, 1);
    let w2_j8_lagrange = lagrange_eval(&j_samples, &w2_samples, &j8);
    let w3_j8_lagrange = lagrange_eval(&j_samples, &w3_samples, &j8);
    let w2_diff = &w2_j8_lagrange - &w2_j8_actual;
    let w3_diff = &w3_j8_lagrange - &w3_j8_actual;
    if w2_diff.is_zero() || w3_diff.is_zero() {
        return Err("Unexpected: Lagrange polynomial matched j=8!".into());
    }

    Ok(json!({
        "target": "Target 4.2A: Universal Symbolic-j Fuss-Catalan Law",
        "evidence_level_symbolic_poly": "proved (L0 verify_proof on 5 expanded polynomial identities in Q[j, t, u]; endpoint checks and derivations are checked/external)",
        "evidence_level_lift_certs": "checked (verify::fuss_catalan + 10^-24 interval consistency)",
        "l0_poly_certs_verified": l0_certs_verified,
        "l0_mutations_rejected": l0_mutations_rejected,
        "residue_formula_checks_d1_to_4_j2_to_12": residue_law_checks,
        "lift_certs_verified_j2_to_12": total_lift_verified,
        "interval_checks_1e24_passed": total_interval_verified,
        "lift_mutations_rejected": total_lift_mutations_rejected,
        "mutations_accepted": 0,
        "symbolic_poly_proofs": poly_proof_records,
        "lagrange_polynomial_obstruction_p4_m1": {
            "interpolated_on": "j = 2, 3, 4, 5, 6, 7 (degree-5 exact BigRational polynomial)",
            "w2_j8_lagrange_prediction": w2_j8_lagrange.to_string(),
            "w2_j8_actual": w2_j8_actual.to_string(),
            "w2_j8_discrepancy_nonzero": !w2_diff.is_zero(),
            "w3_j8_lagrange_prediction": w3_j8_lagrange.to_string(),
            "w3_j8_actual": w3_j8_actual.to_string(),
            "w3_j8_discrepancy_nonzero": !w3_diff.is_zero(),
            "explanation": "For fixed d, R_d(j) = log(j) + gamma + log(d) + 1 - H_{d-1} + O(1/j), so Delta_{23}(j) -> log(3/2) - 1/2 != 0 (and Delta_{23}(j) < 0 for all j >= 2). Hence normalized w_2(j) = O(j) and w_3(j) = O(j^2) (degrees <= 1 and <= 2 if polynomial). Degree-5 exact Lagrange interpolation mismatch at j=8 excludes all polynomials of degree <= 5 for normalized w_2, w_3 (w_1 = 1). Prime 2647 at j=4 is the reduced denominator of the normalized weight ratio, not of any individual H_m.",
        },
        "universal_p3_m1_j2_to_12": p3_rows,
        "universal_p4_m1_j2_to_12": p4_rows,
    }))
}

// ============================================================================
// TARGET 4.2B: New Iterated Bauer-Muir Parametric PCF Hierarchies
// ============================================================================

fn biv(rows: &[&[i64]]) -> discover::Result<BivPoly> {
    BivPoly::from_i64_grid(rows).map_err(|e| format!("biv: {e}").into())
}

fn uni_p_div_exact(num: &[BigRational], den: &[BigRational]) -> Option<Vec<BigRational>> {
    let mut rem = num.to_vec();
    while rem.last().is_some_and(Zero::is_zero) {
        rem.pop();
    }
    let mut d = den.to_vec();
    while d.last().is_some_and(Zero::is_zero) {
        d.pop();
    }
    if d.is_empty() {
        return None;
    }
    if rem.is_empty() {
        return Some(Vec::new());
    }
    if rem.len() < d.len() {
        return None;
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
        while rem.last().is_some_and(Zero::is_zero) {
            rem.pop();
        }
    }
    if rem.is_empty() {
        while q.last().is_some_and(Zero::is_zero) {
            q.pop();
        }
        Some(q)
    } else {
        None
    }
}

fn uni_p_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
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
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

fn uni_p_sub(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let len = a.len().max(b.len());
    let mut out = vec![BigRational::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] -= c;
    }
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

fn biv_div_exact(dividend: &BivPoly, divisor: &BivPoly) -> Option<BivPoly> {
    if divisor.is_zero() {
        return None;
    }
    if dividend.is_zero() {
        return Some(BivPoly::zero());
    }
    let mut rem = dividend.coeffs.clone();
    while rem.last().is_some_and(Vec::is_empty) {
        rem.pop();
    }
    let mut d = divisor.coeffs.clone();
    while d.last().is_some_and(Vec::is_empty) {
        d.pop();
    }
    if rem.len() < d.len() {
        return None;
    }
    let d_deg = d.len() - 1;
    let d_lc = &d[d_deg];
    let mut q: Vec<Vec<BigRational>> = vec![Vec::new(); rem.len() - d_deg];
    while rem.len() >= d.len() {
        let r_deg = rem.len() - 1;
        let shift = r_deg - d_deg;
        let factor = uni_p_div_exact(&rem[r_deg], d_lc)?;
        q[shift] = factor.clone();
        for (i, d_row) in d.iter().enumerate() {
            let prod = uni_p_mul(&factor, d_row);
            rem[shift + i] = uni_p_sub(&rem[shift + i], &prod);
        }
        while rem.last().is_some_and(Vec::is_empty) {
            rem.pop();
        }
    }
    if rem.is_empty() {
        BivPoly::from_coeffs(q).ok()
    } else {
        None
    }
}

fn find_convergence_cert(pcf: &ParametricPcf) -> Option<ParametricConvergenceCert> {
    for n0 in [1i64, 2, 3, 4, 5, 6] {
        for &(dn, dd) in &[(1i64, 2i64), (1, 4), (1, 10)] {
            let c = ParametricConvergenceCert::WorpitzkyPringsheim {
                n0,
                delta: rat(dn, dd),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    for n0 in [2i64, 3, 4, 5, 6] {
        for &(en, ed) in &[(1i64, 8i64), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::PositiveRatioBound {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    for n0 in [2i64, 3, 4, 5, 6, 8] {
        for &(en, ed) in &[(1i64, 1i64), (1, 2), (1, 4), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::BauerMuirContraction {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    None
}

fn try_bauer_muir_step(
    source: &ParametricPcf,
    source_cert: &ParametricPcfCert,
    w: &BivPoly,
) -> Option<(ParametricPcf, ParametricPcfCert)> {
    if source.a2.is_some() || source.b2.is_some() || w.is_zero() {
        return None;
    }
    let w_prev = w.shift_n(-1).ok()?;
    let w_prev2 = w.shift_n(-2).ok()?;
    let b_plus_w = source.b.add(w);
    let phi = source.a.sub(&w_prev.mul(&b_plus_w).ok()?);
    if phi.is_zero() {
        return None;
    }
    let phi_prev = phi.shift_n(-1).ok()?;
    let src_a_prev = source.a.shift_n(-1).ok()?;

    let rhs_a = src_a_prev.mul(&phi).ok()?;
    let new_a = biv_div_exact(&rhs_a, &phi_prev)?;
    let rhs_b = b_plus_w.mul(&phi_prev).ok()?.sub(&w_prev2.mul(&phi).ok()?);
    let new_b = biv_div_exact(&rhs_b, &phi_prev)?;

    let w0 = w.eval_n_biv(0).ok()?;
    let w1 = w.eval_n_biv(1).ok()?;
    let new_b0 = source.b0.add(&w0);

    let has_n1 = source.a1.is_some() || source.b1.is_some();
    let (a1, b1, a2, b2) = if !has_n1 {
        let phi1 = phi.eval_n_biv(1).ok()?;
        let exp_b1 = source.eval_b_biv(1).ok()?.add(&w1);
        let a1_ov = if phi1.sub(&new_a.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(phi1)
        };
        let b1_ov = if exp_b1.sub(&new_b.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(exp_b1)
        };
        (a1_ov, b1_ov, None, None)
    } else {
        let src_a1 = source.eval_a_biv(1).ok()?;
        let src_b1 = source.eval_b_biv(1).ok()?;
        let phi1 = src_a1.sub(&w0.mul(&src_b1.add(&w1)).ok()?);
        if phi1.is_zero() {
            return None;
        }
        let exp_b1 = src_b1.add(&w1);
        let phi2 = phi.eval_n_biv(2).ok()?;
        let w2 = w.eval_n_biv(2).ok()?;
        let src_b2 = source.eval_b_biv(2).ok()?;
        let rhs_a2 = src_a1.mul(&phi2).ok()?;
        let exp_a2 = biv_div_exact(&rhs_a2, &phi1)?;
        let rhs_b2 = src_b2.add(&w2).mul(&phi1).ok()?.sub(&w0.mul(&phi2).ok()?);
        let exp_b2 = biv_div_exact(&rhs_b2, &phi1)?;

        let a1_ov = if phi1.sub(&new_a.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(phi1)
        };
        let b1_ov = if exp_b1.sub(&new_b.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(exp_b1)
        };
        let a2_ov = if exp_a2.sub(&new_a.eval_n_biv(2).ok()?).is_zero() {
            None
        } else {
            Some(exp_a2)
        };
        let b2_ov = if exp_b2.sub(&new_b.eval_n_biv(2).ok()?).is_zero() {
            None
        } else {
            Some(exp_b2)
        };
        (a1_ov, b1_ov, a2_ov, b2_ov)
    };

    let target = ParametricPcf {
        param: source.param.clone(),
        p_min: source.p_min.clone(),
        b0: new_b0,
        a1,
        b1,
        a2,
        b2,
        a_overrides: Vec::new(),
        b_overrides: Vec::new(),
        a: new_a,
        b: new_b,
    };

    let conv = find_convergence_cert(&target)?;
    let cert = ParametricPcfCert::BauerMuir {
        source: source.clone(),
        source_cert: Box::new(source_cert.clone()),
        w: w.clone(),
        prefix_scales: Vec::new(),
        convergence: conv,
    };
    verify_parametric_pcf(&target, &cert).ok()?;
    Some((target, cert))
}

fn specialize_to_pcf_candidate(
    pcf: &ParametricPcf,
    p_val: i64,
    constant_label: &str,
) -> Option<PcfCandidate> {
    let p_rat = rat(p_val, 1);
    let shift: usize = 3;
    let a_shifted = pcf.a.shift_n(shift as i64).ok()?.eval_p(&p_rat);
    let b_shifted = pcf.b.shift_n(shift as i64).ok()?.eval_p(&p_rat);

    let mut scale = BigInt::one();
    for c in &b_shifted.coeffs {
        scale = scale.lcm(c.denom());
    }
    for c in &a_shifted.coeffs {
        let mut s = BigInt::one();
        while !(&s * &s % c.denom()).is_zero() {
            s += 1;
        }
        scale = scale.lcm(&s);
    }
    let s_rat = BigRational::from_integer(scale);
    let s2_rat = &s_rat * &s_rat;
    let b_desc: Option<Vec<i64>> = b_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();
    let a_desc: Option<Vec<i64>> = a_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s2_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();

    let mut p_prev = BigRational::one();
    let mut p_curr = pcf.eval_b0(&p_rat);
    let mut q_prev = BigRational::zero();
    let mut q_curr = BigRational::one();
    for n in 1..shift {
        let an = pcf.eval_a(n, &p_rat);
        let bn = pcf.eval_b(n, &p_rat);
        let p_next = &bn * &p_curr + &an * &p_prev;
        let q_next = &bn * &q_curr + &an * &q_prev;
        p_prev = p_curr;
        p_curr = p_next;
        q_prev = q_curr;
        q_curr = q_next;
    }
    let a_s = pcf.eval_a(shift, &p_rat);
    let m_rats = [
        &s_rat * &a_s * &q_prev,
        -&s_rat * &a_s * &p_prev,
        -q_curr,
        p_curr,
    ];
    let mut lcm_d = BigInt::one();
    for r in &m_rats {
        lcm_d = lcm_d.lcm(r.denom());
    }
    let mut m_ints: Vec<BigInt> = m_rats
        .iter()
        .map(|r| r.numer() * (&lcm_d / r.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &m_ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    for x in &mut m_ints {
        *x = &*x / &g;
    }
    let mobius = [
        m_ints[0].to_i64()?,
        m_ints[1].to_i64()?,
        m_ints[2].to_i64()?,
        m_ints[3].to_i64()?,
    ];

    Some(PcfCandidate {
        constant: constant_label.to_string(),
        b_desc: b_desc?,
        a_desc: a_desc?,
        mobius,
        b0_override: None,
    })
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

fn build_euler_pcf(
    p_min: BigRational,
    c0: BivPoly,
    u: BivPoly,
    v: BivPoly,
) -> discover::Result<(ParametricPcf, ParametricPcfCert)> {
    let a1 = u.eval_n_biv(1).map_err(|e| format!("{e}"))?;
    let b1 = v.eval_n_biv(1).map_err(|e| format!("{e}"))?;
    let v_prev = v.shift_n(-1).map_err(|e| format!("{e}"))?;
    let a = u.mul(&v_prev).map_err(|e| format!("{e}"))?.neg();
    let b = u.add(&v);
    let a1_ov = if a1
        .sub(&a.eval_n_biv(1).map_err(|e| format!("{e}"))?)
        .is_zero()
    {
        None
    } else {
        Some(a1)
    };
    let b1_ov = if b1
        .sub(&b.eval_n_biv(1).map_err(|e| format!("{e}"))?)
        .is_zero()
    {
        None
    } else {
        Some(b1)
    };
    let pcf = ParametricPcf {
        param: "p".to_string(),
        p_min,
        b0: c0.clone(),
        a1: a1_ov,
        b1: b1_ov,
        a2: None,
        b2: None,
        a_overrides: Vec::new(),
        b_overrides: Vec::new(),
        a,
        b,
    };
    let conv = find_convergence_cert(&pcf).ok_or("failed to certify Euler convergence")?;
    let cert = ParametricPcfCert::EulerDirect {
        c0,
        u,
        v,
        convergence: conv,
    };
    verify_parametric_pcf(&pcf, &cert).map_err(|e| format!("EulerDirect verify failed: {e}"))?;
    Ok((pcf, cert))
}

fn run_target_4_2b_parametric_pcf(registry: &TrackBRegistry) -> discover::Result<Value> {
    struct EulerSourceSpec {
        label: &'static str,
        function_desc: &'static str,
        const_label: &'static str,
        p_min: BigRational,
        c0: BivPoly,
        u: BivPoly,
        v: BivPoly,
    }

    // 1. Test positive-u sources (`4p*arcsin^2(1/(2*sqrt(p)))` and `p*Li_2(1/p)`) honestly:
    //    record exact EulerDirect convergence-profile obstruction diagnostics.
    let mut obstruction_diagnostics: Vec<Value> = Vec::new();
    for &(label, desc, u_rows, v_rows) in &[
        (
            "arcsin_sq_positive",
            "4p * arcsin(1/(2*sqrt(p)))^2 = sum_{k>=0} 2*(k!)^2 / ((2k+2)! * p^k)",
            &[&[][..], &[], &[1i64]][..],
            &[&[0i64, 2][..], &[0, 6], &[0, 4]][..],
        ),
        (
            "dilog_positive_Li2_inv_p",
            "p * Li_2(1/p) = sum_{k>=0} 1 / ((k+1)^2 * p^k)",
            &[&[][..], &[], &[1i64]][..],
            &[&[0i64, 1][..], &[0, 2], &[0, 1]][..],
        ),
    ] {
        let c0 = biv(&[&[1]])?;
        let u = biv(u_rows)?;
        let v = biv(v_rows)?;
        let res = build_euler_pcf(rat(2, 1), c0, u.clone(), v.clone());
        let casoratian = u
            .shift_n(-1)
            .and_then(|um1| um1.mul(&v))
            .and_then(|lhs| {
                v.shift_n(-1)
                    .and_then(|vm1| u.mul(&vm1))
                    .map(|rhs| lhs.sub(&rhs))
            })
            .map(|p| p.to_string())
            .unwrap_or_else(|_| "error".to_string());
        obstruction_diagnostics.push(json!({
            "label": label,
            "function": desc,
            "euler_direct_certified": res.is_ok(),
            "reason": match res {
                Ok(_) => "certified".to_string(),
                Err(e) => format!("EulerDirect rejected ({e}): positive u(n) with deg_n >= 1 yields negative a(n,p) = -u(n)v(n-1) of degree 4 > deg_n(b) = 2, outside WorpitzkyPringsheim / PositiveRatioBound / BauerMuirContraction"),
            },
            "casoratian_u(n-1)v(n)-u(n)v(n-1)": casoratian,
        }));
    }

    // 2. Certified Euler sources (ALL pass `build_euler_pcf` -> `verify_parametric_pcf` over all real p >= 2):
    let sources: Vec<EulerSourceSpec> = vec![
        // Requested #1: sqrt(p)*arctan(1/sqrt(p)) in quadratic form (w(0) = 0 removes a2 sign obstruction!)
        EulerSourceSpec {
            label: "sqrt_p_atan_inv_sqrt_p_quad",
            function_desc: "sqrt(p) * arctan(1/sqrt(p)) = sum_{k>=0} (-1)^k / ((2k+1) * p^k)",
            const_label: "pi",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-2]])?,      // -n*(2n - 1)
            v: biv(&[&[], &[0, 1], &[0, 2]])?, // n*(2n + 1)*p
        },
        // Requested #2: Catalan-type sum_{k>=0} (-1)^k / ((2k+1)^2 * p^k) (gives Catalan G at p=1)
        EulerSourceSpec {
            label: "catalan_p_type",
            function_desc: "sum_{k>=0} (-1)^k / ((2k+1)^2 * p^k) [gives Catalan G at p=1]",
            const_label: "catalan",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[-1], &[4], &[-4]])?,        // -(2n - 1)^2
            v: biv(&[&[0, 1], &[0, 4], &[0, 4]])?, // (2n + 1)^2 * p
        },
        // Requested #3 (alternating twin): 4p * arsinh(1/(2*sqrt(p)))^2
        EulerSourceSpec {
            label: "arsinh_sq_alt",
            function_desc: "4p * arsinh(1/(2*sqrt(p)))^2 = sum_{k>=0} (-1)^k * 2*(k!)^2 / ((2k+2)! * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,           // -n^2
            v: biv(&[&[0, 2], &[0, 6], &[0, 4]])?, // 2*(n+1)*(2n+1)*p
        },
        // Requested #4 (alternating twin): -p * Li_2(-1/p)
        EulerSourceSpec {
            label: "dilog_alt_neg_inv_p",
            function_desc: "-p * Li_2(-1/p) = sum_{k>=0} (-1)^k / ((k+1)^2 * p^k)",
            const_label: "zeta2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,           // -n^2
            v: biv(&[&[0, 1], &[0, 2], &[0, 1]])?, // (n+1)^2 * p
        },
        // New Family 4B-1: Unified q-th root Lerch-atan integral q = 3: int_0^1 dx/(1 + x^3/p)
        EulerSourceSpec {
            label: "cubic_lerch_atan_quad",
            function_desc: "int_0^1 dx / (1 + x^3 / p) = sum_{k>=0} (-1)^k / ((3k+1) * p^k)",
            const_label: "pi",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[2], &[-3]])?,      // -n*(3n - 2)
            v: biv(&[&[], &[0, 1], &[0, 3]])?, // n*(3n + 1)*p
        },
        // New Family 4B-1: Unified q-th root Lerch-atan integral q = 4: int_0^1 dx/(1 + x^4/p)
        EulerSourceSpec {
            label: "quartic_lerch_atan_quad",
            function_desc: "int_0^1 dx / (1 + x^4 / p) = sum_{k>=0} (-1)^k / ((4k+1) * p^k)",
            const_label: "pi",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[3], &[-4]])?,      // -n*(4n - 3)
            v: biv(&[&[], &[0, 1], &[0, 4]])?, // n*(4n + 1)*p
        },
        // New Family 4B-1b: Cubic Lerch companion 2*int_0^1 x dx / (1 + x^3 / p)
        EulerSourceSpec {
            label: "cubic_lerch_x_quad",
            function_desc: "2 * int_0^1 x dx / (1 + x^3 / p) = sum_{k>=0} (-1)^k * 2 / ((3k+2) * p^k)",
            const_label: "pi",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-3]])?,      // -n*(3n - 1)
            v: biv(&[&[], &[0, 2], &[0, 3]])?, // n*(3n + 2)*p
        },
        // New Family 4B-2: Iterated Depth-1 & Depth-2 2F1(1, 1; 5/2; -1/(4p)) (r = 2 companion to Stage 2 r=1!)
        EulerSourceSpec {
            label: "hyper_2f1_1_1_5half_arsinh_r2",
            function_desc: "2F1(1, 1; 5/2; -1/(4p)) = sum_{k>=0} (-1)^k * 6*k!*(k+1)! / ((2k+3)! * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,       // -n^2
            v: biv(&[&[], &[0, 6], &[0, 4]])?, // 2*n*(2n + 3)*p
        },
        // New Family 4B-2: Iterated Depth-1 & Depth-2 2F1(1, 1; 7/2; -1/(4p)) (r = 3!)
        EulerSourceSpec {
            label: "hyper_2f1_1_1_7half_arsinh_r3",
            function_desc: "2F1(1, 1; 7/2; -1/(4p)) = sum_{k>=0} (-1)^k * 60*k!*(k+2)! / ((2k+5)! * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,        // -n^2
            v: biv(&[&[], &[0, 10], &[0, 4]])?, // 2*n*(2n + 5)*p
        },
        // New Family 4B-2: Iterated Depth-1 & Depth-2 2F1(1, 1; 9/2; -1/(4p)) (r = 4!)
        EulerSourceSpec {
            label: "hyper_2f1_1_1_9half_arsinh_r4",
            function_desc: "2F1(1, 1; 9/2; -1/(4p)) = sum_{k>=0} (-1)^k * 840*k!*(k+3)! / ((2k+7)! * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,        // -n^2
            v: biv(&[&[], &[0, 14], &[0, 4]])?, // 2*n*(2n + 7)*p
        },
        // New Family 4B-3: Confluent Hypergeometric Error Function 1F1(1; 3/2; 1/(2p)) = sqrt(pi*p/2)*exp(1/(2p))*erf(1/sqrt(2p))
        EulerSourceSpec {
            label: "confluent_erf_1f1_3half",
            function_desc: "1F1(1; 3/2; 1/(2p)) = sqrt(pi*p/2) * exp(1/(2p)) * erf(1/sqrt(2p))",
            const_label: "e",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[1]])?,             // 1
            v: biv(&[&[0, 1], &[0, 2]])?, // (2n + 1)*p
        },
        // New Family 4B-3b: Confluent Incomplete Gamma 1F1(1; 2; 1/p) = p*(exp(1/p) - 1)
        EulerSourceSpec {
            label: "confluent_exp_m1_1f1_2",
            function_desc: "1F1(1; 2; 1/p) = p * (exp(1/p) - 1) = sum_{k>=0} 1 / ((k+1)! * p^k)",
            const_label: "e",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[1]])?,             // 1
            v: biv(&[&[0, 1], &[0, 1]])?, // (n + 1)*p
        },
        // New Family 4B-4: Quadratic-modifier algebraic roots (1+1/p)^(-1/2) and (1+1/p)^(-1/3)
        EulerSourceSpec {
            label: "inv_sqrt_1_plus_inv_p_quad",
            function_desc: "(1 + 1/p)^(-1/2) = sum_{k>=0} (-1)^k * C(2k,k) / (4^k * p^k)",
            const_label: "sqrt2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[1], &[-2]])?,  // -n*(2n - 1)
            v: biv(&[&[], &[], &[0, 2]])?, // 2*n^2 * p
        },
        EulerSourceSpec {
            label: "inv_cbrt_1_plus_inv_p_quad",
            function_desc: "(1 + 1/p)^(-1/3) = sum_{k>=0} (-1)^k * (1/3)_k / (k! * p^k)",
            const_label: "cbrt2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[2], &[-3]])?,  // -n*(3n - 2)
            v: biv(&[&[], &[], &[0, 3]])?, // 3*n^2 * p
        },
    ];

    // Full exact modifier grid: w(n, p) = c_0 + c_1*n + c_2*n^2 with |c_i| <= 4 (728 non-zero modifiers).
    let mut modifier_pool: Vec<BivPoly> = Vec::new();
    for c0 in -4..=4i64 {
        for c1 in -4..=4i64 {
            for c2 in -4..=4i64 {
                if c0 == 0 && c1 == 0 && c2 == 0 {
                    continue;
                }
                if let Ok(w) = BivPoly::from_i64_grid(&[&[c0], &[c1], &[c2]]) {
                    modifier_pool.push(w);
                }
            }
        }
    }

    let mut verified_families: Vec<Value> = Vec::new();
    let mut zero_hit_obstructions: Vec<Value> = Vec::new();
    let mut total_modifiers_tested = 0usize;
    let mut total_bm_verified = 0usize;
    let mut total_mutations_rejected = 0usize;
    let mut total_registry_checked = 0usize;
    let mut total_registry_no_match = 0usize;

    let p_points = [2i64, 3, 5, 10];

    for spec in &sources {
        let (euler_pcf, euler_cert) = build_euler_pcf(
            spec.p_min.clone(),
            spec.c0.clone(),
            spec.u.clone(),
            spec.v.clone(),
        )
        .map_err(|e| format!("source '{}' failed: {e}", spec.label))?;

        let refs: Vec<(i64, BigRational, f64)> = p_points
            .iter()
            .map(|&pv| {
                let pr = rat(pv, 1);
                let ref_val = eval_euler_series(&spec.c0, &spec.u, &spec.v, &pr, 80);
                let src_conv = euler_pcf
                    .convergent_at(&pr, 20)
                    .unwrap_or_else(BigRational::zero);
                let src_digits = approx_log10_abs(&(src_conv - &ref_val))
                    .map(|l| -l)
                    .unwrap_or(999.0);
                (pv, ref_val, src_digits)
            })
            .collect();

        // Depth-1 scan over all 728 quadratic modifiers.
        let mut depth1_hits: Vec<(BivPoly, ParametricPcf, ParametricPcfCert)> = Vec::new();
        for w in &modifier_pool {
            total_modifiers_tested += 1;
            if let Some((tgt, cert)) = try_bauer_muir_step(&euler_pcf, &euler_cert, w)
                && (tgt.a != euler_pcf.a || tgt.b != euler_pcf.b)
            {
                depth1_hits.push((w.clone(), tgt, cert));
            }
        }

        if depth1_hits.is_empty() {
            let casoratian = spec
                .u
                .shift_n(-1)
                .and_then(|um1| um1.mul(&spec.v))
                .and_then(|lhs| {
                    spec.v
                        .shift_n(-1)
                        .and_then(|vm1| spec.u.mul(&vm1))
                        .map(|rhs| lhs.sub(&rhs))
                })
                .map(|p| p.to_string())
                .unwrap_or_else(|_| "error".to_string());
            zero_hit_obstructions.push(json!({
                "source_label": spec.label,
                "function": spec.function_desc,
                "modifiers_tested": modifier_pool.len(),
                "depth1_survivors": 0,
                "casoratian_u(n-1)v(n)-u(n)v(n-1)": casoratian,
                "verdict": "exact_zero_hits_in_quadratic_grid_abs_le_4",
            }));
            continue;
        }

        // Depth-2 and Depth-3 scan on every Depth-1 survivor with `a2.is_none() && b2.is_none()`.
        let mut all_chains: Vec<(usize, Vec<BivPoly>, ParametricPcf, ParametricPcfCert)> =
            Vec::new();
        for (w1, pcf1, cert1) in &depth1_hits {
            all_chains.push((1, vec![w1.clone()], pcf1.clone(), cert1.clone()));
            if pcf1.a2.is_none() && pcf1.b2.is_none() {
                for w2 in &modifier_pool {
                    total_modifiers_tested += 1;
                    if let Some((pcf2, cert2)) = try_bauer_muir_step(pcf1, cert1, w2)
                        && (pcf2.a != pcf1.a || pcf2.b != pcf1.b)
                    {
                        all_chains.push((
                            2,
                            vec![w1.clone(), w2.clone()],
                            pcf2.clone(),
                            cert2.clone(),
                        ));
                        if pcf2.a2.is_none() && pcf2.b2.is_none() {
                            for w3 in &modifier_pool {
                                total_modifiers_tested += 1;
                                if let Some((pcf3, cert3)) = try_bauer_muir_step(&pcf2, &cert2, w3)
                                    && (pcf3.a != pcf2.a || pcf3.b != pcf2.b)
                                {
                                    all_chains.push((
                                        3,
                                        vec![w1.clone(), w2.clone(), w3.clone()],
                                        pcf3,
                                        cert3,
                                    ));
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }

        // Deduplicate by (b0, a, b) and keep strictly faster survivors (heuristic f64 filter only;
        // every accepted proof is 100% exact BigRational via verify_parametric_pcf).
        let mut seen_ab: BTreeSet<(String, String, String)> = BTreeSet::new();
        let mut best_for_source: Vec<Value> = Vec::new();
        for (depth, ws, tgt, cert) in all_chains {
            let key = (tgt.b0.to_string(), tgt.a.to_string(), tgt.b.to_string());
            if !seen_ab.insert(key) {
                continue;
            }
            let mut strictly_faster_all = true;
            let mut speed_rows = Vec::new();
            for (pv, ref_val, src_digits) in &refs {
                let pr = rat(*pv, 1);
                let Some(tgt_conv) = tgt.convergent_at(&pr, 20) else {
                    strictly_faster_all = false;
                    break;
                };
                let tgt_digits = approx_log10_abs(&(tgt_conv - ref_val))
                    .map(|l| -l)
                    .unwrap_or(999.0);
                let gain = tgt_digits - *src_digits;
                if gain <= 0.15 {
                    strictly_faster_all = false;
                    break;
                }
                speed_rows.push(json!({
                    "p": pv,
                    "source_digits_N20": format!("{src_digits:.2}"),
                    "target_digits_N20": format!("{tgt_digits:.2}"),
                    "gain_digits_N20": format!("+{gain:.2}"),
                }));
            }
            if !strictly_faster_all {
                continue;
            }

            // 4 negative mutation checks per survivor.
            let mut mut_rej = 0usize;
            let mut m1 = tgt.clone();
            m1.b0 = m1.b0.add(&BivPoly::one());
            if verify_parametric_pcf(&m1, &cert).is_err() {
                mut_rej += 1;
            }
            let mut m2 = tgt.clone();
            m2.a = m2.a.add(&BivPoly::one());
            if verify_parametric_pcf(&m2, &cert).is_err() {
                mut_rej += 1;
            }
            let mut m3 = tgt.clone();
            m3.b = m3.b.add(&BivPoly::one());
            if verify_parametric_pcf(&m3, &cert).is_err() {
                mut_rej += 1;
            }
            let mut m4 = tgt.clone();
            m4.p_min = rat(-10, 1);
            if verify_parametric_pcf(&m4, &cert).is_err() {
                mut_rej += 1;
            }
            if mut_rej != 4 {
                return Err(format!("PCF mutation accepted on {}", spec.label).into());
            }
            total_mutations_rejected += mut_rej;
            total_bm_verified += 1;

            // Registry deduplication at p in {2, 3, 5, 10}.
            let mut reg_verdicts = Vec::new();
            for &pv in &p_points {
                total_registry_checked += 1;
                let verdict_str =
                    if let Some(cand) = specialize_to_pcf_candidate(&tgt, pv, spec.const_label) {
                        match registry.classify_pcf(&cand) {
                            PcfDedupeVerdict::NoMatchWithinBounds { .. } => {
                                total_registry_no_match += 1;
                                "no_match_within_bounds".to_string()
                            }
                            PcfDedupeVerdict::KnownEquivalent {
                                class_id, source, ..
                            } => format!("known_equivalent(class={class_id}, source={source})"),
                            PcfDedupeVerdict::UncertifiedTail => "uncertified_tail".to_string(),
                        }
                    } else {
                        "specialization_overflow".to_string()
                    };
                reg_verdicts.push(json!({ "p": pv, "verdict": verdict_str }));
            }

            best_for_source.push(json!({
                "depth": depth,
                "modifiers": ws.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "b0": tgt.b0.to_string(),
                "a1": tgt.a1.as_ref().map(ToString::to_string),
                "b1": tgt.b1.as_ref().map(ToString::to_string),
                "a2": tgt.a2.as_ref().map(ToString::to_string),
                "b2": tgt.b2.as_ref().map(ToString::to_string),
                "a": tgt.a.to_string(),
                "b": tgt.b.to_string(),
                "convergence_cert": format!("{:?}", cert.convergence()),
                "speedup_N20": speed_rows,
                "registry_dedupe": reg_verdicts,
                "mutations_rejected": mut_rej,
            }));
        }

        if !best_for_source.is_empty() {
            verified_families.push(json!({
                "source_label": spec.label,
                "function": spec.function_desc,
                "p_min": spec.p_min.to_string(),
                "survivors": best_for_source,
            }));
        }
    }

    // Algebraic check of the Depth-3 recurrence `w_3(n) = n^2 - 4n` on the 2F1(1,1; r+1/2; -1/(4p))
    // hierarchy (`r in 1..=4`), demonstrating the exact polynomial tail AND explaining why
    // `verify::pcf::parametric::BauerMuir` caps recursion at Depth 2 due to `a2`/`b2` overrides.
    let mut depth3_algebraic_tails = Vec::new();
    for r in 1..=4i64 {
        let n_b = BivPoly::var_n();
        let p_b = BivPoly::var_p();
        let a_d2_exact = n_b
            .mul(&p_b)
            .and_then(|x| x.mul(&n_b.sub(&BivPoly::from_i64(1))))
            .and_then(|x| x.mul(&n_b.sub(&BivPoly::from_i64(2))))
            .and_then(|x| x.mul(&n_b.scale(&rat(2, 1)).add(&BivPoly::from_i64(2 * r - 7))))
            .map(|x| x.scale(&rat(2, 1)))
            .map_err(|e| format!("{e}"))?;
        let lin_term = n_b
            .mul(&p_b.scale(&rat(4 * r - 2, 1)).add(&BivPoly::from_i64(4)))
            .map_err(|e| format!("{e}"))?;
        let b_d2_exact = n_b
            .mul(&n_b)
            .and_then(|n2| n2.mul(&p_b.scale(&rat(4, 1)).sub(&BivPoly::one())))
            .map(|x| x.add(&lin_term))
            .map_err(|e| format!("{e}"))?;
        let w3 = BivPoly::from_i64_grid(&[&[], &[-4], &[1]]).map_err(|e| format!("{e}"))?;
        let w3_m1 = w3.shift_n(-1).map_err(|e| format!("{e}"))?;
        let w3_m2 = w3.shift_n(-2).map_err(|e| format!("{e}"))?;
        let b_plus_w3 = b_d2_exact.add(&w3);
        let phi3 = a_d2_exact.sub(&w3_m1.mul(&b_plus_w3).map_err(|e| format!("{e}"))?);
        let phi3_m1 = phi3.shift_n(-1).map_err(|e| format!("{e}"))?;
        let a_d2_m1 = a_d2_exact.shift_n(-1).map_err(|e| format!("{e}"))?;
        let a_d3 = biv_div_exact(&a_d2_m1.mul(&phi3).map_err(|e| format!("{e}"))?, &phi3_m1)
            .ok_or("depth-3 exact division failed for a")?;
        let b_d3 = biv_div_exact(
            &b_plus_w3
                .mul(&phi3_m1)
                .map_err(|e| format!("{e}"))?
                .sub(&w3_m2.mul(&phi3).map_err(|e| format!("{e}"))?),
            &phi3_m1,
        )
        .ok_or("depth-3 exact division failed for b")?;
        depth3_algebraic_tails.push(json!({
            "r": r,
            "w3": w3.to_string(),
            "phi3": phi3.to_string(),
            "a_depth3_tail": a_d3.to_string(),
            "b_depth3_tail": b_d3.to_string(),
            "verifier_status": "algebraic_tail_checked_only (verify::pcf::parametric::BauerMuir rejects source.a2/b2 overrides at Depth 2 -> Depth 3)",
        }));
    }

    Ok(json!({
        "target": "Target 4.2B: New Iterated Bauer-Muir Parametric PCF Hierarchies",
        "evidence_level": "proved (under verify::pcf::parametric profile over all real p >= 2)",
        "modifiers_tested": total_modifiers_tested,
        "parametric_pcfs_verified": total_bm_verified,
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "registry_specializations_checked": total_registry_checked,
        "registry_no_match_within_bounds": total_registry_no_match,
        "positive_u_euler_obstructions": obstruction_diagnostics,
        "quadratic_grid_zero_hit_obstructions": zero_hit_obstructions,
        "verified_families": verified_families,
        "depth3_algebraic_tail_extensions": depth3_algebraic_tails,
    }))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let registry = TrackBRegistry::load_default(&cli.root)?;

    let t41 = run_target_4_1_deformed_wz()?;
    let t42a = run_target_4_2a_symbolic_fuss_catalan(&registry)?;
    let t42b = run_target_4_2b_parametric_pcf(&registry)?;

    let report = json!({
        "milestone": "M4 - Stage 4 (Track B Higher-Order Deformed Series & Multi-Parameter PCFs)",
        "registry_summary": {
            "series_records": registry.records().len(),
            "basis_pivots": registry.basis_rank(),
            "lift_laws": registry.lift_laws().len(),
            "pcf_classes": registry.pcf_classes().len(),
        },
        "target_4_1": t41,
        "target_4_2a": t42a,
        "target_4_2b": t42b,
    });

    if cli.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| format!("{e}"))?
        );
    } else {
        println!("=== Milestone M4 Stage 4 Summary ===");
        println!(
            "Target 4.1  (2D Deformed WZ):       wz_certs={}, goals={}, mutations_rejected={} (0 accepted)",
            report["target_4_1"]["wz_certs_verified"],
            report["target_4_1"]["harmonic_goals_verified"],
            report["target_4_1"]["mutations_rejected"],
        );
        println!(
            "Target 4.2A (Symbolic-j Fuss-Cat):  l0_certs={}, residue_checks={}, lift_certs={}, intervals_1e24={}, mutations_rejected={} (0 accepted)",
            report["target_4_2a"]["l0_poly_certs_verified"],
            report["target_4_2a"]["residue_formula_checks_d1_to_4_j2_to_12"],
            report["target_4_2a"]["lift_certs_verified_j2_to_12"],
            report["target_4_2a"]["interval_checks_1e24_passed"],
            report["target_4_2a"]["l0_mutations_rejected"]
                .as_u64()
                .unwrap_or(0)
                + report["target_4_2a"]["lift_mutations_rejected"]
                    .as_u64()
                    .unwrap_or(0),
        );
        println!(
            "Target 4.2B (Bauer-Muir PCFs):      modifiers_tested={}, verified={}, registry_no_match={}/{}, mutations_rejected={} (0 accepted)",
            report["target_4_2b"]["modifiers_tested"],
            report["target_4_2b"]["parametric_pcfs_verified"],
            report["target_4_2b"]["registry_no_match_within_bounds"],
            report["target_4_2b"]["registry_specializations_checked"],
            report["target_4_2b"]["mutations_rejected"],
        );
        println!("\nRun with --json for the complete structured output.");
    }

    Ok(())
}
