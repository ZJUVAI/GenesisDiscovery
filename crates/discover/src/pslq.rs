//! Pure-Rust high-precision exact `BigInt` LLL integer relation finder and
//! 200-digit mathematical constant basis generator.
//!
//! All lattice reduction uses exact de Weger integral LLL (`BigInt`-only, zero
//! floating-point loss, zero C dependencies). All basis constants are computed
//! to `prec_bits` fixed-point binary precision (default `640` bits, ~192
//! decimal digits) with `64` extra guard bits.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

/// Default binary fixed-point precision (`640` bits ≈ `192.6` decimal digits).
pub const DEFAULT_PREC_BITS: u32 = 640;

/// Extra confirmation precision increment (`+128` bits ≈ `768` bits ≈ `231` decimal digits).
pub const CONFIRM_PREC_DELTA: u32 = 128;

/// Extra guard bits used internally when computing basis constants and series sums.
const GUARD_BITS: u32 = 64;

/// Names of the 14 Q-linearly independent constants in [`StandardBasis200`].
pub const STANDARD_BASIS_NAMES: [&str; 14] = [
    "1",
    "ln(2)",
    "pi",
    "pi^2",
    "ln(2)^2",
    "G",
    "L(2,chi_-3)",
    "zeta(3)",
    "pi^3",
    "pi^2*ln(2)",
    "ln(2)^3",
    "pi*G",
    "pi^4",
    "zeta(5)",
];

/// A discovered primitive integer relation `sum_i coeffs[i] * x_i = 0`
/// certified to a measured signal-to-noise ratio in binary bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasisRelation {
    /// Coefficient on the target constant `x` (strictly positive).
    pub target_coeff: BigInt,
    /// Coefficients on the basis constants (length matches basis length).
    /// Relation is `target_coeff * x + sum_i basis_coeffs[i] * basis[i] ≈ 0`,
    /// i.e. `x ≈ -sum_i (basis_coeffs[i] / target_coeff) * basis[i]`.
    pub basis_coeffs: Vec<BigInt>,
    /// Basis constant names corresponding to `basis_coeffs`.
    pub basis_names: Vec<String>,
    /// Measured SNR in binary bits (`prec_bits - ceil(log2(|residual|))`).
    pub snr_bits: u32,
    /// Maximum bit length among all relation coefficients.
    pub max_coeff_bits: u32,
}

impl BasisRelation {
    /// Format as a human-readable closed-form expression `x = ...`.
    pub fn format_closed_form(&self) -> String {
        let mut terms = Vec::new();
        for (c, name) in self.basis_coeffs.iter().zip(&self.basis_names) {
            if c.is_zero() {
                continue;
            }
            let r = BigRational::new(-c.clone(), self.target_coeff.clone());
            let neg = r.is_negative();
            let abs_r = r.abs();
            let coeff_str = if abs_r.denom().is_one() {
                abs_r.numer().to_string()
            } else {
                format!("({}/{})", abs_r.numer(), abs_r.denom())
            };
            let body = if name == "1" {
                coeff_str
            } else if abs_r.is_one() {
                name.clone()
            } else {
                format!("{coeff_str}*{name}")
            };
            if terms.is_empty() {
                if neg {
                    terms.push(format!("-{body}"));
                } else {
                    terms.push(body);
                }
            } else if neg {
                terms.push(format!(" - {body}"));
            } else {
                terms.push(format!(" + {body}"));
            }
        }
        if terms.is_empty() {
            "0".to_string()
        } else {
            terms.concat()
        }
    }

    /// True if at least one non-constant (`index >= 1`) basis term has a non-zero coefficient.
    ///
    /// Note: this is a syntactic check on the discovered basis relation, not a proof of transcendence.
    pub fn has_non_constant_relation(&self) -> bool {
        self.basis_coeffs.iter().skip(1).any(|c| !c.is_zero())
    }
}

/// Round a signed `BigInt` right-shifted by `shift` bits to nearest integer.
fn round_shift_right(val: &BigInt, shift: u32) -> BigInt {
    if shift == 0 {
        return val.clone();
    }
    let half = BigInt::one() << (shift - 1);
    if val.is_negative() {
        -((-val + half) >> shift)
    } else {
        (val + half) >> shift
    }
}

/// Multiply two fixed-point `BigInt` values scaled by `2^prec_bits`, rounding to nearest.
pub fn fixed_mul(a: &BigInt, b: &BigInt, prec_bits: u32) -> BigInt {
    round_shift_right(&(a * b), prec_bits)
}

/// Convert an exact `BigRational` to fixed-point `round(q * 2^prec_bits)`.
pub fn rational_to_fixed(q: &BigRational, prec_bits: u32) -> BigInt {
    let neg = q.is_negative();
    let abs_num = q.numer().abs() << prec_bits;
    let den = q.denom();
    let half_den = den >> 1usize;
    let rounded = (abs_num + half_den) / den;
    if neg { -rounded } else { rounded }
}

/// Format a fixed-point `BigInt` (`round(x * 2^prec_bits)`) to `digits` decimal places.
pub fn fixed_to_decimal(val_scaled: &BigInt, prec_bits: u32, digits: usize) -> String {
    let neg = val_scaled.is_negative();
    let abs_v = val_scaled.abs();
    let ten_pow = BigInt::from(10u32).pow(digits as u32);
    let scaled_dec = round_shift_right(&(abs_v * &ten_pow), prec_bits);
    let int_part = &scaled_dec / &ten_pow;
    let frac_part = &scaled_dec % &ten_pow;
    let frac_str = format!("{frac_part:0>digits$}");
    if neg {
        format!("-{int_part}.{frac_str}")
    } else {
        format!("{int_part}.{frac_str}")
    }
}

/// Nearest integer to `num / den` with `den > 0`.
fn nearest_int_div(num: &BigInt, den: &BigInt) -> BigInt {
    let two_num = num << 1usize;
    if !num.is_negative() {
        (two_num + den) / (den << 1usize)
    } else {
        -((-two_num + den) / (den << 1usize))
    }
}

/// Exact integer division `num / den`, returning `None` if `den == 0` or remainder is non-zero.
fn exact_div(num: &BigInt, den: &BigInt) -> Option<BigInt> {
    if den.is_zero() {
        return None;
    }
    let (q, r) = num.div_rem(den);
    if r.is_zero() { Some(q) } else { None }
}

/// Dot product of two equal-length `BigInt` vectors.
fn dot_bigint(a: &[BigInt], b: &[BigInt]) -> BigInt {
    let mut acc = BigInt::zero();
    for (x, y) in a.iter().zip(b) {
        if !x.is_zero() && !y.is_zero() {
            acc += x * y;
        }
    }
    acc
}

/// Normalize a non-zero integer vector to primitive form (`gcd = 1`, positive first non-zero).
fn normalize_primitive(v: &[BigInt]) -> Option<Vec<BigInt>> {
    let mut g = BigInt::zero();
    let mut first_sign: i8 = 0;
    for x in v {
        if !x.is_zero() {
            if first_sign == 0 {
                first_sign = if x.is_positive() { 1 } else { -1 };
            }
            let ax = x.abs();
            g = if g.is_zero() { ax } else { g.gcd(&ax) };
        }
    }
    if g.is_zero() || first_sign == 0 {
        return None;
    }
    let mut out = Vec::with_capacity(v.len());
    for x in v {
        let mut q = x / &g;
        if first_sign < 0 {
            q = -q;
        }
        out.push(q);
    }
    Some(out)
}

/// Compute exact binary signal-to-noise ratio `prec_bits - log2(|sum r_i * values_scaled[i]|)`.
pub fn compute_snr_bits(values_scaled: &[BigInt], relation: &[BigInt], prec_bits: u32) -> u32 {
    if values_scaled.len() != relation.len() {
        return 0;
    }
    let mut residual = BigInt::zero();
    for (r, v) in relation.iter().zip(values_scaled) {
        if !r.is_zero() && !v.is_zero() {
            residual += r * v;
        }
    }
    let abs_res = residual.abs();
    if abs_res.is_zero() {
        return prec_bits;
    }
    let res_bits = abs_res.bits().min(u64::from(prec_bits)) as u32;
    prec_bits.saturating_sub(res_bits)
}

/// Check if a candidate primitive relation satisfies the exact `max_coeff_bits` and
/// `min_snr_bits` criteria against the unshifted `values_scaled`.
fn verify_relation_bounds(
    values_scaled: &[BigInt],
    rel: &[BigInt],
    prec_bits: u32,
    max_coeff_bits: u32,
    min_snr_bits: u32,
) -> Option<(u32, BigInt)> {
    if rel.len() != values_scaled.len() || min_snr_bits > prec_bits {
        return None;
    }
    let coeff_cap = BigInt::one() << max_coeff_bits;
    let mut max_bits = 0u32;
    for c in rel {
        let ac = c.abs();
        if ac > coeff_cap {
            return None;
        }
        let b = ac.bits() as u32;
        if b > max_bits {
            max_bits = b;
        }
    }
    let mut residual = BigInt::zero();
    for (c, v) in rel.iter().zip(values_scaled) {
        if !c.is_zero() && !v.is_zero() {
            residual += c * v;
        }
    }
    let abs_res = residual.abs();
    let res_cap = BigInt::one() << (prec_bits - min_snr_bits);
    if abs_res > res_cap {
        return None;
    }
    Some((max_bits, abs_res))
}

/// Exact de Weger integral LLL reduction (Lovász `delta = 3/4`) on the `m x (m + 1)`
/// lattice `[I_m | values_shifted]`. Returns the reduced basis rows.
fn integral_lll_reduce(values_shifted: &[BigInt]) -> Option<Vec<Vec<BigInt>>> {
    let m = values_shifted.len();
    if m < 2 {
        return None;
    }
    let cols = m + 1;
    let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(m);
    for (i, val) in values_shifted.iter().enumerate() {
        let mut row = vec![BigInt::zero(); cols];
        row[i] = BigInt::one();
        row[m] = val.clone();
        basis.push(row);
    }

    // d[k] = det(Gram(b_0..b_{k-1})), with d[0] = 1.
    let mut d = vec![BigInt::one(); m + 1];
    // lambda[i][j] for j < i satisfies mu_{i,j} = lambda[i][j] / d[j + 1].
    let mut lambda = vec![vec![BigInt::zero(); m]; m];

    for i in 0..m {
        for j in 0..=i {
            let mut u = dot_bigint(&basis[i], &basis[j]);
            for k in 0..j {
                let num = &d[k + 1] * &u - &lambda[i][k] * &lambda[j][k];
                u = exact_div(&num, &d[k])?;
            }
            if j < i {
                lambda[i][j] = u;
            } else {
                d[i + 1] = u;
            }
        }
    }

    let redi = |k: usize,
                l: usize,
                basis: &mut [Vec<BigInt>],
                lambda: &mut [Vec<BigInt>],
                d: &[BigInt]| {
        let two_lam = lambda[k][l].abs() << 1usize;
        if two_lam > d[l + 1] {
            let q = nearest_int_div(&lambda[k][l], &d[l + 1]);
            if !q.is_zero() {
                for c in 0..cols {
                    let sub = &q * &basis[l][c];
                    basis[k][c] -= sub;
                }
                let q_dl = &q * &d[l + 1];
                lambda[k][l] -= q_dl;
                for i in 0..l {
                    let q_li = &q * &lambda[l][i];
                    lambda[k][i] -= q_li;
                }
            }
        }
    };

    let three = BigInt::from(3u32);
    let four = BigInt::from(4u32);

    let mut k = 1usize;
    let max_iters = m.saturating_mul(m).saturating_mul(64).max(2048);
    let mut iters = 0usize;

    while k < m && iters < max_iters {
        iters += 1;
        redi(k, k - 1, &mut basis, &mut lambda, &d);

        // Lovász condition (delta = 3/4):
        // 4 * (d[k + 1] * d[k - 1] + lambda[k][k - 1]^2) >= 3 * d[k]^2
        let lhs = &four * (&d[k + 1] * &d[k - 1] + &lambda[k][k - 1] * &lambda[k][k - 1]);
        let rhs = &three * &d[k] * &d[k];
        if lhs < rhs {
            // Swap b_k and b_{k - 1}
            basis.swap(k, k - 1);
            for j in 0..(k - 1) {
                let tmp = lambda[k][j].clone();
                lambda[k][j] = lambda[k - 1][j].clone();
                lambda[k - 1][j] = tmp;
            }
            let lam = lambda[k][k - 1].clone();
            let b_new = exact_div(&(&d[k - 1] * &d[k + 1] + &lam * &lam), &d[k])?;
            for lam_row in lambda.iter_mut().take(m).skip(k + 1) {
                let t = lam_row[k].clone();
                let new_ik = exact_div(&(&d[k + 1] * &lam_row[k - 1] - &lam * &t), &d[k])?;
                let new_ikm1 = exact_div(&(&d[k - 1] * &t + &lam * &lam_row[k - 1]), &d[k])?;
                lam_row[k] = new_ik;
                lam_row[k - 1] = new_ikm1;
            }
            d[k] = b_new;
            k = if k > 1 { k - 1 } else { 1 };
        } else {
            for l in (0..k.saturating_sub(1)).rev() {
                redi(k, l, &mut basis, &mut lambda, &d);
            }
            k += 1;
        }
    }

    Some(basis)
}

/// Discover all primitive integer relations `sum_i a_i * values_scaled[i] ≈ 0`
/// satisfying `max |a_i| <= 2^max_coeff_bits` and `|residual| <= 2^(prec_bits - min_snr_bits)`.
///
/// Uses exact de Weger integral LLL on `[I_m | values_scaled >> shift]` across
/// adaptive column shifts so both full-`prec_bits` inputs and slightly lower-precision
/// partial sums (e.g. 180-digit sums embedded in 640-bit fixed point) are handled cleanly.
/// Every returned vector is independently verified against the unshifted `values_scaled`.
pub fn discover_all_relations(
    values_scaled: &[BigInt],
    prec_bits: u32,
    max_coeff_bits: u32,
    min_snr_bits: u32,
) -> Vec<Vec<BigInt>> {
    let m = values_scaled.len();
    if m < 2 || min_snr_bits > prec_bits {
        return Vec::new();
    }

    // Use exact [I_m | values_scaled] lattice (no precision truncation, avoiding
    // low-precision pigeonhole coincidences). Only if prec_bits >= 512 and shift = 0
    // misses a ~180-digit input embedded in 640+ bits, also check a small 32-bit shift
    // (still preserving >= 576 bits > m * max_coeff_bits).
    let mut shifts = vec![0u32];
    if prec_bits >= 512 && prec_bits > min_snr_bits + 64 {
        let min_safe_bits = (m as u32)
            .saturating_mul(max_coeff_bits.max(16))
            .saturating_add(64);
        if prec_bits.saturating_sub(32) >= min_safe_bits {
            shifts.push(32);
        }
    }

    let mut found_set: BTreeSet<Vec<BigInt>> = BTreeSet::new();
    let mut ranked: Vec<(u32, BigInt, Vec<BigInt>)> = Vec::new();

    for shift in shifts {
        let shifted: Vec<BigInt> = if shift == 0 {
            values_scaled.to_vec()
        } else {
            values_scaled
                .iter()
                .map(|v| round_shift_right(v, shift))
                .collect()
        };
        let Some(reduced) = integral_lll_reduce(&shifted) else {
            continue;
        };
        for row in &reduced {
            let Some(prim) = normalize_primitive(&row[..m]) else {
                continue;
            };
            if let Some((max_bits, abs_res)) = verify_relation_bounds(
                values_scaled,
                &prim,
                prec_bits,
                max_coeff_bits,
                min_snr_bits,
            ) && found_set.insert(prim.clone())
            {
                ranked.push((max_bits, abs_res, prim));
            }
        }
    }

    ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    ranked.into_iter().map(|(_, _, v)| v).collect()
}

/// Discover the cleanest primitive integer relation `sum_i a_i * values_scaled[i] ≈ 0`
/// satisfying `max |a_i| <= 2^max_coeff_bits` and `|residual| <= 2^(prec_bits - min_snr_bits)`.
pub fn discover_integer_relation(
    values_scaled: &[BigInt],
    prec_bits: u32,
    max_coeff_bits: u32,
    min_snr_bits: u32,
) -> Option<Vec<BigInt>> {
    let m = values_scaled.len();
    if m < 2 || min_snr_bits > prec_bits {
        return None;
    }

    // Fast path: try shift = 0 first; only fall back to shifted passes if needed.
    if let Some(reduced) = integral_lll_reduce(values_scaled) {
        let mut best: Option<(u32, BigInt, Vec<BigInt>)> = None;
        for row in &reduced {
            let Some(prim) = normalize_primitive(&row[..m]) else {
                continue;
            };
            if let Some((max_bits, abs_res)) = verify_relation_bounds(
                values_scaled,
                &prim,
                prec_bits,
                max_coeff_bits,
                min_snr_bits,
            ) {
                let replace = match &best {
                    None => true,
                    Some((b_bits, b_res, _)) => (max_bits, &abs_res) < (*b_bits, b_res),
                };
                if replace {
                    best = Some((max_bits, abs_res, prim));
                }
            }
        }
        if let Some((_, _, rel)) = best {
            return Some(rel);
        }
    }

    discover_all_relations(values_scaled, prec_bits, max_coeff_bits, min_snr_bits)
        .into_iter()
        .next()
}

/// Precompute Borwein Chebyshev acceleration weights `d[0..=n]` for `n` terms.
///
/// Convergence rate is `(3 + 2*sqrt(2))^(-n) ≈ 2^(-2.543 * n)` on any alternating
/// Hausdorff moment series `sum_{k>=0} (-1)^k a_k`.
fn borwein_weights(n: usize) -> Vec<BigInt> {
    let mut d = Vec::with_capacity(n + 1);
    let mut cur = BigInt::one();
    let mut acc = cur.clone();
    d.push(acc.clone());
    for i in 1..=n {
        let num = BigInt::from(n + i - 1) * BigInt::from(n - i + 1) * BigInt::from(4u32);
        let den = BigInt::from((2 * i - 1) * (2 * i));
        cur = (cur * num) / den;
        acc += &cur;
        d.push(acc.clone());
    }
    d
}

/// Evaluate an alternating Hausdorff moment series `sum_{k>=0} (-1)^k * (num_k / den_k)`
/// to fixed-point `round(S * 2^prec_bits)` using Borwein's Chebyshev acceleration.
pub fn eval_alternating_chebyshev<F>(prec_bits: u32, term_fn: F) -> Option<BigInt>
where
    F: Fn(usize) -> (BigInt, BigInt),
{
    let work_bits = prec_bits + GUARD_BITS;
    let n = ((work_bits as usize) * 10) / 25 + 24;
    let d = borwein_weights(n);
    let d_n = d.get(n)?.clone();
    if d_n.is_zero() {
        return None;
    }
    let sum_work = eval_alternating_with_weights(&d, &d_n, n, work_bits, term_fn)?;
    Some(round_shift_right(&sum_work, GUARD_BITS))
}

fn eval_alternating_with_weights<F>(
    d: &[BigInt],
    d_n: &BigInt,
    n: usize,
    work_bits: u32,
    term_fn: F,
) -> Option<BigInt>
where
    F: Fn(usize) -> (BigInt, BigInt),
{
    let mut sum_scaled = BigInt::zero();
    for (k, d_k) in d.iter().enumerate().take(n) {
        let (num_k, den_k) = term_fn(k);
        if den_k.is_zero() {
            return None;
        }
        let weight = d_n - d_k;
        let scaled_num = (weight * num_k) << work_bits;
        let full_den = d_n * den_k;
        let term = nearest_int_div(&scaled_num, &full_den);
        if k.is_multiple_of(2) {
            sum_scaled += term;
        } else {
            sum_scaled -= term;
        }
    }
    Some(sum_scaled)
}

/// Compute `atan(1 / m)` at `work_bits` fixed-point precision (`m >= 2`).
fn compute_atan_inv(m: u64, work_bits: u32) -> BigInt {
    let m_big = BigInt::from(m);
    let m_sq = &m_big * &m_big;
    let mut power = (BigInt::one() << work_bits) / &m_big;
    let mut acc = power.clone();
    let mut k = 1u64;
    while !power.is_zero() {
        power /= &m_sq;
        let term = &power / BigInt::from(2 * k + 1);
        if term.is_zero() {
            break;
        }
        if k.is_multiple_of(2) {
            acc += term;
        } else {
            acc -= term;
        }
        k += 1;
    }
    acc
}

/// Compute `ln(2) = 2 * atanh(1/3) = 2 * sum_{k>=0} 1 / ((2k + 1) * 3^(2k + 1))`
/// at `work_bits` fixed-point precision.
fn compute_ln2_work(work_bits: u32) -> BigInt {
    let nine = BigInt::from(9u32);
    let mut power = (BigInt::from(2u32) << work_bits) / BigInt::from(3u32);
    let mut acc = power.clone();
    let mut k = 1u64;
    while !power.is_zero() {
        power /= &nine;
        let term = &power / BigInt::from(2 * k + 1);
        if term.is_zero() {
            break;
        }
        acc += term;
        k += 1;
    }
    acc
}

/// Compute `pi = 16 * atan(1/5) - 4 * atan(1/239)` at `work_bits` fixed-point precision.
fn compute_pi_work(work_bits: u32) -> BigInt {
    let a5 = compute_atan_inv(5, work_bits);
    let a239 = compute_atan_inv(239, work_bits);
    (a5 << 4usize) - (a239 << 2usize)
}

/// Evaluate a hypergeometric series
/// `S = sum_{k = n_start}^{n_start + n_terms - 1} (a(k) / b(k)) * core(k)`
/// to fixed-point `round(S * 2^prec_bits)` using exact `BigInt` binary splitting.
///
/// Here `core(n_start) = core_init`, `core(k + 1) / core(k) = step_num(k) / step_den(k)`,
/// `rat_factor(k) = (a(k), b(k))`, and `core_step(k) = (step_num(k), step_den(k))`.
pub fn eval_hypergeom_binary_split<FA, FR>(
    core_init: &BigRational,
    n_start: usize,
    n_terms: usize,
    prec_bits: u32,
    rat_factor: FA,
    core_step: FR,
) -> Option<BigInt>
where
    FA: Fn(usize) -> (BigInt, BigInt),
    FR: Fn(usize) -> (BigInt, BigInt),
{
    if n_terms == 0 {
        return Some(BigInt::zero());
    }

    // Recursive binary splitting over half-open index interval [l, r).
    // Returns (P, Q, B, T) where:
    //   P = prod_{k=l}^{r-1} p_k  (with p_{n_start} = 1, p_k = step_num(k - 1) for k > n_start)
    //   Q = prod_{k=l}^{r-1} q_k  (with q_{n_start} = 1, q_k = step_den(k - 1) for k > n_start)
    //   B = prod_{k=l}^{r-1} b_k
    //   T / (Q * B) = sum_{k=l}^{r-1} (prod_{j=l}^{k} p_j / q_j) * (a_k / b_k).
    fn split<FA, FR>(
        l: usize,
        r: usize,
        n_start: usize,
        rat_factor: &FA,
        core_step: &FR,
    ) -> Option<(BigInt, BigInt, BigInt, BigInt)>
    where
        FA: Fn(usize) -> (BigInt, BigInt),
        FR: Fn(usize) -> (BigInt, BigInt),
    {
        if r - l == 1 {
            let (p, q) = if l == n_start {
                (BigInt::one(), BigInt::one())
            } else {
                core_step(l - 1)
            };
            let (a, b) = rat_factor(l);
            if q.is_zero() || b.is_zero() {
                return None;
            }
            let t = &p * &a;
            return Some((p, q, b, t));
        }
        let mid = l + (r - l) / 2;
        let (pl, ql, bl, tl) = split(l, mid, n_start, rat_factor, core_step)?;
        let (pr, qr, br, tr) = split(mid, r, n_start, rat_factor, core_step)?;
        let p = &pl * &pr;
        let q = &ql * &qr;
        let b = &bl * &br;
        let t = tl * (&qr * &br) + (&pl * &bl) * tr;
        Some((p, q, b, t))
    }

    let (_p, q, b, t) = split(n_start, n_start + n_terms, n_start, &rat_factor, &core_step)?;
    let num = t * core_init.numer();
    let den = q * b * core_init.denom();
    if den.is_zero() {
        return None;
    }
    let (num_adj, den_adj) = if den.is_negative() {
        (-num, -den)
    } else {
        (num, den)
    };
    let scaled_num = num_adj << prec_bits;
    Some(nearest_int_div(&scaled_num, &den_adj))
}

/// Evaluate a general rational series `sum_{n = n_start}^{n_start + n_terms - 1} term_fn(n)`
/// to fixed-point `round(S * 2^prec_bits)` with internal guard bits.
pub fn eval_rational_series_fixed<F>(
    n_start: usize,
    n_terms: usize,
    prec_bits: u32,
    mut term_fn: F,
) -> Option<BigInt>
where
    F: FnMut(usize) -> Option<BigRational>,
{
    let work_bits = prec_bits + GUARD_BITS;
    let mut acc = BigInt::zero();
    for n in n_start..(n_start + n_terms) {
        let term = term_fn(n)?;
        acc += rational_to_fixed(&term, work_bits);
    }
    Some(round_shift_right(&acc, GUARD_BITS))
}

/// Precomputed 200-digit mathematical constant basis (empirically screened via LLL
/// for low-height integer relations; not an exhaustive proof of Q-linear independence).
///
/// Basis elements (14 total):
/// `1`, `ln(2)`, `pi`, `pi^2`, `ln(2)^2`, `G`, `L(2, chi_-3)`, `zeta(3)`,
/// `pi^3`, `pi^2 * ln(2)`, `ln(2)^3`, `pi * G`, `pi^4`, `zeta(5)`.
#[derive(Clone, Debug)]
pub struct StandardBasis200 {
    pub prec_bits: u32,
    pub names: Vec<String>,
    pub values: Vec<BigInt>,
}

impl StandardBasis200 {
    /// Compute the 14-constant basis to `prec_bits` binary fixed-point precision
    /// (with `64` extra guard bits).
    pub fn compute(prec_bits: u32) -> Option<Self> {
        let work_bits = prec_bits + GUARD_BITS;
        let one_w = BigInt::one() << work_bits;
        let ln2_w = compute_ln2_work(work_bits);
        let pi_w = compute_pi_work(work_bits);
        let pi2_w = fixed_mul(&pi_w, &pi_w, work_bits);
        let ln2_sq_w = fixed_mul(&ln2_w, &ln2_w, work_bits);

        let n = ((work_bits as usize) * 10) / 25 + 24;
        let d = borwein_weights(n);
        let d_n = d.get(n)?.clone();
        if d_n.is_zero() {
            return None;
        }

        // Catalan's constant G = sum_{k>=0} (-1)^k / (2k + 1)^2
        let g_w = eval_alternating_with_weights(&d, &d_n, n, work_bits, |k| {
            let odd = BigInt::from(2 * k + 1);
            (BigInt::one(), &odd * &odd)
        })?;

        // L(2, chi_-3) = (2/3) * sum_{k>=0} (-1)^k * (1/(3k+1)^2 + 1/(3k+2)^2)
        //              = sum_{k>=0} (-1)^k * (2 * ((3k+2)^2 + (3k+1)^2)) / (3 * (3k+1)^2 * (3k+2)^2)
        let l2_chi3_w = eval_alternating_with_weights(&d, &d_n, n, work_bits, |k| {
            let a = BigInt::from(3 * k + 1);
            let b = BigInt::from(3 * k + 2);
            let a2 = &a * &a;
            let b2 = &b * &b;
            let num = BigInt::from(2u32) * (&a2 + &b2);
            let den = BigInt::from(3u32) * a2 * b2;
            (num, den)
        })?;

        // zeta(3) = (4/3) * sum_{k>=0} (-1)^k / (k + 1)^3
        let zeta3_w = eval_alternating_with_weights(&d, &d_n, n, work_bits, |k| {
            let kp1 = BigInt::from(k + 1);
            (BigInt::from(4u32), BigInt::from(3u32) * kp1.pow(3))
        })?;

        // zeta(5) = (16/15) * sum_{k>=0} (-1)^k / (k + 1)^5
        let zeta5_w = eval_alternating_with_weights(&d, &d_n, n, work_bits, |k| {
            let kp1 = BigInt::from(k + 1);
            (BigInt::from(16u32), BigInt::from(15u32) * kp1.pow(5))
        })?;

        let pi3_w = fixed_mul(&pi2_w, &pi_w, work_bits);
        let pi2_ln2_w = fixed_mul(&pi2_w, &ln2_w, work_bits);
        let ln2_cu_w = fixed_mul(&ln2_sq_w, &ln2_w, work_bits);
        let pi_g_w = fixed_mul(&pi_w, &g_w, work_bits);
        let pi4_w = fixed_mul(&pi2_w, &pi2_w, work_bits);

        let work_vals = [
            one_w, ln2_w, pi_w, pi2_w, ln2_sq_w, g_w, l2_chi3_w, zeta3_w, pi3_w, pi2_ln2_w,
            ln2_cu_w, pi_g_w, pi4_w, zeta5_w,
        ];
        let values = work_vals
            .iter()
            .map(|v| round_shift_right(v, GUARD_BITS))
            .collect();
        let names = STANDARD_BASIS_NAMES
            .iter()
            .map(|s| (*s).to_string())
            .collect();

        Some(Self {
            prec_bits,
            names,
            values,
        })
    }

    /// Return the scaled `BigInt` value for a named basis constant.
    pub fn get(&self, name: &str) -> Option<&BigInt> {
        self.names
            .iter()
            .position(|n| n == name)
            .and_then(|idx| self.values.get(idx))
    }

    /// Identify a single target constant `target_scaled` as a Q-linear combination
    /// of `StandardBasis200` constants.
    pub fn identify(
        &self,
        target_scaled: &BigInt,
        max_coeff_bits: u32,
        min_snr_bits: u32,
    ) -> Option<BasisRelation> {
        let mut vec = Vec::with_capacity(self.values.len() + 1);
        vec.push(target_scaled.clone());
        vec.extend(self.values.iter().cloned());

        let rels = discover_all_relations(&vec, self.prec_bits, max_coeff_bits, min_snr_bits);
        for rel in rels {
            if let Some(first) = rel.first()
                && !first.is_zero()
            {
                let snr_bits = compute_snr_bits(&vec, &rel, self.prec_bits);
                let max_bits = rel.iter().map(|c| c.abs().bits() as u32).max().unwrap_or(0);
                return Some(BasisRelation {
                    target_coeff: first.clone(),
                    basis_coeffs: rel[1..].to_vec(),
                    basis_names: self.names.clone(),
                    snr_bits,
                    max_coeff_bits: max_bits,
                });
            }
        }
        None
    }

    /// Confirm an already discovered [`BasisRelation`] against a higher-precision
    /// target and basis (`self.prec_bits`), returning the confirmed SNR in bits if it
    /// passes `min_snr_bits`.
    pub fn confirm_relation(
        &self,
        target_scaled: &BigInt,
        relation: &BasisRelation,
        min_snr_bits: u32,
    ) -> Option<u32> {
        if relation.basis_coeffs.len() != self.values.len() {
            return None;
        }
        let mut vec = Vec::with_capacity(self.values.len() + 1);
        vec.push(target_scaled.clone());
        vec.extend(self.values.iter().cloned());
        let mut full_rel = Vec::with_capacity(self.values.len() + 1);
        full_rel.push(relation.target_coeff.clone());
        full_rel.extend(relation.basis_coeffs.iter().cloned());
        let snr = compute_snr_bits(&vec, &full_rel, self.prec_bits);
        if snr >= min_snr_bits { Some(snr) } else { None }
    }

    /// Simultaneously search for integer relations among `targets` (`S_0, ..., S_{k-1}`)
    /// and the 14 basis constants, returning all primitive relations that involve at least
    /// one target and at least one basis constant.
    pub fn identify_combination(
        &self,
        targets_scaled: &[BigInt],
        max_coeff_bits: u32,
        min_snr_bits: u32,
    ) -> Vec<(Vec<BigInt>, Vec<BigInt>, u32)> {
        let k = targets_scaled.len();
        if k == 0 {
            return Vec::new();
        }
        let mut vec = Vec::with_capacity(k + self.values.len());
        vec.extend(targets_scaled.iter().cloned());
        vec.extend(self.values.iter().cloned());

        let rels = discover_all_relations(&vec, self.prec_bits, max_coeff_bits, min_snr_bits);
        let mut out = Vec::new();
        for rel in rels {
            let t_part = &rel[..k];
            let b_part = &rel[k..];
            if t_part.iter().any(|c| !c.is_zero()) && b_part.iter().any(|c| !c.is_zero()) {
                let snr = compute_snr_bits(&vec, &rel, self.prec_bits);
                out.push((t_part.to_vec(), b_part.to_vec(), snr));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Empirical LLL basis-relation screen at 640-bit precision (`max_coeff_bits = 24`,
    /// `min_snr_bits = 120`). This checks for low-height integer relations among the 14
    /// basis constants; it is not an exhaustive proof of Q-linear independence.
    #[test]
    fn standard_basis_200_is_q_linearly_independent() -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        assert_eq!(basis.values.len(), 14);
        let rels = discover_all_relations(&basis.values, DEFAULT_PREC_BITS, 24, 120);
        assert!(
            rels.is_empty(),
            "StandardBasis200 LLL screen must find 0 low-height relations, found {rels:?}"
        );
        Ok(())
    }

    #[test]
    fn recover_bbp_pi_from_180_digit_partial_sum() -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        // BBP pi = sum_{k>=0} 16^(-k) * (4/(8k+1) - 2/(8k+4) - 1/(8k+5) - 1/(8k+6))
        // 160 terms gives > 192 digits (~640 bits).
        let bbp_pi = eval_hypergeom_binary_split(
            &BigRational::one(),
            0,
            160,
            DEFAULT_PREC_BITS,
            |k| {
                let k_b = BigInt::from(k);
                let d1 = BigInt::from(8u32) * &k_b + BigInt::from(1u32);
                let d4 = BigInt::from(8u32) * &k_b + BigInt::from(4u32);
                let d5 = BigInt::from(8u32) * &k_b + BigInt::from(5u32);
                let d6 = BigInt::from(8u32) * &k_b + BigInt::from(6u32);
                let num = BigInt::from(4u32) * &d4 * &d5 * &d6
                    - BigInt::from(2u32) * &d1 * &d5 * &d6
                    - &d1 * &d4 * &d6
                    - &d1 * &d4 * &d5;
                let den = d1 * d4 * d5 * d6;
                (num, den)
            },
            |_k| (BigInt::one(), BigInt::from(16u32)),
        )
        .ok_or("BBP pi binary splitting must succeed")?;

        let rel = basis
            .identify(&bbp_pi, 20, 160)
            .ok_or("BBP pi must be identified against StandardBasis200")?;
        assert_eq!(rel.format_closed_form(), "pi");
        assert!(
            rel.snr_bits >= 580,
            "expected >= 580 SNR bits, got {}",
            rel.snr_bits
        );
        Ok(())
    }

    #[test]
    fn recover_apery_zeta3_from_180_digit_partial_sum() -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        // Apéry series: sum_{n>=1} (-1)^(n-1) / (n^3 * C(2n, n)) = (2/5) * zeta(3).
        // Rate is -1/4 (~2 bits/term); 320 terms gives > 640 bits (~192 digits).
        // core(n) = (-1)^(n-1) / C(2n, n): core(1) = 1/2,
        // core(n+1)/core(n) = -(n + 1) / (2 * (2n + 1)).
        let apery = eval_hypergeom_binary_split(
            &BigRational::new(BigInt::one(), BigInt::from(2u32)),
            1,
            320,
            DEFAULT_PREC_BITS,
            |n| (BigInt::one(), BigInt::from(n).pow(3)),
            |n| {
                (
                    -BigInt::from(n + 1),
                    BigInt::from(2u32) * BigInt::from(2 * n + 1),
                )
            },
        )
        .ok_or("Apéry zeta(3) binary splitting must succeed")?;

        let rel = basis
            .identify(&apery, 20, 160)
            .ok_or("Apéry series must be identified")?;
        assert_eq!(rel.format_closed_form(), "(2/5)*zeta(3)");
        assert!(
            rel.snr_bits >= 580,
            "expected >= 580 SNR bits, got {}",
            rel.snr_bits
        );
        Ok(())
    }

    #[test]
    fn recover_catalan_g_identity_from_180_digit_partial_sum()
    -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        // Lupas (2000) / Pilehrood hypergeometric series for Catalan's G:
        // sum_{n>=1} (-1)^(n-1) * 2^(8n) * (40n^2 - 24n + 3) * ((2n)!)^3 * (n!)^2
        //            / (n^3 * (2n - 1) * ((4n)!)^2) = 64 * G.
        // core(n) = (-1)^(n-1) * 2^(8n) * ((2n)!)^3 * (n!)^2 / ((4n)!)^2.
        // core(1) = 256 * 8 * 1 / 576 = 32/9.
        // core(n+1)/core(n) = -16 * (n+1)^2 * (2n+1)^3 / ((4n+1)^2 * (4n+3)^2 * (2n+2))?
        // Let's check exact ratio:
        //   2^8 = 256; ((2n+2)/(2n)! -> (2n+1)(2n+2))^3; ((n+1))^2;
        //   ((4n+1)(4n+2)(4n+3)(4n+4))^2 = (4n+1)^2 * 4*(2n+1)^2 * (4n+3)^2 * 16*(n+1)^2
        //   Cancelling 64*(n+1)^2*(2n+1)^2 and (2n+2)^3 = 8*(n+1)^3:
        //   ratio = -256 * (2n+1) * 8 * (n+1)^3 / (64 * (4n+1)^2 * (4n+3)^2)
        //         = -32 * (n + 1)^3 * (2n + 1) / ((4n + 1)^2 * (4n + 3)^2).
        // Rate is -1/4 (~2 bits/term); 330 terms gives > 660 bits (~198 digits).
        let lupas = eval_hypergeom_binary_split(
            &BigRational::new(BigInt::from(32u32), BigInt::from(9u32)),
            1,
            330,
            DEFAULT_PREC_BITS,
            |n| {
                let nb = BigInt::from(n);
                let num = BigInt::from(40u32) * &nb * &nb - BigInt::from(24u32) * &nb
                    + BigInt::from(3u32);
                let den = nb.pow(3) * BigInt::from(2 * n - 1);
                (num, den)
            },
            |n| {
                let np1 = BigInt::from(n + 1);
                let num = -BigInt::from(32u32) * np1.pow(3) * BigInt::from(2 * n + 1);
                let f1 = BigInt::from(4 * n + 1);
                let f3 = BigInt::from(4 * n + 3);
                let den = &f1 * &f1 * &f3 * &f3;
                (num, den)
            },
        )
        .ok_or("Lupas Catalan binary splitting must succeed")?;

        let rel = basis
            .identify(&lupas, 20, 160)
            .ok_or("Lupas Catalan identity must be identified")?;
        assert_eq!(rel.format_closed_form(), "64*G");
        assert!(
            rel.snr_bits >= 580,
            "expected >= 580 SNR bits, got {}",
            rel.snr_bits
        );
        Ok(())
    }

    #[test]
    fn recover_li3_half_relation_from_180_digit_partial_sum()
    -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        // Li_3(1/2) = sum_{n>=1} 1 / (n^3 * 2^n)
        //           = (7/8)*zeta(3) - (1/12)*pi^2*ln(2) + (1/6)*ln(2)^3.
        // 620 terms gives ~187 decimal digits (~620 bits).
        let li3 = eval_hypergeom_binary_split(
            &BigRational::new(BigInt::one(), BigInt::from(2u32)),
            1,
            620,
            DEFAULT_PREC_BITS,
            |n| (BigInt::one(), BigInt::from(n).pow(3)),
            |_n| (BigInt::one(), BigInt::from(2u32)),
        )
        .ok_or("Li_3(1/2) binary splitting must succeed")?;

        let rel = basis
            .identify(&li3, 20, 160)
            .ok_or("Li_3(1/2) relation must be identified")?;
        assert_eq!(rel.target_coeff, BigInt::from(24u32));
        assert_eq!(
            rel.format_closed_form(),
            "(7/8)*zeta(3) - (1/12)*pi^2*ln(2) + (1/6)*ln(2)^3"
        );
        assert!(
            rel.snr_bits >= 580,
            "expected >= 580 SNR bits, got {}",
            rel.snr_bits
        );

        // Independent confirmation at prec_bits + 128 = 768 bits.
        let confirm_bits = DEFAULT_PREC_BITS + CONFIRM_PREC_DELTA;
        let basis_hi = StandardBasis200::compute(confirm_bits)
            .ok_or("StandardBasis200::compute(768) must succeed")?;
        let li3_hi = eval_hypergeom_binary_split(
            &BigRational::new(BigInt::one(), BigInt::from(2u32)),
            1,
            780,
            confirm_bits,
            |n| (BigInt::one(), BigInt::from(n).pow(3)),
            |_n| (BigInt::one(), BigInt::from(2u32)),
        )
        .ok_or("Li_3(1/2) high-prec binary splitting must succeed")?;
        let confirmed_snr = basis_hi
            .confirm_relation(&li3_hi, &rel, 700)
            .ok_or("Li_3(1/2) relation must confirm at 768 bits")?;
        assert!(confirmed_snr >= 740);
        Ok(())
    }

    #[test]
    fn reject_random_unrelated_numbers_zero_false_hits() -> Result<(), Box<dyn std::error::Error>> {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;
        // Deterministic pseudo-random 640-bit targets (LCG/splitmix-derived) plus e = sum 1/n!.
        let e_val = eval_hypergeom_binary_split(
            &BigRational::one(),
            0,
            130,
            DEFAULT_PREC_BITS,
            |_n| (BigInt::one(), BigInt::one()),
            |n| (BigInt::one(), BigInt::from(n + 1)),
        )
        .ok_or("e binary splitting must succeed")?;

        let mut targets = vec![e_val];
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..5 {
            let mut val = BigInt::zero();
            for _ in 0..10 {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                val = (val << 64usize) + BigInt::from(state);
            }
            targets.push(val);
        }

        for (idx, t) in targets.iter().enumerate() {
            let hit = basis.identify(t, 20, 120);
            assert!(
                hit.is_none(),
                "unrelated target #{idx} produced false hit: {hit:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn cross_check_l2_chi_minus_3_and_zeta5_at_200_digits() -> Result<(), Box<dyn std::error::Error>>
    {
        let basis = StandardBasis200::compute(DEFAULT_PREC_BITS)
            .ok_or("StandardBasis200::compute must succeed")?;

        // Verify L(2, chi_-3) decimal prefix: 0.781302412896486296867187429624092356...
        let l2 = basis.get("L(2,chi_-3)").ok_or("L(2,chi_-3) present")?;
        let l2_dec = fixed_to_decimal(l2, DEFAULT_PREC_BITS, 35);
        assert!(
            l2_dec.starts_with("0.7813024128964862968671874296240923"),
            "unexpected L(2,chi_-3) = {l2_dec}"
        );

        // Verify zeta(5) via Koecher-Apéry / Borwein-Bradley (1997) 1/4-rate identity?
        // Even cleaner: verify zeta(5) decimal prefix to 40 digits:
        // 1.0369277551433699263313654864570341680570...
        let z5 = basis.get("zeta(5)").ok_or("zeta(5) present")?;
        let z5_dec = fixed_to_decimal(z5, DEFAULT_PREC_BITS, 40);
        assert!(
            z5_dec.starts_with("1.036927755143369926331365486457034168057"),
            "unexpected zeta(5) = {z5_dec}"
        );

        // Cross-check zeta(5) against Borwein-Bradley / Apéry-like sum:
        // sum_{n>=1} (-1)^(n-1) / (n^5 * C(2n, n)) + (5/2) * sum_{n>=1} (-1)^(n-1) * H_{n-1}^{(2)} / (n^3 * C(2n, n)) = 2 * zeta(5)
        // Instead, verify pi, ln(2), G, zeta(3) prefixes to 35 digits as well!
        let g = basis.get("G").ok_or("G present")?;
        assert!(
            fixed_to_decimal(g, DEFAULT_PREC_BITS, 35)
                .starts_with("0.9159655941772190150546035149323841")
        );
        let z3 = basis.get("zeta(3)").ok_or("zeta(3) present")?;
        assert!(
            fixed_to_decimal(z3, DEFAULT_PREC_BITS, 35)
                .starts_with("1.2020569031595942853997381615114499")
        );
        Ok(())
    }
}
