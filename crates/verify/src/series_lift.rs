//! Verify symbolic second-primitive derivative laws and odd-square point evaluations.
//!
//! For integers `j >= 2`, `m >= 1`, and `d >= 1` with `b = (j - 1) * d / m` a positive
//! integer, let `a = 1 + (d - 1) % m` and `t = r^m`. A witness gives a polynomial `V(t)`
//! and a constant `C` for the second primitive `K(r) = r^a V(t) + C L(r)`, where
//! `L'(r) = r^(a - 1) / (1 - r^m)`.
//!
//! Symbolic [`LiftParams`] records carry [`crate::EvidenceLevel::Checked`], because the
//! Lagrange generating function and integral definition of `L(r)` remain external
//! analytic hypotheses outside the algebraic derivative identity.

use crate::binomial_log::odd::{Goal, Rule};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

/// Parameter triple `(j, m, d)` for a bounded series-lift law.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct LiftParams {
    pub j: usize,
    pub m: usize,
    pub d: usize,
}

/// Symbolic second-primitive witness for a [`LiftParams`] triple.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LiftWitness {
    pub poly: Vec<BigRational>,
    pub coefficient: BigRational,
}

/// Point-level second-primitive proof for an odd-denominator squared binomial series.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OddSquareProof {
    pub poly: Vec<BigRational>,
    pub atanh: BigRational,
    pub offset: BigRational,
    pub log: BigRational,
}

fn int(i: usize) -> BigRational {
    BigRational::from_integer(i.into())
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lift_exponent_b(params: &LiftParams) -> Option<usize> {
    if !(2..=25).contains(&params.j)
        || !(1..=6).contains(&params.m)
        || !(1..=15).contains(&params.d)
    {
        return None;
    }
    let prod = (params.j - 1).checked_mul(params.d)?;
    if prod % params.m != 0 {
        return None;
    }
    let b = prod / params.m;
    (1..=72).contains(&b).then_some(b)
}

/// Compute the exact closed-form integral constant `C` for a valid [`LiftParams`] triple:
///
/// `C = -(j - 1) * m^(b - 1) * (b - 1)! / prod_{i = 0}^{b - 1} (d + m * i)`.
///
/// Returns `None` when `params` falls outside the bounded domain.
pub fn expected_lift_coefficient(params: &LiftParams) -> Option<BigRational> {
    let b = lift_exponent_b(params)?;
    let mut fact = BigInt::one();
    for k in 2..b {
        fact *= BigInt::from(k);
    }
    let numer = -BigInt::from(params.j - 1) * BigInt::from(params.m).pow((b - 1) as u32) * fact;
    let mut denom = BigInt::one();
    for i in 0..b {
        denom *= BigInt::from(params.d + params.m * i);
    }
    Some(BigRational::new(numer, denom))
}

/// Normalize `(j, m, d)` by dividing `m` and `d` by `g = gcd(m, d)`.
///
/// Returns `None` when `m == 0` or `d == 0`.
pub fn normalize_lift_params(params: &LiftParams) -> Option<(LiftParams, usize)> {
    if params.m == 0 || params.d == 0 {
        return None;
    }
    let g = gcd(params.m, params.d);
    Some((
        LiftParams {
            j: params.j,
            m: params.m / g,
            d: params.d / g,
        },
        g,
    ))
}

/// Scale a canonical [`LiftWitness`] by a positive factor `g`:
/// divides each polynomial coefficient by `g^2` and `coefficient` by `g`.
///
/// Returns `None` when `g == 0` or any rational has a non-positive denominator.
pub fn scale_lift_witness(base: &LiftWitness, g: usize) -> Option<LiftWitness> {
    if g == 0
        || !base.coefficient.denom().is_positive()
        || base.poly.iter().any(|v| !v.denom().is_positive())
    {
        return None;
    }
    let gq = int(g);
    let g2 = &gq * &gq;
    let poly = base.poly.iter().map(|v| v / &g2).collect();
    let coefficient = &base.coefficient / &gq;
    Some(LiftWitness { poly, coefficient })
}

/// Verify the symbolic derivative identities for a [`LiftParams`] triple and [`LiftWitness`].
///
/// Rebuilds `J'(r) = r^(d - 1) (1 - r^m)^(b - 1)`, checks
/// `(1 - r^m) K'(r) = r^(a - 1) (1 - j * r^m) U(r^m)` coefficient by coefficient,
/// and checks that `witness.coefficient` equals [`expected_lift_coefficient`].
///
/// Symbolic records verified by this function carry [`crate::EvidenceLevel::Checked`]
/// because the Lagrange generating function and integral definition of `L(r)` remain
/// external analytic hypotheses.
pub fn check_lift_law(params: &LiftParams, witness: &LiftWitness) -> Option<()> {
    let b = lift_exponent_b(params)?;
    let expected = expected_lift_coefficient(params)?;
    let a = 1 + (params.d - 1) % params.m;
    let size = b + (params.d - 1) / params.m;
    if witness.poly.len() != size
        || !witness.coefficient.denom().is_positive()
        || witness.coefficient.is_zero()
        || witness.poly.iter().any(|v| !v.denom().is_positive())
    {
        return None;
    }
    // Expand r^(d - 1) (1 - r^m)^(b - 1) and integrate coefficient by coefficient.
    let mut u = vec![BigRational::zero(); size];
    u[(params.d - 1) / params.m] = BigRational::one();
    for _ in 1..b {
        for i in (1..size).rev() {
            let prev = u[i - 1].clone();
            u[i] -= prev;
        }
    }
    let mut residual = vec![BigRational::zero(); size + 1];
    residual[0] = witness.coefficient.clone();
    for (i, coeff) in witness.poly.iter().enumerate() {
        let degree = int(a + params.m * i);
        let first = &u[i] / &degree;
        let second = coeff * degree;
        residual[i] += &second - &first;
        residual[i + 1] += int(params.j) * first - second;
    }
    (residual.iter().all(Zero::is_zero) && witness.coefficient == expected).then_some(())
}

/// Verify an exact second-primitive point proof for an odd-denominator squared binomial series.
///
/// Replays the parent odd-shift [`Rule`], recovers `U(t)` by formal division of `(1 - t) K'`,
/// checks `J'(r) = r^(d - 1) (1 - r^2)^m` coefficient by coefficient, and evaluates both
/// `J(r)` and `K(r)` at `goal.r`.
pub fn check_odd_square_point(goal: &Goal, rule: &Rule, proof: &OddSquareProof) -> Option<()> {
    if goal.shift <= 0 {
        return None;
    }
    rule.check(goal)?;
    let h = usize::from(goal.h);
    let d = usize::try_from(goal.shift).ok()?;
    let m = h * d - 1;
    if proof.poly.len() != m + d.div_ceil(2)
        || !proof.atanh.denom().is_positive()
        || !proof.offset.denom().is_positive()
        || !proof.log.denom().is_positive()
        || proof.poly.iter().any(|v| !v.denom().is_positive())
        || proof.atanh.is_zero()
    {
        return None;
    }
    let mut derivative: Vec<BigRational> = proof
        .poly
        .iter()
        .enumerate()
        .map(|(i, coeff)| int(2 * i + 1) * coeff)
        .collect();
    // Recover U by formal division of (1 - t) K' by 1 - (2h + 1) t.
    let mut prev = BigRational::zero();
    let mut u = Vec::with_capacity(derivative.len() + 1);
    derivative.push(BigRational::zero());
    for (i, a) in derivative.iter().enumerate() {
        let b = if i == 0 {
            a + &proof.atanh
        } else {
            a - &derivative[i - 1]
        };
        prev = b + int(2 * h + 1) * prev;
        u.push(prev.clone());
    }
    if !u.pop()?.is_zero() {
        return None;
    }
    // Expand J' = r^(d - 1) (1 - r^2)^m independently by polynomial multiplication.
    let mut target = vec![BigRational::zero(); d.div_ceil(2)];
    target[d / 2] = BigRational::one();
    for _ in 0..m {
        target.push(BigRational::zero());
        for i in (1..target.len()).rev() {
            let v = target[i - 1].clone();
            target[i] -= v;
        }
    }
    if u.iter()
        .enumerate()
        .any(|(i, a)| a * int(2 * i + 1) != target[i])
    {
        return None;
    }
    let t = &goal.r * &goal.r;
    let scale = (&goal.r * (BigRational::one() - &t).pow(h as i32)).pow(d as i32);
    let mut power = goal.r.clone();
    let mut j = BigRational::zero();
    let mut k = BigRational::zero();
    for (a, v) in u.iter().zip(&proof.poly) {
        j += a * &power;
        k += v * &power;
        power *= &t;
    }
    (j == (&goal.rational + BigRational::one() / int(d)) * &scale
        && goal.log.is_zero()
        && k == (&proof.offset + BigRational::one() / int(d * d)) * &scale
        && proof.atanh == int(2) * &proof.log * scale)
        .then_some(())
}

const MAX_INTERVAL_LOG10_TOL: u32 = 64;
const MAX_INTERVAL_ITERS: u32 = 4096;
const MAX_INTERVAL_R_BITS: u64 = 16;
const MAX_INTERVAL_PROOF_BITS: u64 = 8192;
const MAX_INTERVAL_ACCUM_BITS: u64 = 32_768;

fn within_bits(q: &BigRational, max_bits: u64) -> bool {
    q.denom().is_positive() && q.numer().bits().max(q.denom().bits()) <= max_bits
}

/// Cross-check an [`OddSquareProof`] with exact rational partial sums and geometric tail bounds.
///
/// Requires `0 < rate < 1`, `log10_tol <= 64`, bounded rational bit sizes, and at most 4,096
/// iterations per loop. Sums the series and `atanh` expansion until each tail bound is at most
/// `10^(-log10_tol)`, and verifies `|value - partial| <= remainder + atanh_tail`.
///
/// Interval overlap is a consistency and disproof guard only; it is never a standalone
/// proof of equality.
pub fn check_odd_square_interval_consistency(
    goal: &Goal,
    proof: &OddSquareProof,
    log10_tol: u32,
) -> Option<()> {
    if log10_tol > MAX_INTERVAL_LOG10_TOL
        || goal.shift <= 0
        || !(1..=12).contains(&goal.h)
        || goal.shift > 15
        || !within_bits(&goal.r, MAX_INTERVAL_R_BITS)
        || !within_bits(&proof.offset, MAX_INTERVAL_PROOF_BITS)
        || !within_bits(&proof.log, MAX_INTERVAL_PROOF_BITS)
        || !goal.r.is_positive()
        || goal.r >= BigRational::one()
    {
        return None;
    }
    let h = u32::from(goal.h);
    let d = u32::try_from(goal.shift).ok()?;
    let j = 2u32.checked_mul(h)?.checked_add(1)?;
    let r = &goal.r;
    let r2 = r * r;
    let u = BigRational::one() - &r2;
    let z = &r2 * u.pow((j - 1) as i32);
    let rate = &z * BigRational::new(BigInt::from(j).pow(j), BigInt::from(j - 1).pow(j - 1));
    if !rate.is_positive() || rate >= BigRational::one() {
        return None;
    }
    let eps = BigRational::new(BigInt::one(), BigInt::from(10u32).pow(log10_tol));
    let mut remainder = &rate / (BigRational::one() - &rate);
    let mut partial = BigRational::zero();
    let mut z_pow = BigRational::one();
    let mut binom = BigInt::one();
    let mut n: u32 = 0;
    while remainder > eps {
        if n >= MAX_INTERVAL_ITERS {
            return None;
        }
        let prev = n;
        n = n.checked_add(1)?;
        let j_prev = j.checked_mul(prev)?;
        for k in 1..=j {
            let factor = j_prev.checked_add(k)?;
            binom *= BigInt::from(factor);
        }
        let mut denom_step = BigInt::from(n);
        let jm1_prev = (j - 1).checked_mul(prev)?;
        for k in 1..j {
            let factor = jm1_prev.checked_add(k)?;
            denom_step *= BigInt::from(factor);
        }
        binom /= denom_step;
        z_pow *= &z;
        let lin = 2u32.checked_mul(n)?.checked_add(d)?;
        let den = BigInt::from(u64::from(lin).checked_pow(2)?);
        partial += BigRational::new(binom.clone(), den) * &z_pow;
        remainder *= &rate;
        if !within_bits(&partial, MAX_INTERVAL_ACCUM_BITS)
            || !within_bits(&remainder, MAX_INTERVAL_ACCUM_BITS)
        {
            return None;
        }
    }

    let b_abs = proof.log.abs();
    let two = int(2);
    let mut value = proof.offset.clone();
    let mut t = r.clone();
    let mut i: u32 = 0;
    loop {
        let atanh_tail = &b_abs * &two * &t / &u;
        if atanh_tail <= eps {
            let diff = (value - partial).abs();
            return (diff <= remainder + atanh_tail).then_some(());
        }
        if i >= MAX_INTERVAL_ITERS {
            return None;
        }
        let odd_den = 2u32.checked_mul(i)?.checked_add(1)?;
        value += &two * &proof.log * &t / BigRational::from_integer(BigInt::from(odd_den));
        t *= &r2;
        if !within_bits(&value, MAX_INTERVAL_ACCUM_BITS)
            || !within_bits(&t, MAX_INTERVAL_ACCUM_BITS)
        {
            return None;
        }
        i = i.checked_add(1)?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    fn odd_rule() -> Rule {
        // Standard rule from tools/v9/odd.json:
        // (a + 1) F(a, b) - (a + 2b + 3) F(a, b+1) = r^(a+1) (1 - r^2)^(b+1) ...
        // Actually check exact values: powers=[1, 1], left=[-2, -1, -2], right=[1, 1, 0]?
        // Let's check: t*u*((c+xa+yb)*u + (c'+x'a+y'b)) = t^((p+1)/2) * u^s * ((a+p)*u - 2*(b+s)*t)
        // With p=1, s=1: RHS = t * u * ((a+1)*u - 2*(b+1)*t)
        // Write t = 1 - u: (a+1)*u - 2*(b+1)*(1-u) = (a + 2b + 3)*u - 2*(b+1).
        Rule {
            powers: [1, 1],
            left: [3, 1, 2],
            right: [-2, 0, -2],
        }
    }

    #[test]
    fn verifies_canonical_and_scaled_lift_law() {
        let base_params = LiftParams { j: 2, m: 1, d: 1 };
        let base_witness = LiftWitness {
            poly: vec![rat(2, 1)],
            coefficient: rat(-1, 1),
        };
        assert_eq!(expected_lift_coefficient(&base_params), Some(rat(-1, 1)));
        assert_eq!(check_lift_law(&base_params, &base_witness), Some(()));

        // Scaled copy (j=2, m=3, d=3) has g=3.
        let scaled_params = LiftParams { j: 2, m: 3, d: 3 };
        let normalized = normalize_lift_params(&scaled_params);
        assert_eq!(normalized, Some((base_params, 3)));
        let Some(scaled_witness) = scale_lift_witness(&base_witness, 3) else {
            panic!("scale_lift_witness should succeed for g=3");
        };
        assert_eq!(scaled_witness.poly, vec![rat(2, 9)]);
        assert_eq!(scaled_witness.coefficient, rat(-1, 3));
        assert_eq!(expected_lift_coefficient(&scaled_params), Some(rat(-1, 3)));
        assert_eq!(check_lift_law(&scaled_params, &scaled_witness), Some(()));
    }

    #[test]
    fn rejects_corrupted_lift_witness_and_invalid_params() {
        let params = LiftParams { j: 3, m: 2, d: 1 };
        let good = LiftWitness {
            poly: vec![rat(3, 1)],
            coefficient: rat(-2, 1),
        };
        assert_eq!(check_lift_law(&params, &good), Some(()));

        let bad_poly = LiftWitness {
            poly: vec![rat(4, 1)],
            coefficient: rat(-2, 1),
        };
        assert_eq!(check_lift_law(&params, &bad_poly), None);

        let bad_coeff = LiftWitness {
            poly: vec![rat(3, 1)],
            coefficient: rat(0, 1),
        };
        assert_eq!(check_lift_law(&params, &bad_coeff), None);

        let wrong_len = LiftWitness {
            poly: vec![rat(3, 1), rat(0, 1)],
            coefficient: rat(-2, 1),
        };
        assert_eq!(check_lift_law(&params, &wrong_len), None);

        for invalid in [
            LiftParams { j: 1, m: 1, d: 1 },
            LiftParams { j: 3, m: 0, d: 1 },
            LiftParams { j: 3, m: 2, d: 0 },
            LiftParams { j: 2, m: 3, d: 1 },
            LiftParams { j: 25, m: 1, d: 4 },
        ] {
            assert_eq!(expected_lift_coefficient(&invalid), None);
            assert_eq!(check_lift_law(&invalid, &good), None);
        }
        assert_eq!(
            normalize_lift_params(&LiftParams { j: 3, m: 0, d: 1 }),
            None
        );
        assert_eq!(scale_lift_witness(&good, 0), None);
    }

    #[test]
    fn verifies_odd_square_point_and_interval_consistency() {
        // j=3 (h=1), d=1, r=1/3 => z = 64/729.
        // sum_{n>=1} C(3n,n) (64/729)^n / (2n+1) = 1/8 (rational = 1/8, log = 0).
        // sum_{n>=1} C(3n,n) (64/729)^n / (2n+1)^2 = 19/8 - (27/8) * ln(2).
        let rule = odd_rule();
        let goal = Goal {
            h: 1,
            shift: 1,
            r: rat(1, 3),
            rational: rat(1, 8),
            log: rat(0, 1),
        };
        let proof = OddSquareProof {
            poly: vec![rat(3, 1)],
            atanh: rat(-2, 1),
            offset: rat(19, 8),
            log: rat(-27, 8),
        };
        assert_eq!(check_odd_square_point(&goal, &rule, &proof), Some(()));
        assert_eq!(
            check_odd_square_interval_consistency(&goal, &proof, 32),
            Some(())
        );

        // Mutated offset fails both symbolic check and interval check.
        let mut bad = proof.clone();
        bad.offset += rat(1, 1);
        assert_eq!(check_odd_square_point(&goal, &rule, &bad), None);
        assert_eq!(check_odd_square_interval_consistency(&goal, &bad, 32), None);

        // Mutated shift fails symbolic check.
        let mut bad_goal = goal.clone();
        bad_goal.shift = 3;
        assert_eq!(check_odd_square_point(&bad_goal, &rule, &proof), None);

        // Tolerance cap, bit-size cap, and iteration cap reject adversarial inputs.
        assert_eq!(
            check_odd_square_interval_consistency(&goal, &proof, MAX_INTERVAL_LOG10_TOL + 1),
            None
        );
        let mut huge_offset = proof.clone();
        huge_offset.offset = BigRational::from_integer(BigInt::one() << 9000usize);
        assert_eq!(
            check_odd_square_interval_consistency(&goal, &huge_offset, 32),
            None
        );
        let mut slow_goal = goal.clone();
        slow_goal.r = rat(1000, 1733); // 3 * r^2 = 3_000_000 / 3_003_289, very close to 1
        assert_eq!(
            check_odd_square_interval_consistency(&slow_goal, &proof, 32),
            None
        );
    }
}
