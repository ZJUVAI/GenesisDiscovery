//! Replay finite weighted differences and check the boundary for a series.
//! See tools/v9/CENTERED_WEIGHT.md and tools/v9/CENTERED_STEP.md.
use super::{Q, q};
use num_bigint::BigInt as Z;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Task {
    pub factor: u8,
    pub count: u8,
    /// Coefficient of the highest power of 2x-1 at the exceptional step.
    pub free: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub weight: Vec<Q>,
    pub flux: [Q; 2],
}
fn bounded(v: &Q) -> bool {
    v.denom().is_positive() && v.numer().bits().max(v.denom().bits()) <= 16384
}
impl Task {
    pub fn valid(&self) -> bool {
        (2..=32).contains(&self.factor)
            && (1..=96).contains(&self.count)
            && super::small(&self.free)
            && (self.count > self.factor / 2 || self.free.is_zero())
    }
    pub fn check(&self, steps: &[Step]) -> Option<()> {
        if !self.valid() || steps.len() != usize::from(self.count) {
            return None;
        }
        let j = i64::from(self.factor);
        let m = j / 2;
        let initial = vec![q(0); m as usize + 1];
        let mut prev = &initial;
        for (i, step) in steps.iter().enumerate() {
            let n = i as i64 + 1;
            if step.weight.len() != initial.len()
                || !step.weight.iter().chain(&step.flux).all(bounded)
                || (n == m + 1 && step.flux[1] != self.free)
            {
                return None;
            }
            // Use a common positive denominator for all three polynomials.
            let mut scale = Z::one();
            for c in prev.iter().chain(&step.weight).chain(&step.flux) {
                let d = c.denom();
                if (&scale % d).is_zero() {
                    continue;
                }
                scale = Q::new(scale, d.clone()).numer() * d;
            }
            let integer = |v: &Q| v.numer() * (&scale / v.denom());
            let old: Vec<_> = prev.iter().map(integer).collect();
            let new: Vec<_> = step.weight.iter().map(integer).collect();
            let [a, b] = step.flux.each_ref().map(integer);
            // Reflection makes the residual even, of degree at most 2m+4.
            for x in 0..=m + 2 {
                let eval = |p: &[Z]| p.iter().rev().fold(Z::zero(), |v, c| v * (x * x) + c);
                let term = |s: i64| {
                    let t = 2 * x + s;
                    let f = (&a + &b * (t * t)) * t.pow(((j + 1) % 2) as u32);
                    (0..j).fold(f * (x - s * n).pow(2), |v, h| v * (j * x + s * (n + h)))
                };
                let rhs = &scale * ((2 - j * j) * n * n - x * x)
                    + eval(&new) * (n * n * (n * n - j * j * x * x))
                    - eval(&old) * (n * n - x * x).pow(2);
                if term(1) - term(-1) != rhs {
                    return None;
                }
            }
            prev = &step.weight;
        }
        Some(())
    }
}

/// Check that the sum of the fluxes tends to zero at infinity.
/// At x=s/j for 1<=s<j each individual flux vanishes.
/// See tools/v9/CENTERED_STEP.md for the domain and proof.
pub fn check_sum(task: &Task, steps: &[Step]) -> Option<()> {
    boundary(task, steps)?.is_zero().then_some(())
}

fn boundary(task: &Task, steps: &[Step]) -> Option<Q> {
    task.check(steps)?;
    let j = i64::from(task.factor);
    let last = (j / 2 + 1) as usize;
    let prefix = steps.get(..last)?;
    // D=x product (x^2-i^2)^2 is monic of degree d. The checked
    // difference is proper, so the numerator has degree at most d.
    let d = 4 * last + 1;
    let mut scale = Z::one();
    for step in prefix {
        for v in &step.flux {
            scale = Q::new(scale, v.denom().clone()).numer() * v.denom();
        }
    }
    let coeffs: Vec<_> = prefix
        .iter()
        .map(|step| {
            step.flux
                .each_ref()
                .map(|v| v.numer() * (&scale / v.denom()))
        })
        .collect();
    let mut samples: Vec<_> = (0..=d as i64)
        .map(|x| {
            let mut sum = Z::zero();
            let mut prod = Z::one();
            for (i, [a, b]) in coeffs.iter().enumerate() {
                let n = i as i64 + 1;
                let t = 2 * x - 1;
                let v = (a + b * (t * t)) * t.pow(((j + 1) % 2) as u32);
                let part = (0..j).fold(v * (x + n).pow(2), |u, h| u * (j * x - n - h));
                sum = sum * (x * x - n * n).pow(2) + part * &prod;
                prod *= n * n * (n * n - j * j * x * x);
            }
            sum
        })
        .collect();
    for size in (1..=d).rev() {
        for i in 0..size {
            samples[i] = &samples[i + 1] - &samples[i];
        }
    }
    let divisor = (1..=d).fold(scale, |v, i| v * i);
    Some(Q::new(samples[0].clone(), divisor))
}

/// Infer the normalized affine combination from two checked sequences.
/// Both input coefficients still obey the original task bound.
pub fn combine(zero: &(Task, Vec<Step>), one: &(Task, Vec<Step>)) -> Option<Q> {
    if zero.0.factor != one.0.factor
        || zero.0.count != one.0.count
        || !zero.0.free.is_zero()
        || !one.0.free.is_one()
    {
        return None;
    }
    let a = boundary(&zero.0, &zero.1)?;
    let b = boundary(&one.0, &one.1)?;
    if a == b {
        return None;
    }
    Some(&a / (&a - b))
}
