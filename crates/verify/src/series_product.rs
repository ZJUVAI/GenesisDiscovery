//! Check a formal rational term ratio. This does not prove a series sum.
pub mod central;
pub mod comparison;
pub mod grouping;
pub mod odd;
pub mod residual;
pub mod trace;
use crate::UniPoly as P;
use num_rational::BigRational as Q;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Decomposition {
    pub powers: [i8; 4],
    pub rate: Q,
    pub weight: [P; 2],
}

fn small(v: &Q) -> bool {
    v.numer().bits() <= 512 && v.denom().bits() <= 512
}

fn valid(p: &P) -> bool {
    p.coeffs.len() <= 17
        && p.coeffs.last().is_some_and(|v| !v.is_zero())
        && p.coeffs.iter().all(small)
}

impl Decomposition {
    /// U/V = rate * product * W(n+1)/W(n) in Q(n).
    /// At a pole only the cleared polynomial identity is asserted.
    pub fn check(&self, step: &[P; 2]) -> Option<()> {
        let [u, v] = step;
        let [a, b] = &self.weight;
        if !step.iter().chain(&self.weight).all(valid)
            || u.degree() != v.degree()
            || !small(&self.rate)
            || self.rate.is_zero()
            || self.powers.iter().any(|p| p.unsigned_abs() > 8)
        {
            return None;
        }
        let mut factors = Vec::new();
        for (&power, den) in self.powers.iter().zip([2i64, 3, 4, 6]) {
            for _ in 0..power.unsigned_abs() {
                factors.push((power > 0, den, 1));
                if den != 2 {
                    factors.push((power > 0, den, den - 1));
                }
            }
        }
        let degree = u.degree() + a.degree() + b.degree() + factors.len();
        if degree > 64 {
            return None;
        }
        for n in 0..=degree as i64 {
            let mut left = u.eval_i64(n) * a.eval_i64(n) * b.eval_i64(n + 1);
            let mut right = &self.rate * v.eval_i64(n) * a.eval_i64(n + 1) * b.eval_i64(n);
            for &(positive, d, c) in &factors {
                let (num, den) = if positive {
                    (&mut right, &mut left)
                } else {
                    (&mut left, &mut right)
                };
                *num *= Q::from_integer((d * n + c).into());
                *den *= Q::from_integer((d * (n + 1)).into());
            }
            if left != right {
                return None;
            }
        }
        Some(())
    }
}

/// Consecutive term ratio, first term (index 1), decimal places.
pub type TailGoal = ([P; 2], Q, u32);

/// The sum lies strictly between lower and lower + 1 after decimal scaling.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Tail {
    pub lower: num_bigint::BigInt,
    pub omitted: i64,
    pub bound: Q,
}

impl Tail {
    pub fn check(&self, (step, initial, digits): &TailGoal) -> Option<()> {
        use num_traits::{One, Signed};
        let [u, v] = step;
        let n = self.omitted;
        if !(1..=2048).contains(&n)
            || !(1..=256).contains(digits)
            || !step.iter().all(valid)
            || !small(initial)
            || !small(&self.bound)
            || !self.bound.is_positive()
            || self.bound >= Q::one()
            || self.lower.bits() > 2048
        {
            return None;
        }
        // Both inequalities imply that V has no zero on the tail.
        let mut b = self.bound.clone();
        if v.eval_i64(n).is_negative() {
            b = -b;
        }
        let p = v.scale(&b);
        if !p.add(u).is_positive_from(n) || !p.sub(u).is_positive_from(n) {
            return None;
        }
        let mut term = initial.clone();
        let mut sum = Q::zero();
        for k in 1..n {
            let d = v.eval_i64(k);
            if d.is_zero() {
                return None;
            }
            sum += &term;
            term *= u.eval_i64(k) / d;
        }
        let error = term.abs() / (Q::one() - &self.bound);
        let scale = Q::from_integer(num_bigint::BigInt::from(10).pow(*digits));
        let low = Q::from_integer(self.lower.clone());
        ((&sum - &error) * &scale > low && (sum + error) * scale < low + Q::one()).then_some(())
    }
}
