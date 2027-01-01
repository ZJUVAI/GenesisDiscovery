//! Fixed-point intervals for the six target constants. No floating point decisions.
use num_bigint::BigInt as I;
use num_traits::{One, Signed, Zero};

pub struct Target {
    pub scale: I,
    pub value: I,
    pub radius: I,
}

fn atan(scale: &I, d: u64, alt: bool) -> I {
    let mut t = scale / d;
    let mut sum = I::zero();
    let mut k = 1u64;
    while !t.is_zero() {
        let v = &t / k;
        if alt && k % 4 == 3 {
            sum -= v
        } else {
            sum += v
        }
        t /= d * d;
        k += 2;
    }
    sum
}

impl Target {
    pub fn new(name: &str, digits: usize) -> Self {
        assert!((40..=5000).contains(&digits));
        let scale = I::from(10).pow((digits + 24) as u32);
        let pi = || atan(&scale, 5, true) * 16u32 - atan(&scale, 239, true) * 4u32;
        let value = match name {
            "pi" => pi(),
            "ln2" => atan(&scale, 3, false) * 2,
            "e" => {
                let mut sum = scale.clone();
                let mut t = scale.clone();
                for n in 1u64.. {
                    t /= n;
                    if t.is_zero() {
                        break;
                    }
                    sum += &t;
                }
                sum
            }
            "zeta2" => pi().pow(2) / (&scale * 6),
            "zeta3" => {
                // Apery's alternating central binomial series. The ratio is < 1/4.
                let mut t = &scale * 5u32 / 4u32;
                let mut sum = I::zero();
                for k in 1u64.. {
                    if t.is_zero() {
                        break;
                    }
                    if k % 2 == 1 {
                        sum += &t
                    } else {
                        sum -= &t
                    }
                    t *= k.pow(3);
                    t /= 2 * (2 * k + 1) * (k + 1).pow(2);
                }
                sum
            }
            "catalan" => {
                // Euler transform. Integrate x^(2k)*(-log x) on [0,1].
                // The remaining positive tail is bounded by 2^(-n).
                let n = scale.bits() + 2;
                let mut weight = (I::one() << n) - 1u32;
                let mut binomial = I::one();
                let mut sum = I::zero();
                for k in 0..n {
                    let t = &weight / (2 * k + 1).pow(2);
                    if k % 2 == 0 {
                        sum += t
                    } else {
                        sum -= t
                    }
                    binomial *= n - k;
                    binomial /= k + 1;
                    weight -= &binomial;
                }
                (sum * &scale) >> n
            }
            _ => panic!("unknown target"),
        };
        // < 20000 terms, each rounding costs < 2 units before prefactors.
        // The Euler transform uses a binary scale at least four times as large.
        Self {
            scale,
            value,
            radius: I::from(100_000_000),
        }
    }

    pub fn matches(&self, m: [i64; 4], p: &I, q: &I, digits: usize) -> bool {
        let [a, b, c, d] = m;
        if q.is_zero() || a * d == b * c {
            return false;
        }
        let Some(want) = rounded(p, q, digits) else {
            return false;
        };
        [-1i32, 1].iter().all(|&sign| {
            let x = &self.value + &self.radius * sign;
            let num = &x * a + &self.scale * b;
            let den = &x * c + &self.scale * d;
            den.abs() > &self.radius * (2 * c.abs())
                && rounded(&num, &den, digits) == Some(want.clone())
        })
    }
}

// Signed significand and decimal exponent. Reject exact half-way ties.
fn rounded(p: &I, q: &I, digits: usize) -> Option<(I, i32)> {
    if p.is_zero() || q.is_zero() {
        return None;
    }
    let mut x = p.abs();
    let mut y = q.abs();
    let mut e =
        ((x.bits() as i64 - y.bits() as i64) as f64 * std::f64::consts::LOG10_2).floor() as i32;
    if e > 0 {
        y *= I::from(10).pow(e as u32)
    } else {
        x *= I::from(10).pow((-e) as u32)
    }
    while x < y {
        x *= 10;
        e -= 1
    }
    while x >= &y * 10 {
        y *= 10;
        e += 1
    }
    x *= I::from(10).pow(digits as u32 - 1);
    let mut z = &x / &y;
    let r = (x - &z * &y) * 2;
    if r == y {
        return None;
    }
    if r > y {
        z += 1
    }
    if z == I::from(10).pow(digits as u32) {
        z /= 10;
        e += 1
    }
    Some((if p.sign() == q.sign() { z } else { -z }, e))
}

#[cfg(test)]
mod boundary_tests {
    use super::*;
    #[test]
    fn half_and_near_pole() {
        let q = I::from(10_000);
        for sign in [-1i32, 1] {
            assert_eq!(rounded(&I::from(12500 * sign), &q, 2), None);
            assert_eq!(
                rounded(&I::from(12499 * sign), &q, 2),
                Some((I::from(12 * sign), 0))
            );
            assert_eq!(
                rounded(&I::from(12501 * sign), &q, 2),
                Some((I::from(13 * sign), 0))
            );
        }
        let mut t = Target {
            scale: I::from(10).pow(160),
            value: I::from(10).pow(160) + 1,
            radius: I::from(1),
        };
        let m = [0, 1, 1, -1];
        assert!(!t.matches(m, &t.scale, &I::from(1), 100));
        let delta = I::from(10).pow(110);
        t.value = &t.scale + &delta;
        assert!(t.matches(m, &t.scale, &delta, 100));
        assert!(!t.matches(m, &t.scale, &I::zero(), 100));
    }
}
