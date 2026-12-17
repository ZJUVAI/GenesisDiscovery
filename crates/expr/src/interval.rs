//! Exact BigRational interval arithmetic for certified irrational counterexamples.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::fmt;
use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum IntervalError {
    #[error("invalid interval bounds: lower > upper")]
    InvalidBounds,
    #[error("division by interval containing zero")]
    DivisionByZero,
    #[error("square root of interval with negative lower bound")]
    NegativeSqrt,
    #[error("non-integer or unsupported exponent in interval arithmetic")]
    UnsupportedExponent,
}

/// Closed exact rational interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interval {
    lo: BigRational,
    hi: BigRational,
}

impl Interval {
    pub fn new(lo: BigRational, hi: BigRational) -> Result<Self, IntervalError> {
        if lo > hi {
            return Err(IntervalError::InvalidBounds);
        }
        Ok(Self { lo, hi })
    }

    pub fn point(v: BigRational) -> Self {
        Self {
            lo: v.clone(),
            hi: v,
        }
    }

    pub fn lo(&self) -> &BigRational {
        &self.lo
    }

    pub fn hi(&self) -> &BigRational {
        &self.hi
    }

    pub fn is_strictly_pos(&self) -> bool {
        self.lo.is_positive()
    }

    pub fn is_nonneg(&self) -> bool {
        !self.lo.is_negative()
    }

    pub fn is_strictly_neg(&self) -> bool {
        self.hi.is_negative()
    }

    pub fn is_nonpos(&self) -> bool {
        !self.hi.is_positive()
    }

    pub fn contains_zero(&self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -self.hi.clone(),
            hi: -self.lo.clone(),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo + &other.lo,
            hi: &self.hi + &other.hi,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo - &other.hi,
            hi: &self.hi - &other.lo,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        let p1 = &self.lo * &other.lo;
        let p2 = &self.lo * &other.hi;
        let p3 = &self.hi * &other.lo;
        let p4 = &self.hi * &other.hi;
        let lo = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi = p1.max(p2).max(p3).max(p4);
        Self { lo, hi }
    }

    pub fn div(&self, other: &Self) -> Result<Self, IntervalError> {
        if other.contains_zero() {
            return Err(IntervalError::DivisionByZero);
        }
        let inv = Self {
            lo: other.hi.recip(),
            hi: other.lo.recip(),
        };
        Ok(self.mul(&inv))
    }

    pub fn abs(&self) -> Self {
        if self.is_nonneg() {
            self.clone()
        } else if self.is_nonpos() {
            self.neg()
        } else {
            let max_abs = (-self.lo.clone()).max(self.hi.clone());
            Self {
                lo: BigRational::zero(),
                hi: max_abs,
            }
        }
    }

    pub fn pow_i32(&self, exp: i32) -> Result<Self, IntervalError> {
        if exp == 0 {
            return Ok(Self::point(BigRational::one()));
        }
        if exp < 0 {
            let pos = self.pow_u32(exp.unsigned_abs());
            return Self::point(BigRational::one()).div(&pos);
        }
        Ok(self.pow_u32(exp as u32))
    }

    fn pow_u32(&self, exp: u32) -> Self {
        if exp == 1 {
            return self.clone();
        }
        if exp.is_multiple_of(2) {
            // Even power: minimum is 0 if interval contains 0.
            let a = self.lo.pow(exp as i32);
            let b = self.hi.pow(exp as i32);
            if self.contains_zero() {
                Self {
                    lo: BigRational::zero(),
                    hi: a.max(b),
                }
            } else {
                Self {
                    lo: a.clone().min(b.clone()),
                    hi: a.max(b),
                }
            }
        } else {
            // Odd power: monotonically increasing.
            Self {
                lo: self.lo.pow(exp as i32),
                hi: self.hi.pow(exp as i32),
            }
        }
    }

    /// Certified exact rational bracket for `sqrt([lo, hi])`:
    /// returns `[l, u]` with `0 <= l <= u`, `l^2 <= lo`, and `hi <= u^2`.
    pub fn sqrt(&self, precision_bits: u32) -> Result<Self, IntervalError> {
        if self.lo.is_negative() {
            return Err(IntervalError::NegativeSqrt);
        }
        let bits = precision_bits.clamp(16, 1024);
        let l = sqrt_lower_bound(&self.lo, bits);
        let u = sqrt_upper_bound(&self.hi, bits);
        // Defensive invariant check: l^2 <= lo and u^2 >= hi.
        debug_assert!(&l * &l <= self.lo);
        debug_assert!(&u * &u >= self.hi);
        Ok(Self { lo: l, hi: u })
    }
}

/// Exact lower bound `l >= 0` with `l^2 <= x` using integer square root on scaled `x`.
fn sqrt_lower_bound(x: &BigRational, bits: u32) -> BigRational {
    if x.is_zero() {
        return BigRational::zero();
    }
    // Scale by 2^(2*bits): let k = floor(sqrt(x * 4^bits)) = isqrt(floor(x * 4^bits)).
    // Then (k / 2^bits)^2 = k^2 / 4^bits <= floor(x * 4^bits) / 4^bits <= x.
    let scale = BigInt::one() << (bits as usize);
    let scale_sq = BigInt::one() << ((2 * bits) as usize);
    let scaled = (x.numer() * &scale_sq) / x.denom();
    let k = scaled.sqrt();
    BigRational::new(k, scale)
}

/// Exact upper bound `u >= 0` with `u^2 >= x` using integer square root on scaled `x`.
fn sqrt_upper_bound(x: &BigRational, bits: u32) -> BigRational {
    if x.is_zero() {
        return BigRational::zero();
    }
    // Compute ceil(x * 4^bits) = (numer * 4^bits + denom - 1) / denom.
    // Let k = isqrt(ceil_scaled); if k^2 < ceil_scaled, k += 1.
    // Then (k / 2^bits)^2 = k^2 / 4^bits >= ceil_scaled / 4^bits >= x.
    let scale = BigInt::one() << (bits as usize);
    let scale_sq = BigInt::one() << ((2 * bits) as usize);
    let num = x.numer() * &scale_sq;
    let ceil_scaled = (&num + x.denom() - BigInt::one()) / x.denom();
    let mut k = ceil_scaled.sqrt();
    if &k * &k < ceil_scaled {
        k += BigInt::one();
    }
    BigRational::new(k, scale)
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lo, self.hi)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    #[test]
    fn sqrt_two_is_strictly_bracketed() -> Result<(), IntervalError> {
        let two = Interval::point(rat(2, 1));
        let s = two.sqrt(64)?;
        assert!(s.lo() * s.lo() <= rat(2, 1));
        assert!(s.hi() * s.hi() >= rat(2, 1));
        assert!(s.lo() > &rat(1414213, 1_000_000));
        assert!(s.hi() < &rat(1414214, 1_000_000));
        Ok(())
    }

    #[test]
    fn div_by_zero_rejected() {
        let a = Interval::point(rat(1, 1));
        let b = Interval::new(rat(-1, 1), rat(1, 1));
        assert!(b.is_ok());
        if let Ok(b_iv) = b {
            assert_eq!(a.div(&b_iv), Err(IntervalError::DivisionByZero));
        }
    }
}
