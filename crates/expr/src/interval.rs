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
        if exp == i32::MIN
            || !crate::ast::power_fits(&self.lo, exp.unsigned_abs())
            || !crate::ast::power_fits(&self.hi, exp.unsigned_abs())
        {
            return Err(IntervalError::UnsupportedExponent);
        }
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
        self.nth_root(2, precision_bits)
    }

    /// Certified exact rational bracket for `[lo, hi]^(1/deg)` (`deg in 2..=256`, `lo >= 0`):
    /// returns `[l, u]` with `0 <= l <= u`, `l^deg <= lo`, and `hi <= u^deg`.
    pub fn nth_root(&self, deg: u32, precision_bits: u32) -> Result<Self, IntervalError> {
        if !(2..=256).contains(&deg) {
            return Err(IntervalError::UnsupportedExponent);
        }
        if self.lo.is_negative() {
            return Err(IntervalError::NegativeSqrt);
        }
        // Bound the temporary integer size for high root degrees.
        let bits = precision_bits.clamp(16, 1024).min(32768 / deg);
        let l = nth_root_lower_bound(&self.lo, deg, bits);
        let u = nth_root_upper_bound(&self.hi, deg, bits);
        debug_assert!(l.pow(deg as i32) <= self.lo);
        debug_assert!(u.pow(deg as i32) >= self.hi);
        Ok(Self { lo: l, hi: u })
    }
}

/// Exact lower bound `l >= 0` with `l^deg <= x` using integer `deg`-th root on scaled `x`.
fn nth_root_lower_bound(x: &BigRational, deg: u32, bits: u32) -> BigRational {
    if x.is_zero() {
        return BigRational::zero();
    }
    let scale = BigInt::one() << (bits as usize);
    let scale_pow = BigInt::one() << ((deg * bits) as usize);
    let scaled = (x.numer() * &scale_pow) / x.denom();
    let k = scaled.nth_root(deg);
    BigRational::new(k, scale)
}

/// Exact upper bound `u >= 0` with `u^deg >= x` using integer `deg`-th root on scaled `x`.
fn nth_root_upper_bound(x: &BigRational, deg: u32, bits: u32) -> BigRational {
    if x.is_zero() {
        return BigRational::zero();
    }
    let scale = BigInt::one() << (bits as usize);
    let scale_pow = BigInt::one() << ((deg * bits) as usize);
    let num = x.numer() * &scale_pow;
    let ceil_scaled = (&num + x.denom() - BigInt::one()) / x.denom();
    let mut k = ceil_scaled.nth_root(deg);
    if k.pow(deg) < ceil_scaled {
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

#[cfg(test)]
mod power_tests {
    use super::*;
    use crate::parse;
    use std::collections::BTreeMap;

    #[test]
    fn variable_exponents_enclose_the_exact_value() -> Result<(), Box<dyn std::error::Error>> {
        let e = parse("x^y")?;
        for q in [7, 8, 32, 97, 256] {
            let x = BigRational::from_integer(2.into());
            let env = BTreeMap::from([
                ("x".into(), Interval::point(x.clone())),
                (
                    "y".into(),
                    Interval::point(BigRational::new(1.into(), q.into())),
                ),
            ]);
            let r = e.eval_interval(&env, 64)?;
            assert!(r.lo().pow(q) <= x && r.hi().pow(q) >= x);
        }
        for s in ["(-1)^(1/7)", "0^(-1/8)", "2^(1/257)"] {
            assert!(parse(s)?.eval_interval(&BTreeMap::new(), 64).is_err());
        }
        Ok(())
    }
}
