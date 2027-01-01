//! Exact certificate for the minimum degree between two pairs of quadratics.
//! The upper witness is (1+p)/2, with p odd. The lower witness is
//! interpolation at rational points on the positive half of the interval.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub denominator: Z,
    /// Numerators in ascending odd powers, starting at x.
    pub odd: Vec<Z>,
    pub grid: u64,
    pub nodes: Vec<u64>,
}

fn binom(n: usize, k: usize) -> Z {
    (0..k).fold(Z::one(), |v, j| v * (n - j) / (j + 1))
}

// Multiply all Bernstein coefficients on [-1,1] by d!. Apply
// x=2z-1, then express z^i in the degree d Bernstein basis.
fn bernstein(p: &[Z]) -> (Vec<Z>, Z) {
    let d = p.len() - 1;
    let mut factorial = vec![Z::one()];
    for i in 1..=d {
        factorial.push(&factorial[i - 1] * i);
    }
    let mut result = vec![Z::zero(); d + 1];
    for i in 0..=d {
        let mut v = Z::zero();
        for (j, a) in p.iter().enumerate().skip(i) {
            let term = a * binom(j, i);
            if (j - i) % 2 == 0 {
                v += term;
            } else {
                v -= term;
            }
        }
        v <<= i;
        v *= &factorial[d - i];
        for j in i..=d {
            result[j] += &v * &factorial[j] / &factorial[j - i];
        }
    }
    (result, factorial[d].clone())
}

// The midpoint subdivision uses only additions and shifts. A node
// budget bounds verification even for a malformed certificate.
fn bounded(mut v: Vec<Z>, max: Z, budget: &mut usize, depth: usize) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    if v.iter().all(|x| !x.is_negative() && x <= &max) {
        return Some(());
    }
    let d = v.len() - 1;
    if depth == 0 || [0, d].iter().any(|&i| v[i].is_negative() || v[i] > max) {
        return None;
    }
    let mut l = vec![];
    let mut r = vec![];
    for k in (0..=d).rev() {
        l.push(&v[0] << k);
        r.push(&v[k] << k);
        for i in 0..k {
            v[i] = &v[i] + &v[i + 1];
        }
    }
    r.reverse();
    bounded(l, &max << d, budget, depth - 1)?;
    bounded(r, max << d, budget, depth - 1)
}

impl Certificate {
    /// Check that the minimum degree of a polynomial h with
    /// max(0,1-(Nx-1)^2) <= h <= min(1,(Nx+1)^2)
    /// throughout [-1,1] equals degree. Coefficients may be real.
    pub fn check(&self, n: u32, degree: usize) -> Option<()> {
        if n < 2
            || !(3..=65).contains(&degree)
            || degree.is_multiple_of(2)
            || self.odd.len() != degree.div_ceil(2)
            || self.nodes.len() != degree / 2
            || self.grid == 0
            || !self.denominator.is_positive()
            || self.denominator.bits() > 16384
            || self.odd.iter().any(|z| z.bits() > 16384)
            || self.odd.last()?.is_zero()
        {
            return None;
        }
        let n = Z::from(n);
        // Divide den*(1-p) by (1-Nx)^2 from the constant term.
        let mut f = vec![self.denominator.clone()];
        for i in 1..=degree {
            let mut c = &f[i - 1] * &n * 2;
            if i >= 2 {
                c -= &f[i - 2] * &n * &n;
            }
            if i % 2 == 1 {
                c -= &self.odd[i / 2];
            }
            f.push(c);
        }
        if !f.pop()?.is_zero() || !f.pop()?.is_zero() {
            return None;
        }
        let (v, factor) = bernstein(&f);
        bounded(v, factor * &self.denominator * 2, &mut 8192, 64)?;
        // Any lower degree interpolant yields g(x)=h(x)-h(-x),
        // with g(1/N)=1, |g|<=1 and g(x)=x R(x^2), deg R < nodes.len().
        let mut bound = Q::zero();
        let r = Q::new(Z::one(), n);
        let xs: Vec<_> = self
            .nodes
            .iter()
            .map(|&k| Q::new(k.into(), self.grid.into()))
            .collect();
        if xs[0] <= r || xs.last()? > &Q::one() || xs.windows(2).any(|v| v[0] >= v[1]) {
            return None;
        }
        for (i, x) in xs.iter().enumerate() {
            let mut term = &r / x;
            for (j, y) in xs.iter().enumerate() {
                if i != j {
                    term *= ((&r * &r - y * y) / (x * x - y * y)).abs();
                }
            }
            bound += term;
        }
        (bound < Q::one()).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_false_bounds() {
        // The cubic for N=3 has both required contacts, but p(1)=-9.
        let mut c = Certificate {
            denominator: 2.into(),
            odd: vec![9.into(), (-27).into()],
            grid: 12,
            nodes: vec![12],
        };
        assert!(c.check(3, 3).is_none());
        c.odd = vec![6.into(), (-8).into()];
        assert_eq!(c.check(2, 3), Some(()));
        c.nodes[0] = 6;
        assert!(c.check(2, 3).is_none());
        c.nodes[0] = 13;
        assert!(c.check(2, 3).is_none());
        c.grid = 0;
        assert!(c.check(2, 3).is_none());
    }

    #[test]
    fn interior_violation() {
        // 2-3x^2+2x^4 passes at both endpoints but exceeds 1 near zero.
        let (v, k) = bernstein(&[2.into(), 0.into(), (-3).into(), 0.into(), 2.into()]);
        assert!(bounded(v, k, &mut 100, 8).is_none());
    }
}

#[cfg(test)]
mod grid;
