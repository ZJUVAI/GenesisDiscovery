//! Replay a cancellation with a moving lower limit. See tools/v9/DIAGONAL.md.
use super::{Q, q, small};
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub weights: [Q; 2],
    pub multiple: Q,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    /// Coefficients of 1, n, y, n², ny, y².
    pub numerator: [Q; 6],
    pub denominator: [Q; 2],
}

impl Proof {
    pub(super) fn eval(&self, n: i64, y: i64) -> Q {
        let [a, b, c, d, e, f] = &self.numerator;
        a + b * q(n) + c * q(y) + d * q(n * n) + e * q(n * y) + f * q(y * y)
    }
    /// H = W P/D. Check H(n,y)-H(n,y+1) = W(n,y)(y-1).
    /// W is positive for y>0. The ratio T(n,y)/T(n-1,y) is
    /// 1-y(y-1)/((y+2n-1)(y+2n)), hence T(n,y)<=1/y² for y>=1.
    pub fn identity(&self) -> Option<()> {
        let [a, b] = &self.denominator;
        if !self.numerator.iter().chain(&self.denominator).all(small)
            || b.is_negative()
            || !(a + b).is_positive()
        {
            return None;
        }
        // After clearing denominators the degree in each variable is at most four.
        for n in 1..=5 {
            let d = a + b * q(n);
            for y in 1..=5 {
                let u = q((2 * y + 1) * (y + 2 * n + 1));
                let v = q(y * (2 * y + 2 * n - 1));
                if &u * self.eval(n, y) - v * self.eval(n, y + 1) != u * q(y - 1) * &d {
                    return None;
                }
            }
        }
        Some(())
    }

    pub fn check(&self, g: &Goal) -> Option<()> {
        self.identity()?;
        if g.multiple.is_zero() || !g.weights.iter().chain([&g.multiple]).all(small) {
            return None;
        }
        let [a, b] = &self.denominator;
        let [u, v] = &g.weights;
        // T(n,n) = binom(4n,n) / (n binom(2n,n))².
        // H/T = P(n,n)/(2(4n-1)D(n)). Degree at most two.
        for n in 1..=3 {
            let d = a + b * q(n);
            let h = q(4 * n - 1);
            if q(2) * &d * (u * &h + v * q(n))
                != q(6) * &g.multiple * (q(2) * h * d + self.eval(n, n))
            {
                return None;
            }
        }
        Some(())
    }
}

/// A positive cofactor proves a single change in the direction of improvement.
#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
pub struct Crossing {
    pub slope: Q,
    /// Basis 1, n-1, y, (n-1)², (n-1)y, y².
    pub cofactor: [Q; 6],
}

impl Crossing {
    pub fn check(&self, p: &Proof) -> Option<()> {
        p.identity()?;
        if !small(&self.slope)
            || !self.slope.is_positive()
            || !self.cofactor.iter().all(|v| small(v) && !v.is_negative())
            || !self.cofactor[0].is_positive()
        {
            return None;
        }
        let [a, b, c, d, e, f] = &self.cofactor;
        // H(n,y)-T(n-1,y) has the sign of the left polynomial.
        // Both polynomials have total degree at most three.
        for n in 1..=4 {
            let den = &p.denominator[0] + q(n) * &p.denominator[1];
            for y in 1..=4 {
                let m = n - 1;
                let factor = a + b * q(m) + c * q(y) + d * q(m * m) + e * q(m * y) + f * q(y * y);
                if q(y) * p.eval(n, y) - &den * q((y + 2 * n - 1) * (y + 2 * n))
                    != (q(y) - &self.slope * q(n)) * factor
                {
                    return None;
                }
            }
        }
        Some(())
    }

    /// Given a checked crossing, validate the least minimizer at fixed cost.
    pub fn endpoint(&self, x: &Q, budget: u32, n: u32) -> Option<()> {
        if !small(x)
            || !x.is_positive()
            || n > budget
            || !small(&self.slope)
            || !self.slope.is_positive()
        {
            return None;
        }
        let z = x + q(i64::from(budget));
        let step = q(1) + &self.slope;
        let i = i64::from(n);
        ((n == 0 || q(i) * &step < z) && (n == budget || q(i + 1) * step >= z)).then_some(())
    }
}
