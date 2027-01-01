//! Check a two-index cancellation for every positive real shift.
//! The tail and the normalization are derived in tools/v9/SHIFTED_WZ.md.
pub mod cancellation;
pub mod centered;
pub mod diagonal;
pub mod endpoint;
pub mod periodic;
pub mod tail;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn small(x: &Q) -> bool {
    x.denom().is_positive() && x.numer().bits().max(x.denom().bits()) <= 128
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub enum Kernel {
    #[default]
    Square,
    Triple,
    HalfAlternating,
    HalfOrdinary,
}
impl Kernel {
    pub fn half_sign(self) -> Option<i64> {
        match self {
            Self::HalfAlternating => Some(1),
            Self::HalfOrdinary => Some(-1),
            _ => None,
        }
    }
    fn square(&self) -> bool {
        *self == Self::Square
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    #[serde(default, skip_serializing_if = "Kernel::square")]
    pub kernel: Kernel,
    pub weights: [Q; 2],
    pub multiple: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    #[serde(default, skip_serializing_if = "Kernel::square")]
    pub kernel: Kernel,
    /// Increasing total degree, then increasing degree in the shift.
    pub numerator: [Q; 10],
    pub denominator: [Q; 2],
}

impl Proof {
    fn eval(&self, n: i64, x: i64) -> Q {
        let mut t = q(0);
        let mut index = 0;
        for degree in 0..=3 {
            for j in 0..=degree {
                t += &self.numerator[index] * q(n.pow(degree - j) * x.pow(j));
                index += 1;
            }
        }
        t
    }
    pub fn identity(&self) -> Option<()> {
        let [d, e] = &self.denominator;
        if !self.numerator.iter().chain(&self.denominator).all(small)
            || e.is_negative()
            || !(d + e).is_positive()
        {
            return None;
        }
        if let Some(sign) = self.kernel.half_sign() {
            // Degree <= 2 ensures the boundary tends to zero even at n=1.
            if self.numerator[6..].iter().any(|v| !v.is_zero()) {
                return None;
            }
            // Total degree <= 4 after clearing the denominators.
            for n in 1..=5 {
                for x in 1..=5 {
                    let b = x + 2 * n;
                    let c = x + n;
                    let lhs =
                        q(b * c) * self.eval(n, x) + q(sign * x * (c - 1)) * self.eval(n, x + 1);
                    let rhs = (d + e * q(n)) * q((b - 1) * b * c - sign * n * n * (c - 1));
                    if lhs != rhs {
                        return None;
                    }
                }
            }
            return Some(());
        }
        if self.kernel == Kernel::Triple {
            // Degree at most seven after multiplying by the linear D.
            for n in 1..=8i64 {
                let den = d + e * q(n);
                for x in 1..=8i64 {
                    let u = x + 2 * n - 2;
                    let v = x + 3 * n - 1;
                    let w = x + n - 1;
                    let left = q(w * (w + 1) * u * (u + 1)) * self.eval(n, x + 2)
                        - q((u + 2) * (u + 3) * (v + 1) * (v + 2)) * self.eval(n, x);
                    let right = -q(n * (n + 1) * w * u * (u + 1) * (2 * u + 5)
                        + (2 * u + 1) * v * (v + 1) * (v + 2) * (u + 2) * (u + 3))
                        * &den;
                    if left != right {
                        return None;
                    }
                }
            }
            return Some(());
        }
        // The cleared residual has total degree at most six.
        for n in 1..=7i64 {
            let den = d + e * q(n);
            for x in 1..=7i64 {
                let a = x + 2 * n - 1;
                let b = a + 1;
                let c = x + n - 1;
                let lhs = q(x * x * c) * self.eval(n, x + 1) - q(b * b * (c + 1)) * self.eval(n, x);
                let rhs = q(n.pow(4) * c - a * a * b * b * (c + 1)) * &den;
                if lhs != rhs {
                    return None;
                }
            }
        }
        Some(())
    }
    pub fn check(&self, g: &Goal) -> Option<()> {
        self.identity()?;
        if self.kernel != g.kernel
            || !g.weights.iter().chain([&g.multiple]).all(small)
            || g.multiple.is_zero()
        {
            return None;
        }
        let [u, v] = &g.weights;
        // Both polynomials at x=1 have degree at most four.
        for n in 1..=5 {
            let den = &self.denominator[0] + q(n) * &self.denominator[1];
            if let Some(sign) = self.kernel.half_sign() {
                // At x=1/2 the initial sum is 4 G or pi^2/2.
                let factor = if sign == 1 { q(4) } else { q(1) / q(2) };
                let half = self.eval(n, 0) * q(3) / q(8) + self.eval(n, 1) * q(3) / q(4)
                    - self.eval(n, 2) / q(8);
                if q(2 * sign) * &g.multiple * half != factor * den * (q(2 * n - 1) * u + q(n) * v)
                {
                    return None;
                }
            } else if self.kernel == Kernel::Triple {
                if -q(12) * &g.multiple * self.eval(n, 1)
                    != q(2 * n) * den * (q(2 * n - 1) * u + q(n) * v)
                {
                    return None;
                }
            } else if &g.multiple * q(2 * n - 1) * self.eval(n, 1)
                != den * q(n * n) * (q(2 * n - 1) * u + q(n) * v)
            {
                return None;
            }
        }
        Some(())
    }
}

/// Divide a truncated series by (a-t), with positive constant a.
fn divide(v: &mut [Q], a: &Q) {
    v[0] /= a;
    for j in 1..v.len() {
        v[j] = (&v[j] + &v[j - 1]) / a;
    }
}

impl Proof {
    /// Enclose zeta(3+j,x), j=0..depth, by expanding at x-t.
    /// Each pair is a lower bound and an upper bound.
    pub fn enclose(&self, x: &Q, count: usize, depth: usize) -> Option<Vec<[Q; 2]>> {
        self.enclose_with_tail(x, count, depth, &[])
    }

    /// Apply only validated tail differences. An empty path gives the original bound.
    pub fn enclose_with_tail(
        &self,
        x: &Q,
        count: usize,
        depth: usize,
        path: &[tail::Step],
    ) -> Option<Vec<[Q; 2]>> {
        if self.kernel != Kernel::Square
            || !x.is_positive()
            || !small(x)
            || !(1..=64).contains(&count)
            || depth > 8
            || x.numer().bits().max(x.denom().bits()) > 12
        {
            return None;
        }
        tail::check(count, path)?;
        self.identity()?;
        let mut sum = vec![q(0); depth + 1];
        let mut f = sum.clone();
        f[0] = q(1);
        for _ in 0..3 {
            divide(&mut f, x);
        }
        for n in 1..=count as i64 {
            let a = x + q(2 * n - 1);
            let c = x + q(n - 1);
            let d = &self.denominator[0] + q(n) * &self.denominator[1];
            for _ in 0..2 {
                divide(&mut f, &a);
            }
            // Horner evaluation in the ring of truncated series.
            let p = &self.numerator;
            let mut top = vec![q(0); 4];
            for term in [
                p[9].clone(),
                &p[5] + &p[8] * q(n),
                &p[2] + &p[4] * q(n) + &p[7] * q(n * n),
                self.eval(n, 0),
            ] {
                for j in (1..4).rev() {
                    top[j] = &top[j] * x - &top[j - 1];
                }
                top[0] = &top[0] * x + term;
            }
            for j in 0..=depth {
                let value: Q = (0..=j.min(3)).map(|k| &top[k] * &f[j - k]).sum();
                sum[j] += value / &d;
            }
            {
                for j in (1..=depth).rev() {
                    f[j] = &f[j] * &c - &f[j - 1];
                }
                f[0] *= &c;
                divide(&mut f, &(&c + q(1)));
                for _ in 0..2 {
                    divide(&mut f, &(&a + q(1)));
                }
                for v in &mut f {
                    *v *= q(n.pow(4));
                }
            }
        }
        // f now holds the first residual summand. Bound all subsequent
        // coefficients by the telescoping rising-factorial ratio.
        let m = q(2 * count as i64);
        let ratio = x * x / (&m * (x + &m + q(1)));
        let mut output = vec![];
        for (j, value) in sum.into_iter().enumerate() {
            let norm = q(((j + 1) * (j + 2) / 2) as i64);
            let lower = (value + &f[j]) / &norm;
            let upper = &lower + &f[j] * &ratio / norm;
            output.push([lower, upper]);
        }
        tail::refine(x, count, path, f, &mut output)?;
        Some(output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shifted_bounds() {
        let p = Proof {
            kernel: Kernel::Square,
            numerator: [-4, 23, 10, -45, -37, -8, 30, 34, 14, 2].map(q),
            denominator: [q(-4), q(8)],
        };
        assert!(p.enclose(&q(0), 1, 0).is_none());
        assert!(p.enclose(&q(1), 65, 0).is_none());
        assert!(p.enclose(&q(1), 1, 9).is_none());
        let first = p.enclose(&q(1), 1, 0);
        assert_eq!(
            first.map(|v| v[0][0].clone()),
            Some(q(19) / q(16) + q(1) / q(72))
        );
    }
}
