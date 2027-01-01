//! Verify a fitted direction using only the initial term and its rational ratio.
use super::{Q, cubic, q, slow_identity, small};
use crate::UniPoly;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub log: bool,
    pub initial: Q,
    pub ratio: [UniPoly; 2],
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub slopes: [u8; 4],
    pub slow: [Q; 4],
    pub slow_step: [Q; 10],
    pub fast: [Q; 10],
    pub scale: [Q; 5],
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linear: Option<Linear>,
}

/// P and U have a common denominator 1 + slope*n.
/// Only terms divisible by n can extend the degree of P.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Linear {
    pub slope: Q,
    pub top: [Q; 4],
}

#[derive(Deserialize)]
#[serde(untagged)]
pub enum Request {
    Direct(super::Goal),
    Ratio(Goal),
}
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum Certificate {
    Direct(Box<super::Proof>),
    Ratio(Box<Proof>),
}
impl Certificate {
    pub fn check(&self, g: &Request) -> Option<()> {
        match (self, g) {
            (Self::Direct(p), Request::Direct(g)) => p.check(g),
            (Self::Ratio(p), Request::Ratio(g)) => p.check(g),
            _ => None,
        }
    }
}

fn rising(x: &Q, d: u8) -> Q {
    (0..d).map(|j| x + q(j.into())).product()
}

struct Point {
    a: Q,
    top: [Q; 3],
    bottom: [Q; 3],
}

impl Proof {
    fn point(&self, log: bool, n: i64) -> Point {
        let [s, b, c, d] = self.slopes;
        let a = q(3) / q(2) + q(n * i64::from(s));
        let top = std::array::from_fn(|i| {
            let start = if log && i > 0 { q(1) / q(2) } else { q(1) };
            start + q(n * i64::from([b, c, d][i]))
        });
        let bottom = std::array::from_fn(|i| &a + q(1) - &top[i]);
        Point { a, top, bottom }
    }

    fn divisor(&self, n: i64) -> Q {
        self.linear
            .as_ref()
            .map_or_else(|| q(1), |l| q(1) + q(n) * &l.slope)
    }

    fn numerator(&self, n: i64, k: i64) -> Q {
        let mut p = cubic(&self.fast, n, k);
        if let Some(l) = &self.linear {
            for (i, c) in (0..4).zip(&l.top) {
                p += c * q(n.pow(4 - i) * k.pow(i));
            }
        }
        p
    }

    fn scale_at(&self, n: i64) -> Q {
        self.scale.iter().rev().fold(q(0), |v, c| v * q(n) + c)
    }

    // Positive coefficients in the binomial basis imply positivity
    // on the nonnegative integer lattice. Both degrees are at most four.
    fn decreasing(&self, log: bool) -> Option<()> {
        let mut grid = Vec::new();
        for n in 0..=4 {
            let p = self.point(log, n);
            let mut row = Vec::new();
            for k in 0..=4 {
                let prod = |v: &[Q; 3]| v.iter().map(|x| x + q(k)).product::<Q>();
                row.push(
                    (&p.a + q(2 * k)) * prod(&p.bottom) - (&p.a + q(2 * k + 2)) * prod(&p.top),
                );
            }
            differences(&mut row);
            grid.push(row);
        }
        if !grid[0][0].is_positive() {
            return None;
        }
        for k in 0..=4 {
            let mut col: Vec<_> = grid.iter().map(|r| r[k].clone()).collect();
            differences(&mut col);
            if col.iter().any(Signed::is_negative) {
                return None;
            }
        }
        Some(())
    }

    fn boundary(&self, log: bool, n: i64) -> (Q, Q) {
        let point = self.point(log, n);
        let mut step = self.scale_at(n) / self.divisor(n);
        let mut multiplier = self.numerator(n, 0) / self.divisor(n);
        for i in 0..3 {
            let b = self.slopes[i + 1];
            let d = self.slopes[0] - b;
            step *= rising(&point.top[i], b) / rising(&point.bottom[i], d);
            multiplier /= rising(&point.bottom[i], d - 1);
        }
        (step, multiplier)
    }

    // When |r| tends to one, |r(n)| = 1 - c/n + O(1/n²).
    // c > 1 makes the product times the linear bound tend to zero.
    fn decay(&self, log: bool, order: usize) -> Option<Q> {
        if self.linear.is_some() || self.scale[order].is_zero() {
            return None;
        }
        let point = self.point(log, 0);
        let mut c = if order == 0 {
            q(0)
        } else {
            -&self.scale[order - 1] / &self.scale[order]
        };
        for i in 0..3 {
            let t = self.slopes[i + 1];
            let d = self.slopes[0] - t;
            for j in 0..d {
                c += (&point.bottom[i] + q(j.into())) / q(d.into());
            }
            for j in 0..t {
                c -= (&point.top[i] + q(j.into())) / q(t.into());
            }
        }
        Some(c)
    }

    pub fn check(&self, g: &Goal) -> Option<()> {
        let [s, b, c, d] = self.slopes;
        if !(1..=3).contains(&s)
            || [b, c, d].iter().any(|&i| i >= s)
            || !self.fast.iter().chain(&self.scale).all(small)
            || !small(&g.initial)
            || g.initial.is_zero()
            || g.ratio.iter().any(|p| {
                p.coeffs.len() > 17
                    || p.coeffs.last().is_none_or(Zero::is_zero)
                    || !p.coeffs.iter().all(small)
            })
        {
            return None;
        }
        let width = 3 * s - b - c - d;
        let order = (2 * width).checked_sub(3 * s)?;
        if width > 5 || order > 4 {
            return None;
        }
        let (order, divisor) = if let Some(l) = &self.linear {
            // No nonnegative integer zero. A negative slope below -1
            // gives a root strictly between 0 and 1.
            if width != 5
                || order != 1
                || !small(&l.slope)
                || !l.top.iter().all(small)
                || !(l.slope.is_positive() || l.slope < q(-1))
            {
                return None;
            }
            (order + 1, l.slope.abs())
        } else {
            (order, q(1))
        };
        let count = usize::from(width * (width - 1) / 2);
        if self.fast[count..].iter().any(|x| !x.is_zero())
            || self.scale[usize::from(order) + 1..]
                .iter()
                .any(|x| !x.is_zero())
        {
            return None;
        }
        let power = |v: u8| i64::from(v).pow(v.into());
        let leading = self.scale[usize::from(order)].abs() * q(power(b) * power(c) * power(d));
        let bound = divisor * q(power(s - b) * power(s - c) * power(s - d));
        if leading > bound || (leading == bound && self.decay(g.log, order.into())? <= q(1)) {
            return None;
        }
        slow_identity(&self.slow, &self.slow_step)?;
        self.decreasing(g.log)?;
        // One optional linear factor raises the n degree to seven.
        for n in 0..=7 {
            let p = self.point(g.log, n);
            for k in 0..=6 {
                let mut here = self.numerator(n, k);
                let mut next = self.numerator(n, k + 1);
                let mut left = (&p.a + q(2 * k)) * self.divisor(n);
                let mut right = self.scale_at(n) * (&p.a + q(2 * k + i64::from(s)));
                for i in 0..3 {
                    let t = self.slopes[i + 1];
                    let gap = s - t;
                    let x = &p.top[i] + q(k);
                    let y = &p.bottom[i] + q(k);
                    here *= &y + q(i64::from(gap) - 1);
                    next *= &x;
                    left *= rising(&y, gap);
                    right *= rising(&x, t);
                }
                if here + next != left - right {
                    return None;
                }
            }
        }
        let [num, den] = &g.ratio;
        if den.eval_i64(1).is_zero() || !den.is_nonzero_from(2) {
            return None;
        }
        let factor = if g.log { q(2) } else { q(1) };
        if self.boundary(g.log, 0).1 != factor * &g.initial {
            return None;
        }
        // V(n+1) r(n) H(n+1) = U(n+1) H(n) for H at k=0.
        // Clearing cancels one common divisor. Degree <= 16 + 6 + 4 + 2.
        for n in 0..=28 {
            let (step, h) = self.boundary(g.log, n);
            if den.eval_i64(n + 1) * step * self.boundary(g.log, n + 1).1 != num.eval_i64(n + 1) * h
            {
                return None;
            }
        }
        Some(())
    }
}

fn differences(values: &mut [Q]) {
    for i in 1..values.len() {
        for j in (i..values.len()).rev() {
            values[j] = &values[j] - &values[j - 1];
        }
    }
}
