//! Check two rational primitives for the binomial series in BINOMIAL_LOG.md.
pub mod integer;
pub mod odd;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub h: u8,
    pub z: Q,
    /// Weights of 1, 1/(2n-1), 1/(2n+1). Start at n=1.
    pub weights: [Q; 3],
    pub offset: Q,
    pub multiple: Q,
    pub argument: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub poles: Vec<Q>,
    pub log: Q,
    pub polynomial: Vec<Q>,
}

impl Proof {
    /// Check both derivatives for the entire small branch. After clearing
    /// denominators the degrees in t=r² are at most h+1 and h-1.
    pub fn primitives(&self, h: u8) -> Option<()> {
        if !(1..=12).contains(&h)
            || self.poles.len() != usize::from(h)
            || self.polynomial.len() != usize::from(h)
            || !self
                .poles
                .iter()
                .chain(&self.polynomial)
                .chain([&self.log])
                .all(small)
        {
            return None;
        }
        for v in 1..=i64::from(h) + 2 {
            let t = q(-v);
            let u = q(1) - &t;
            let mut left = q(1) / &t + &self.log / &u;
            let mut right = q(0);
            for (i, (a, b)) in self.poles.iter().zip(&self.polynomial).enumerate() {
                let j = i as i32 + 1;
                left += a * (q(1) + q(i64::from(2 * j - 1)) * &t) / u.pow(j + 1);
                right += b * q(i64::from(2 * j - 1)) * t.pow(j - 1);
            }
            if left * &t * u.pow(i32::from(h) + 1) != q(1) || right != u.pow(i32::from(h) - 1) {
                return None;
            }
        }
        Some(())
    }

    pub fn check(&self, g: &Goal) -> Option<()> {
        self.primitives(g.h)?;
        if !g
            .weights
            .iter()
            .chain([&g.z, &g.offset, &g.multiple, &g.argument])
            .all(small)
            || g.argument <= q(1)
            || g.weights.iter().all(Zero::is_zero)
        {
            return None;
        }
        let r = (&g.argument - q(1)) / (&g.argument + q(1));
        let t = &r * &r;
        let u = q(1) - &t;
        let den = q(1) - q(2 * i64::from(g.h) + 1) * &t;
        let x = &r * u.pow(i32::from(g.h));
        if !den.is_positive() || &x * &x != g.z {
            return None;
        }
        let mut a = -q(1) / &r;
        let mut b = q(0);
        for (i, (p, c)) in self.poles.iter().zip(&self.polynomial).enumerate() {
            a += p * &r / u.pow(i as i32 + 1);
            b += c * &r * t.pow(i as i32);
        }
        let [w, m, p] = &g.weights;
        let value = w * (q(1) / den - q(1)) + m * (&x * a + q(1)) + p * (b / &x - q(1));
        (value == g.offset && m * x * &self.log / q(2) == g.multiple).then_some(())
    }
}
fn small(x: &Q) -> bool {
    x.denom().is_positive() && x.numer().bits().max(x.denom().bits()) <= 256
}
