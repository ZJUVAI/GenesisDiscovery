//! Compare last steps on a fixed budget. Both parents have positive remainders.
use super::{Kernel, Proof, Q, diagonal, q, small};
use num_traits::Signed;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone)]
pub enum Parent {
    Moving(Box<diagonal::Proof>),
    Cubic(Box<Proof>),
}

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    /// Difference between adjacent scores in the basis 1,u,v,u²,uv,v².
    pub drop: [Q; 6],
    /// Cleared score in n and y, by total degree then increasing power of y.
    pub score: [Q; 10],
}

impl Rule {
    pub fn value(&self, n: i64, y: &Q) -> Q {
        let mut value = q(0);
        let mut pos = 0;
        for i in 0..=3 {
            for j in 0..=i {
                value += &self.score[pos] * q(n).pow(i - j) * y.pow(j);
                pos += 1;
            }
        }
        value
    }

    pub fn check(&self, parent: &Parent) -> Option<()> {
        match parent {
            Parent::Moving(p) => p.identity()?,
            Parent::Cubic(p) if p.kernel == Kernel::Square => p.identity()?,
            _ => return None,
        }
        if !self.score.iter().chain(&self.drop).all(small)
            || self.drop.iter().any(Signed::is_negative)
            || !self.drop[0].is_positive()
        {
            return None;
        }
        // A cubic score and a quadratic difference. Check both on a complete grid.
        for n in 1..=4 {
            for y in 2..=5 {
                let a = y + 2 * n - 1;
                let source = match parent {
                    Parent::Moving(p) => {
                        q(y) * p.eval(n, y)
                            - q(a * (a + 1)) * (&p.denominator[0] + q(n) * &p.denominator[1])
                    }
                    Parent::Cubic(p) => {
                        p.eval(n, y) - q(a * a) * (&p.denominator[0] + q(n) * &p.denominator[1])
                    }
                };
                let u = n - 1;
                let v = y - 1;
                let change: Q = self
                    .drop
                    .iter()
                    .zip([1, u, v, u * u, u * v, v * v])
                    .map(|(c, b)| c * q(b))
                    .sum();
                if self.value(n, &q(y)) != source || source - self.value(n + 1, &q(y - 1)) != change
                {
                    return None;
                }
            }
        }
        Some(())
    }

    /// After checking the rule, verify the first endpoint with no further gain.
    pub fn endpoint(&self, x: &Q, b: u32, n: u32) -> Option<()> {
        if !small(x) || !x.is_positive() || n > b {
            return None;
        }
        let i = i64::from(n);
        let y = x + q(i64::from(b - n));
        ((n == 0 || self.value(i, &y).is_positive())
            && (n == b || !self.value(i + 1, &(y - q(1))).is_positive()))
        .then_some(())
    }
}

/// Positive divisors for the comparisons in the n and y directions.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub along_n: [u8; 6],
    pub along_y: [u8; 6],
}

impl Policy {
    pub fn check(&self, parent: &Parent, rule: &Rule) -> Option<()> {
        use expr::poly::{Poly, PolyLimits};
        let lim = PolyLimits::default();
        let eval = |coeff: &[Q], u: &Poly, v: &Poly| -> Option<Poly> {
            let mut out = Poly::zero();
            let mut terms = coeff.iter();
            for d in 0..=3 {
                for j in 0..=d {
                    let Some(c) = terms.next() else {
                        return Some(out);
                    };
                    let term = u
                        .pow(d - j, lim)
                        .ok()?
                        .mul(&v.pow(j, lim).ok()?, lim)
                        .ok()?;
                    out = out
                        .add(&term.mul(&Poly::constant(c.clone()), lim).ok()?, lim)
                        .ok()?;
                }
            }
            Some(out)
        };
        let positive = |f: &Poly| {
            f.terms().values().all(Signed::is_positive)
                && f.terms().keys().any(|m| !m.powers().contains_key("u"))
        };
        rule.check(parent)?;
        let u = Poly::var("u");
        let y = Poly::var("y");
        let n = u.add(&Poly::one(), lim).ok()?;
        let score = eval(&rule.score, &n, &y)?;
        for (along_n, coeff) in [(true, self.along_n), (false, self.along_y)] {
            let divisor = coeff.map(|a| q(a.into()));
            let here = eval(&divisor, &u, &y)?;
            let next_u = u.add(&Poly::from_i64(i64::from(along_n)), lim).ok()?;
            let next_y = y.add(&Poly::from_i64(i64::from(!along_n)), lim).ok()?;
            let there = eval(&divisor, &next_u, &next_y)?;
            let next = eval(&rule.score, &next_u.add(&Poly::one(), lim).ok()?, &next_y)?;
            let diff = score
                .mul(&there, lim)
                .ok()?
                .sub(&next.mul(&here, lim).ok()?, lim)
                .ok()?;
            if !positive(&here) || !positive(&(if along_n { diff } else { diff.neg() })) {
                return None;
            }
        }
        Some(())
    }
}
