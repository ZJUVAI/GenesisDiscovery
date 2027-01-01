//! Certify uniqueness at a given degree from a scale and relative values.
pub mod grid;
pub mod log_series;
pub mod simplex;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

pub type Point = [u8; 3];
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub degree: u8,
    pub anchor: Q,
    pub samples: Vec<(Point, [Q; 2])>,
}
fn small(q: &Q) -> bool {
    q.numer().bits().max(q.denom().bits()) <= 512
}

fn eval(v: &[Q], r: &[Q]) -> Q {
    v.iter().zip(r).map(|(a, b)| a * b).sum()
}
fn monomials(d: u8, x: u8, y: u8) -> Vec<Q> {
    let mut v = vec![];
    for k in 0..=d {
        for j in 0..=k {
            let mut a = 1u64;
            for _ in 0..j {
                a *= u64::from(x);
            }
            for _ in j..k {
                a *= u64::from(y);
            }
            v.push(Q::from_integer(a.into()));
        }
    }
    v
}

pub fn unique(answer: &[Q], g: &Goal) -> Option<()> {
    let d = g.degree;
    if !(1..=5).contains(&d) || !small(&g.anchor) || g.anchor.is_zero() {
        return None;
    }
    let n = usize::from((d + 1) * (d + 2) / 2);
    if answer.len() != n
        || !answer.iter().all(small)
        || answer.iter().sum::<Q>() != g.anchor
        || g.samples.len() >= n
    {
        return None;
    }
    let mut rows = vec![vec![Q::one(); n]];
    for ([x, y, s], [u, v]) in &g.samples {
        if !(1..=2 * d).contains(x) || !(1..=2 * d).contains(y) || *s > 1 || !small(u) || !small(v)
        {
            return None;
        }
        let a = monomials(d, *x, *y);
        let b = monomials(d, x + 1, y + s);
        let both = u.is_zero() && v.is_zero();
        if both != (eval(answer, &a).is_zero() && eval(answer, &b).is_zero()) {
            return None;
        }
        if both {
            rows.extend([a, b]);
        } else {
            let r: Vec<_> = a.iter().zip(&b).map(|(x, y)| v * x - u * y).collect();
            if !eval(answer, &r).is_zero() {
                return None;
            }
            rows.push(r);
        }
    }
    if rows.len() != n {
        return None;
    }
    // Check independence in the original matrix including the anchor.
    for k in 0..n {
        let index = (k..n).find(|&i| !rows[i][k].is_zero())?;
        rows.swap(index, k);
        let (done, rest) = rows.split_at_mut(k + 1);
        let p = &done[k];
        for r in rest {
            let z = &r[k] / &p[k];
            for j in k..n {
                r[j] -= &z * &p[j];
            }
        }
    }
    Some(())
}

/// Multiplication by 1+c(p-q)^2 preserves every diagonal ratio and
/// every zero. The value at (1,1) also stays fixed.
#[derive(Serialize, Deserialize)]
pub struct Twin {
    pub multiplier: Q,
    pub coeffs: Vec<Q>,
}
impl Twin {
    pub fn check(&self, seed: &[Q]) -> Option<()> {
        if !matches!(seed.len(), 1 | 3 | 6 | 10)
            || !seed.iter().all(small)
            || seed.iter().sum::<Q>().is_zero()
            || !small(&self.multiplier)
            || self.multiplier <= Q::zero()
        {
            return None;
        }
        let d = match seed.len() {
            1 => 0,
            3 => 1,
            6 => 2,
            _ => 3,
        };
        if self.coeffs.len() != (d + 3) * (d + 4) / 2 || !self.coeffs.iter().all(small) {
            return None;
        }
        // Both sides have degree <= d+2 in each variable.
        for x in 1..=d + 3 {
            for y in 1..=d + 3 {
                let row = monomials((d + 2) as u8, x as u8, y as u8);
                let diff = Q::from_integer((x as i64 - y as i64).into());
                if eval(&self.coeffs, &row)
                    != eval(seed, &row) * (Q::one() + &self.multiplier * diff.pow(2))
                {
                    return None;
                }
            }
        }
        Some(())
    }
}
