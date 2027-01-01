//! Check a rational recurrence for a repeated path at shift one.
use super::{Kernel, endpoint::Parent, q, small};
use crate::pcf::UniPoly;
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Recurrence {
    pub rise: u8,
    pub shift: u8,
    pub sum: UniPoly,
    pub term: UniPoly,
    pub denominator: UniPoly,
}

impl Recurrence {
    pub fn check(&self, parent: &Parent) -> Option<()> {
        let r = i64::from(self.rise);
        let s = i64::from(self.shift);
        if r == 0 || r + s > 8 || (s == 0 && matches!(parent, Parent::Moving(_))) {
            return None;
        }
        match parent {
            Parent::Moving(p) => p.identity()?,
            Parent::Cubic(p) if p.kernel == Kernel::Square => p.identity()?,
            _ => return None,
        }
        let polynomials = [&self.sum, &self.term, &self.denominator];
        if polynomials
            .iter()
            .any(|p| p.coeffs.len() > 17 || !p.coeffs.iter().all(small))
            || !self.denominator.is_positive_from(0)
        {
            return None;
        }
        // First shift y, then increase N. Each shift uses degree <=3.
        // Each rise has two denominators of degrees at most 3 and 5.
        let degree = polynomials.iter().map(|p| p.degree()).max()? as i64;
        for j in 0..=degree + 3 * s + 8 * r {
            let [sum, term] = sample(parent, r, s, j);
            let d = self.denominator.eval_i64(j);
            if self.sum.eval_i64(j) != sum * &d || self.term.eval_i64(j) != term * d {
                return None;
            }
        }
        Some(())
    }
}

fn sample(parent: &Parent, r: i64, s: i64, j: i64) -> [super::Q; 2] {
    let m = j * r;
    let mut sum = q(0);
    let mut term = q(1);
    for y in 1 + j * s..=j * s + s {
        sum += &term;
        term *= match parent {
            Parent::Moving(_) => {
                q(2 * y + 2 * m + 1) * q(y * y) / (q(2 * y + 1) * q(y + 2 * m + 1) * q(y + 1))
            }
            Parent::Cubic(_) => q(y * y) * q(y + m) / (q((y + 2 * m + 1).pow(2)) * q(y + m + 1)),
        };
    }
    let y = 1 + (j + 1) * s;
    for n in m + 1..=m + r {
        let a = y + 2 * n - 1;
        match parent {
            Parent::Moving(p) => {
                let d = &p.denominator[0] + q(n) * &p.denominator[1];
                sum += &term * q(y) * p.eval(n, y) / (d * q(a) * q(a + 1));
                term *= q(2 * n) * q(2 * y + 2 * n - 1) / q(a * (a + 1));
            }
            Parent::Cubic(p) => {
                let d = &p.denominator[0] + q(n) * &p.denominator[1];
                sum += &term * p.eval(n, y) / (d * q(a * a));
                term *= q(n).pow(4) * q(y + n - 1) / (q(y + n) * q(a * a) * q((a + 1).pow(2)));
            }
        }
    }
    [sum, term]
}

/// Exclude all joint representations with degrees strictly below bound.
/// Use the full system for the two numerators and the common denominator.
pub fn minimum(parent: &Parent, r: u8, s: u8, bound: u8) -> Option<()> {
    use num_traits::ToPrimitive;
    const M: i64 = 1_000_003;
    if !(1..=17).contains(&bound)
        || r == 0
        || u16::from(r) + u16::from(s) > 8
        || (s == 0 && matches!(parent, Parent::Moving(_)))
    {
        return None;
    }
    match parent {
        Parent::Moving(p) => p.identity()?,
        Parent::Cubic(p) if p.kernel == Kernel::Square => p.identity()?,
        _ => return None,
    }
    let d = usize::from(bound);
    let mut rows = vec![];
    for j in 0..35i64 {
        for (k, value) in sample(parent, r.into(), s.into(), j).iter().enumerate() {
            let a = (value.numer() % M).to_i64()?;
            let b = (value.denom() % M).to_i64()?;
            let mut row = vec![0; 3 * d];
            let mut power = 1;
            for i in 0..d {
                row[k * d + i] = power * b % M;
                row[2 * d + i] = -power * a % M;
                power = power * j % M;
            }
            rows.push(row);
        }
    }
    // Integer row operations modulo M. A nonzero triangular minor modulo M
    // implies full column rank over Q, even without assuming M is prime.
    let mut product = 1;
    for i in 0..3 * d {
        let pos = (i..rows.len()).find(|&j| rows[j][i] != 0)?;
        rows.swap(i, pos);
        let (head, tail) = rows.split_at_mut(i + 1);
        let pivot = &head[i];
        product = product * pivot[i] % M;
        for row in tail {
            let a = row[i];
            if a == 0 {
                continue;
            }
            for k in i..3 * d {
                row[k] = (row[k] * pivot[i] - pivot[k] * a) % M;
            }
        }
    }
    (product != 0).then_some(())
}
