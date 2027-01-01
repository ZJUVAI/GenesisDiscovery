//! Exact selection of the unique simple trace above two. The analytic
//! argument for prime degrees is in tools/v9/TRACE_LAW.md.
use super::{Anchored, Q, Route, Z, eligible};
use num_traits::{ToPrimitive, Zero};
use serde::{Deserialize, Serialize};

/// The monic equation is T^n = sum coefficients[i] T^i.
/// Both weights use the same ascending power basis.
#[derive(Debug, Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct SimpleGoal {
    pub signature: u8,
    pub coefficients: Vec<i64>,
    pub offset: Vec<Q>,
    pub square: Vec<Q>,
}

impl Anchored {
    pub fn simple(&self, g: &SimpleGoal) -> Option<()> {
        let n = g.coefficients.len();
        if !(1..=6).contains(&n)
            || g.offset.len() != n
            || g.square.len() != n
            || !eligible(g.signature, self.curve.degree)
            || !(2..=31).contains(&self.curve.degree)
            || !self.curve.traces.is_empty()
            || g.coefficients.iter().any(|v| v.unsigned_abs() > 1 << 50)
        {
            return None;
        }
        // F(2)<0 gives at least one real root above 2.
        if g.coefficients
            .iter()
            .rev()
            .fold(1i128, |v, &a| 2 * v - i128::from(a))
            >= 0
        {
            return None;
        }
        self.curve.check_algebraic(
            g.signature,
            &g.coefficients,
            &g.offset,
            &g.square,
            Route::Simple(&self.seed),
        )
    }
}

// Expand X^n F(X+1/X) and X^(n-1) offset(X+1/X).
pub(super) fn lift(c: &[i64], offset: &[Q]) -> (Vec<i64>, Vec<Q>) {
    let n = c.len();
    let mut f = vec![0i64; 2 * n + 1];
    let mut w = vec![Q::zero(); 2 * n - 1];
    for i in 0..=n {
        let mut choose = 1i64;
        for j in 0..=i {
            let k = n - i + 2 * j;
            if i == n {
                f[k] += choose;
            } else {
                f[k] -= choose * c[i];
                w[k - 1] += &offset[i] * Z::from(choose);
            }
            choose = choose * (i - j) as i64 / (j + 1) as i64;
        }
    }
    (f, w)
}

fn trim(v: &mut Vec<i64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

// Pseudo-division over a small prime field. A common nonconstant
// factor over Q would have a monic integral divisor of f. Its degree
// is preserved under reduction at every prime.
fn coprime(mut a: Vec<i64>, mut b: Vec<i64>, p: i64) -> bool {
    trim(&mut a);
    trim(&mut b);
    while let Some(&lead) = b.last() {
        while a.len() >= b.len() {
            let shift = a.len() - b.len();
            let top = a[a.len() - 1];
            for v in &mut a {
                *v = (*v * lead) % p;
            }
            for (v, c) in a[shift..].iter_mut().zip(&b) {
                *v = (*v - top * c) % p;
            }
            trim(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    a.len() == 1
}

pub(super) fn simple_roots(poly: &[Z], f: &[i64]) -> bool {
    (2i64..=257)
        .filter(|&p| (2..p).take_while(|q| q * q <= p).all(|q| p % q != 0))
        .any(|p| {
            let Some(derivative) = poly
                .iter()
                .enumerate()
                .skip(1)
                .map(|(i, x)| ((x * i) % p).to_i64())
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            coprime(f.iter().map(|v| v % p).collect(), derivative, p)
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn excludes_repeated_factors() {
        let f = [1, -3, 1];
        assert!(simple_roots(&f.map(Z::from), &f));
        assert!(!simple_roots(&[1, -6, 11, -6, 1].map(Z::from), &f));
        // A product with a repeated root in only one factor.
        assert!(!simple_roots(&[1, -2, 1].map(Z::from), &[2, -3, 1]));
    }
}
