//! Certify a basis of pairwise evaluation determinants on the full grid.
use super::Point;
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Basis {
    pub points: Vec<Point>,
}

fn row(d: u8, [x, y, s]: Point) -> Vec<Z> {
    let before = super::monomials(d, x, y);
    let after = super::monomials(d, x + 1, y + s);
    let mut v = vec![];
    for i in 0..before.len() {
        for j in 0..i {
            v.push(before[i].numer() * after[j].numer() - before[j].numer() * after[i].numer());
        }
    }
    v
}

// Evaluate the binomial basis instead of powers. Each polynomial has
// a distinct leading monomial with a nonzero rational coefficient.
fn values(d: u8, x: u8, y: u8) -> Vec<i128> {
    fn binom(x: u8, k: u8) -> i128 {
        if k > x {
            return 0;
        }
        (0..k).fold(1, |v, r| v * i128::from(x - r) / i128::from(r + 1))
    }
    (0..=d)
        .flat_map(|k| (0..=k).map(move |j| binom(x - 1, j) * binom(y - 1, k - j)))
        .collect()
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

// Operate on columns. The pivot must be in the next proposed row.
// Overflow sends the original problem to arbitrary precision arithmetic.
fn columns(d: u8, points: &[Point], size: usize) -> Option<bool> {
    let n = usize::from((d + 1) * (d + 2) / 2);
    let mut cols = vec![vec![0i128; points.len()]; n * (n - 1) / 2];
    for (r, &[x, y, s]) in points.iter().enumerate() {
        let a = values(d, x, y);
        let b = values(d, x + 1, y + s);
        for i in 1..n {
            for j in 0..i {
                // All coordinates are at most 11 and the degree is at most 5.
                cols[i * (i - 1) / 2 + j][r] = a[i] * b[j] - a[j] * b[i];
            }
        }
    }
    independent(cols, size)
}

pub(super) fn independent(mut cols: Vec<Vec<i128>>, size: usize) -> Option<bool> {
    Some(reduce(&mut cols, size)? && cols.iter().all(|v| v[size..].iter().all(|&z| z == 0)))
}

pub(super) fn reduce(cols: &mut Vec<Vec<i128>>, size: usize) -> Option<bool> {
    for k in 0..size {
        let Some(j) = cols.iter().position(|v| v[k] != 0) else {
            return Some(false);
        };
        let pivot = cols.swap_remove(j);
        for v in cols.iter_mut() {
            let b = v[k];
            if b == 0 {
                continue;
            }
            let mut divisor = 0;
            for i in k + 1..v.len() {
                v[i] = v[i]
                    .checked_mul(pivot[k])?
                    .checked_sub(b.checked_mul(pivot[i])?)?;
                if divisor != 1 {
                    divisor = gcd(divisor, v[i].checked_abs()?);
                }
            }
            if divisor > 1 {
                for t in &mut v[k + 1..] {
                    *t /= divisor;
                }
            }
        }
    }
    Some(true)
}

impl Basis {
    pub fn check(&self, degree: &u8) -> Option<()> {
        let d = *degree;
        if !(1..=5).contains(&d)
            || self.points.is_empty()
            || self.points.len() > 8 * usize::from(d).pow(2)
        {
            return None;
        }
        let mut remaining: BTreeSet<Point> = (1..=2 * d)
            .flat_map(|x| (1..=2 * d).flat_map(move |y| [[x, y, 0], [x, y, 1]]))
            .collect();
        if !self.points.iter().all(|pt| remaining.remove(pt)) {
            return None;
        }
        let points: Vec<_> = self.points.iter().copied().chain(remaining).collect();
        let size = self.points.len();
        columns(d, &points, size)
            .unwrap_or_else(|| full(d, &points, size).is_some())
            .then_some(())
    }
}

fn full(d: u8, points: &[Point], size: usize) -> Option<()> {
    let mut matrix: Vec<_> = points.iter().map(|&pt| row(d, pt)).collect();
    // Fraction-free elimination. Use column swaps so that the proposed
    // rows stay in order. Each must supply a pivot. All other rows
    // must be zero when restricted to the remaining columns.
    let mut last = Z::one();

    for k in 0..size {
        let j = matrix[k]
            .iter()
            .enumerate()
            .skip(k)
            .find(|(_, v)| !v.is_zero())?
            .0;
        let (prior, rest) = matrix.split_at_mut(k + 1);
        let p = &mut prior[k];
        p.swap(k, j);
        for v in rest {
            v.swap(k, j);
            for i in k + 1..p.len() {
                let a = &v[i] * &p[k] - &v[k] * &p[i];
                if &a % &last != Z::zero() {
                    return None;
                }
                v[i] = a / &last;
            }
        }
        last = p[k].clone();
    }
    matrix[size..]
        .iter()
        .all(|v| v[size..].iter().all(Zero::is_zero))
        .then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn independent_eliminations() {
        for d in 1..=5 {
            let mut all: Vec<_> = (1..=2 * d)
                .flat_map(|x| (1..=2 * d).flat_map(move |y| [[x, y, 0], [x, y, 1]]))
                .collect();
            all.sort_by_key(|&[x, y, s]| {
                (u8::from(x + y > 2 * d + s || x == 2 * d), 1 - s, x + y, x)
            });
            let n = usize::from(4 * d * d - 1);
            assert_eq!(columns(d, &all, n), Some(true));
            assert!(full(d, &all, n).is_some());
            for _ in 0..if d <= 3 { 10 } else { 0 } {
                all.rotate_left(1);
                for count in n - 1..=n + 1 {
                    assert_eq!(
                        columns(d, &all, count),
                        Some(full(d, &all, count).is_some())
                    );
                }
            }
        }
    }
}
