//! Check signed updates over the rationals and prove independence by reduction.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::io::{self, BufRead};

fn column(n: usize, a: usize, j: usize, shift: usize, size: usize) -> Vec<Z> {
    (0..size)
        .map(|k| {
            let Some(t) = k.checked_sub(shift).filter(|&t| t <= n) else {
                return Z::zero();
            };
            let b = (1..=t).fold(Z::one(), |x, i| x * (n + 1 - i) / i);
            b.pow(a as u32) * Z::from(t).pow(j as u32)
        })
        .collect()
}

// A nonzero minor modulo p implies a nonzero integer minor.
// Each product is below 2^61. A failed pivot gives no conclusion.
fn independent(mut cols: Vec<Vec<i64>>, p: i64) -> bool {
    for i in 0..cols.len() {
        let Some(k) = (i..cols.len()).find(|&k| cols[k][i] != 0) else {
            return false;
        };
        cols.swap(i, k);
        let (done, rest) = cols.split_at_mut(i + 1);
        let pivot = &done[i];
        for col in rest {
            let factor = col[i];
            for (x, y) in col.iter_mut().zip(pivot).skip(i + 1) {
                *x = (*x * pivot[i] - factor * y) % p;
            }
        }
    }
    true
}
type Record = ((usize, usize, usize), Vec<Vec<Q>>);
fn check(((a, n, c), proof): Record, children: Option<Vec<Vec<Q>>>) -> Option<()> {
    if !(2..=8).contains(&a)
        || !(1..a).contains(&c)
        || !(2 * c..=32).contains(&n)
        || proof.is_empty()
        || proof.len() >= a
    {
        return None;
    }
    let d = a - proof.len();
    if 2 * c + d > n + 1 {
        return None;
    }
    let cols: Vec<_> = (0..2 * c)
        .map(|i| column(n - 1, a, i / 2, i % 2, n + 1))
        .chain((0..a).map(|j| column(n, a, j, 0, n + 1)))
        .collect();
    if let Some(extra) = &children {
        let masks = (0usize..1 << a).filter(|m| m.count_ones() as usize == d + 1);
        if masks.clone().count() != extra.len() {
            return None;
        }
        for (mask, v) in masks.zip(extra) {
            if v.len() != cols.len() {
                return None;
            }
            let mut positive = true;
            for (j, x) in v[2 * c..].iter().enumerate().rev() {
                if mask >> j & 1 == 0 {
                    if !x.is_zero() {
                        return None;
                    }
                } else {
                    if x.is_zero() || x.is_positive() != positive {
                        return None;
                    }
                    positive = !positive;
                }
            }
        }
    }
    for (i, v) in proof.iter().chain(children.iter().flatten()).enumerate() {
        if v.len() != cols.len()
            || v.iter().any(|x| {
                !x.denom().is_positive() || x.numer().bits() > 4096 || x.denom().bits() > 4096
            })
            || (i < proof.len()
                && (v[2 * c..2 * c + d].iter().any(Zero::is_zero)
                    || v[2 * c + d..]
                        .iter()
                        .enumerate()
                        .any(|(j, x)| if i == j { !x.is_one() } else { !x.is_zero() })))
        {
            return None;
        }
        for k in 0..=n {
            if !v
                .iter()
                .zip(&cols)
                .map(|(x, col)| x * &col[k])
                .sum::<Q>()
                .is_zero()
            {
                return None;
            }
        }
    }
    let p = 1_000_000_007_i64;
    let small: Vec<Vec<_>> = cols
        .iter()
        .map(|col| {
            col.iter()
                .take(2 * c + d)
                .map(|x| (x % p).to_i64())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<_>>()?;
    for mask in 0usize..1 << a {
        if mask.count_ones() as usize != d {
            continue;
        }
        let sub = small
            .iter()
            .enumerate()
            .filter(|(i, _)| *i < 2 * c || (mask >> (i - 2 * c)) & 1 == 1)
            .map(|(_, v)| v.clone())
            .collect();
        if !independent(sub, p) {
            return None;
        }
    }
    Some(())
}
fn main() -> io::Result<()> {
    let expanded = match std::env::args().nth(1).as_deref() {
        None => false,
        Some("--expanded") => true,
        _ => return Err(io::Error::other("unknown mode")),
    };
    for line in io::stdin().lock().lines() {
        let line = line?;
        let result = if expanded {
            serde_json::from_str(&line)
                .ok()
                .and_then(|(parent, children)| check(parent, Some(children)))
        } else {
            serde_json::from_str(&line)
                .ok()
                .and_then(|parent| check(parent, None))
        };
        println!("{}", result.is_some());
    }
    Ok(())
}
