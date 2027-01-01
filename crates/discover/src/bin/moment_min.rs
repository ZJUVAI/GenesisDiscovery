//! Fit one affine-in-z update and refute every update using one fewer moment.
use algebra::rational_nullspace_basis as kernel;
mod moment_common;
use moment_common::rows;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::io::{self, BufRead};

type Proof = (usize, Vec<Vec<Q>>, Vec<Q>);
fn solve((a, n): (usize, usize)) -> Option<Proof> {
    if !(1..=8).contains(&a) || !(1..=32).contains(&n) {
        return None;
    }
    let prev = rows(n - 1, a);
    let now = rows(n, a);
    let mut columns: Vec<Vec<Q>> = vec![];
    let mut lower = vec![];
    for count in 1..=a {
        for shift in 0..=1 {
            columns.push(
                (0..=n)
                    .map(|k| {
                        k.checked_sub(shift)
                            .and_then(|t| prev.get(t))
                            .map(|v| v[count - 1].clone())
                            .unwrap_or_default()
                    })
                    .collect(),
            );
        }
        let mat = (0..=n)
            .map(|k| {
                columns
                    .iter()
                    .map(|c| c[k].clone())
                    .chain(now[k].iter().map(|x| -x))
                    .collect()
            })
            .collect();
        let dim = columns.len();
        let basis = kernel(mat, dim + a)?;
        let mut upper = vec![];
        for j in 0..a {
            if let Some(v) = basis.iter().find(|v| {
                v[dim + j].is_one() && v[dim..].iter().filter(|x| !x.is_zero()).count() == 1
            }) {
                upper.push(v[..dim].to_vec());
            }
        }
        if upper.len() == a {
            return Some((count, upper, lower));
        }
        lower = kernel(columns.clone(), n + 1)?.into_iter().find(|v| {
            (0..a).all(|j| {
                !v.iter()
                    .zip(&now)
                    .map(|(w, row)| w * &row[j])
                    .sum::<Q>()
                    .is_zero()
            })
        })?;
    }
    None
}

fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
