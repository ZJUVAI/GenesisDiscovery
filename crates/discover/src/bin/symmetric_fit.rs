//! Infer a symmetric homogeneous polynomial from anonymous integer values.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::io::{self, BufRead, Write};

type Samples = Vec<(Vec<u32>, i64)>;
mod symmetric;
use symmetric::{Term, parts};
fn fit(n: u32, data: Samples) -> Option<(usize, usize, Option<Vec<Term>>)> {
    if !(1..=12).contains(&n) || data.len() > 128 {
        return None;
    }
    let mut basis = vec![];
    parts(n, n, &mut vec![], &mut basis);
    let mut matrix = vec![];
    for (x, y) in data {
        if x.len() > 12 || x.iter().any(|&a| a > 12) {
            return None;
        }
        let powers = (0..=n)
            .map(|d| x.iter().map(|&a| i128::from(a).pow(d)).sum::<i128>())
            .collect::<Vec<_>>();
        let mut row = basis
            .iter()
            .map(|part| {
                Q::from_integer(
                    part.iter()
                        .map(|&d| powers[d as usize])
                        .product::<i128>()
                        .into(),
                )
            })
            .collect::<Vec<_>>();
        row.push(-Q::from_integer(y.into()));
        matrix.push(row);
    }
    let width = basis.len();
    let kernel = algebra::rational_nullspace_basis(matrix, width + 1)?;
    let rank = width + 1 - kernel.len();
    let [v] = kernel.as_slice() else {
        return Some((rank, width, None));
    };
    if !v.last()?.is_one() {
        return Some((rank, width, None));
    }
    let mut terms = vec![];
    for (part, c) in basis.into_iter().zip(v) {
        if !c.is_zero() {
            terms.push((part, c.numer().try_into().ok()?, c.denom().try_into().ok()?));
        }
    }
    Some((rank, width, Some(terms)))
}

fn main() -> discover::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let (n, data) = serde_json::from_str(&line?)?;
        writeln!(out, "{}", serde_json::to_string(&fit(n, data))?)?;
        out.flush()?;
    }
    Ok(())
}
