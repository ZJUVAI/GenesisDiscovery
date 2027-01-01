//! Infer a unique homogeneous quadratic equation from verified points.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::io::{self, BufRead};

fn fit(points: Vec<Vec<i64>>) -> Option<Vec<Q>> {
    let n = points.first()?.len();
    if !(2..=12).contains(&n) || points.len() > 1024 || points.iter().any(|r| r.len() != n) {
        return None;
    }
    let width = n * (n + 1) / 2;
    let mut basis: Vec<Option<Vec<Q>>> = vec![None; width];
    for v in points {
        let mut row: Vec<_> = v
            .iter()
            .enumerate()
            .flat_map(|(i, &x)| {
                v[i..]
                    .iter()
                    .map(move |&y| Q::from_integer((i128::from(x) * i128::from(y)).into()))
            })
            .collect();
        for j in 0..width {
            if row[j].is_zero() {
                continue;
            }
            let a = row[j].clone();
            if let Some(pivot) = &basis[j] {
                for (x, y) in row[j..].iter_mut().zip(&pivot[j..]) {
                    *x -= &a * y;
                }
            } else {
                for x in &mut row[j..] {
                    *x /= &a;
                }
                basis[j] = Some(row);
                break;
            }
        }
    }
    if basis.iter().filter(|v| v.is_none()).count() != 1 {
        return None;
    }
    let mut out = vec![Q::zero(); width];
    for j in (0..width).rev() {
        out[j] = if let Some(row) = &basis[j] {
            -row.iter().zip(&out).map(|(a, b)| a * b).sum::<Q>()
        } else {
            Q::one()
        };
    }
    let lead = out.iter().find(|c| !c.is_zero())?.clone();
    for x in &mut out {
        *x /= &lead;
    }
    Some(out)
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&fit(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
