//! Search for signed combinations of targets in a limited input space.
mod moment_common;
use algebra::rational_nullspace_basis;
use moment_common::rows;
use num_rational::BigRational as Q;
use std::io::{self, BufRead};

fn matrix((a, n, c): (usize, usize, usize)) -> Option<Vec<Vec<Q>>> {
    if !(2..=8).contains(&a) || !(1..a).contains(&c) || !(2 * c..=32).contains(&n) {
        return None;
    }
    let prev = rows(n - 1, a);
    let mat = rows(n, a)
        .into_iter()
        .enumerate()
        .map(|(k, now)| {
            (0..2 * c)
                .map(|i| {
                    k.checked_sub(i % 2)
                        .and_then(|t| prev.get(t))
                        .map(|v| v[i / 2].clone())
                        .unwrap_or_default()
                })
                .chain(now)
                .collect()
        })
        .collect();
    Some(mat)
}
type Task = (usize, usize, usize);
fn solve(t: Task) -> Option<Vec<Vec<Q>>> {
    rational_nullspace_basis(matrix(t)?, 2 * t.2 + t.0)
}
fn generate(((a, n, c), basis): (Task, Vec<Vec<Q>>), direct: bool) -> Option<Vec<Vec<Q>>> {
    if !(2..=8).contains(&a)
        || !(1..a).contains(&c)
        || !(2 * c..=32).contains(&n)
        || basis.is_empty()
        || basis.len() >= a
        || basis.iter().any(|v| v.len() != 2 * c + a)
    {
        return None;
    }
    let full = if direct {
        Some(matrix((a, n, c))?)
    } else {
        None
    };
    let mut results = vec![];
    for mask in 0usize..1 << a {
        if mask.count_ones() as usize != a + 1 - basis.len() {
            continue;
        }
        let absent: Vec<_> = (0..a)
            .filter(|j| mask >> j & 1 == 0)
            .map(|j| 2 * c + j)
            .collect();
        let v = if let Some(mat) = &full {
            let keep: Vec<_> = (0..2 * c + a).filter(|j| !absent.contains(j)).collect();
            let sub = mat
                .iter()
                .map(|row| keep.iter().map(|&i| row[i].clone()).collect())
                .collect();
            let space = rational_nullspace_basis(sub, keep.len())?;
            let [b] = space.as_slice() else { return None };
            let mut v = vec![Q::default(); 2 * c + a];
            for (&i, x) in keep.iter().zip(b) {
                v[i] = x.clone();
            }
            v
        } else {
            discover::generalize::restrict::line(&basis, &absent)?
        };
        results.push(v);
    }
    Some(results)
}
fn main() -> discover::Result<()> {
    let mode = std::env::args().nth(1);
    for line in io::stdin().lock().lines() {
        let line = line?;
        let result = match mode.as_deref() {
            None => solve(serde_json::from_str(&line)?),
            Some("--direct") => generate(serde_json::from_str(&line)?, true),
            Some("--expand") => generate(serde_json::from_str(&line)?, false),
            _ => return Err("unknown mode".into()),
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
