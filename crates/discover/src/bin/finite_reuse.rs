//! Fit a family once, then evaluate the recurrence by forward differences.
use discover::{Result, generalize::finite_sum::lift};
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use std::io::{self, BufRead};
use verify::finite_sum::{Family, Law};

fn value(mut values: Vec<Z>, z: i32) -> Z {
    let mut factor = Z::one();
    let mut out = Z::zero();
    for i in 0..values.len() {
        out += &factor * &values[0];
        factor = factor * (z - 2 - i as i32) / (i + 1);
        values = values.windows(2).map(|v| &v[1] - &v[0]).collect();
    }
    out
}

fn specialize(f: &Family, z: i32) -> Law {
    let mut law = f.nodes[0].0.clone();
    for (i, row) in law.coefficients.iter_mut().enumerate() {
        for (j, v) in row.iter_mut().enumerate() {
            *v = value(
                f.nodes
                    .iter()
                    .map(|(l, _)| l.coefficients[i][j].clone())
                    .collect(),
                z,
            );
        }
    }
    for (j, v) in law.initial.iter_mut().enumerate() {
        *v = value(
            f.nodes.iter().map(|(l, _)| l.initial[j].clone()).collect(),
            z,
        );
    }
    law
}

fn main() -> Result<()> {
    for line in io::stdin().lock().lines() {
        let (g, z): ([u32; 3], Vec<i32>) = serde_json::from_str(&line?)?;
        if z.len() > 512 || z.iter().any(|v| v.unsigned_abs() > 64) {
            return Err("invalid range".into());
        }
        let result = lift(g, 7).map(|f| {
            let laws = z.into_iter().map(|x| specialize(&f, x)).collect::<Vec<_>>();
            (f, laws)
        });
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
