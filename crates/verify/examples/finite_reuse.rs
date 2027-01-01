//! Verify each requested specialization by integer Lagrange interpolation.
use num_bigint::BigInt as Z;
use std::io::{self, BufRead};
use verify::finite_sum::{Family, Law};

fn check((g, weights, f, laws): ([u32; 3], Vec<i32>, Family, Vec<Law>)) -> Option<()> {
    if weights.is_empty() || weights.len() > 512 || weights.len() != laws.len() {
        return None;
    }
    f.check(g)?;
    let len = f.nodes.len();
    let common = (1..len).product::<usize>();
    let first = &f.nodes[0].0;
    for (z, law) in weights.into_iter().zip(laws) {
        if z.unsigned_abs() > 64
            || law.initial.len() != first.initial.len()
            || law.coefficients.len() != first.coefficients.len()
            || law
                .coefficients
                .iter()
                .zip(&first.coefficients)
                .any(|(x, y)| x.len() != y.len())
        {
            return None;
        }
        let factors: Vec<Z> = (0..len)
            .map(|i| {
                let mut num = Z::from(common);
                let mut den = Z::from(1);
                for j in 0..len {
                    if i != j {
                        num *= z - 2 - j as i32;
                        den *= i as i32 - j as i32;
                    }
                }
                num / den
            })
            .collect();
        let same = |x: &Z, values: Vec<&Z>| {
            x.bits() <= 2048
                && x * common == values.iter().zip(&factors).map(|(v, t)| *v * t).sum::<Z>()
        };
        for (j, v) in law.initial.iter().enumerate() {
            if !same(v, f.nodes.iter().map(|(l, _)| &l.initial[j]).collect()) {
                return None;
            }
        }
        for (i, row) in law.coefficients.iter().enumerate() {
            for (j, v) in row.iter().enumerate() {
                if !same(
                    v,
                    f.nodes.iter().map(|(l, _)| &l.coefficients[i][j]).collect(),
                ) {
                    return None;
                }
            }
        }
    }
    Some(())
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::from_str(&line?).ok().and_then(check).is_some()
        );
    }
    Ok(())
}
