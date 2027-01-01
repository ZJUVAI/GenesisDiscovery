//! Check a polynomial update at all coefficients and a linear obstruction.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
type Proof = (usize, Vec<Vec<Q>>, Vec<Q>);
fn choose(n: usize, k: usize) -> Z {
    (0..k).fold(Z::one(), |v, i| v * (n - i) / (i + 1))
}
fn check(((a, n), (count, upper, lower)): ((usize, usize), Proof)) -> Option<()> {
    if !(1..=8).contains(&a)
        || !(1..=32).contains(&n)
        || !(1..=a).contains(&count)
        || upper.len() != a
        || upper.iter().any(|r| r.len() != 2 * count)
        || lower.len() != if count == 1 { 0 } else { n + 1 }
        || upper
            .iter()
            .flatten()
            .chain(&lower)
            .any(|x| !x.denom().is_positive() || x.numer().bits() > 4096 || x.denom().bits() > 4096)
    {
        return None;
    }
    let mut obstruction = vec![Q::zero(); a];
    let mut vanish = vec![Q::zero(); 2 * (count - 1)];
    for k in 0..=n {
        let terms: Vec<_> = (0..2 * count)
            .map(|i| {
                let Some(t) = k.checked_sub(i % 2).filter(|&t| t < n) else {
                    return Z::zero();
                };
                choose(n - 1, t).pow(a as u32) * Z::from(t).pow((i / 2) as u32)
            })
            .collect();
        let weight = lower.get(k).cloned().unwrap_or_default();
        for (acc, v) in vanish.iter_mut().zip(&terms) {
            *acc += &weight * v;
        }
        let mut value = choose(n, k).pow(a as u32);
        for (j, row) in upper.iter().enumerate() {
            if row.iter().zip(&terms).map(|(x, y)| x * y).sum::<Q>()
                != Q::from_integer(value.clone())
            {
                return None;
            }
            obstruction[j] += &weight * &value;
            value *= k;
        }
    }
    if !vanish.iter().all(Zero::is_zero) || (count > 1 && obstruction.iter().any(Zero::is_zero)) {
        return None;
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
