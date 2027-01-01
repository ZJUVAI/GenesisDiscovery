//! Check a selected basis by an identity minor and exact reconstruction.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
type Record = (Vec<Vec<Q>>, Vec<(usize, usize)>);
fn check((rows, pivots): Record) -> Option<()> {
    let width = rows.first()?.len();
    if !(1..=64).contains(&width)
        || rows.len() > 1024
        || !(1..=width).contains(&pivots.len())
        || rows.iter().any(|r| {
            r.len() != width
                || r.iter().any(|x| {
                    !x.denom().is_positive() || x.numer().bits() > 512 || x.denom().bits() > 512
                })
        })
    {
        return None;
    }
    for (i, &(r, _)) in pivots.iter().enumerate() {
        for (j, &(_, s)) in pivots.iter().enumerate() {
            let v = rows.get(r)?.get(s)?;
            if if i == j { !v.is_one() } else { !v.is_zero() } {
                return None;
            }
        }
    }
    for row in &rows {
        for (j, y) in row.iter().enumerate() {
            if pivots
                .iter()
                .map(|&(r, s)| &row[s] * &rows[r][j])
                .sum::<Q>()
                != *y
            {
                return None;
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
