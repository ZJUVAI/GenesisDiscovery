//! Predict the limiting rate from the offset counts at a repeated pole.
//! The full grid of order d includes zero. See tools/v9/ORIGIN_RATE.md.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
use verify::series_product::Decomposition;

fn grid(mut d: i32, p: i32, r: i32) -> i32 {
    let size = d;
    let mut s = 0;
    while d % p == 0 {
        s += 1;
        d /= p;
    }
    // Multiply the sum by p-1 to clear the fractional part of the weight.
    size * ((p - 1) * s.max(r) + i32::from(r > s))
}

fn check(d: Decomposition, claims: Vec<[i32; 3]>) -> Option<()> {
    if d.rate.is_zero()
        || d.rate.numer().bits().max(d.rate.denom().bits()) > 512
        || d.powers.iter().any(|x| x.unsigned_abs() > 8)
        || claims.len() != 12
    {
        return None;
    }
    let mut rate = d.rate.abs();
    let mut orders = [0; 2];
    for (t, p) in [2i32, 3].into_iter().enumerate() {
        let prime = Q::from_integer(p.into());
        while (rate.numer() % p).is_zero() {
            orders[t] += 1;
            rate /= &prime;
        }
        while (rate.denom() % p).is_zero() {
            orders[t] -= 1;
            rate *= &prime;
        }
    }
    for (i, [u, v, unit]) in claims.into_iter().enumerate() {
        let mut pair = orders;
        for (t, p) in [2i32, 3].into_iter().enumerate() {
            let g = |j| grid(j, p, if t == 0 { i as i32 / 3 } else { i as i32 % 3 });
            let weights = [
                g(2) - 2 * g(1),
                g(3) - 3 * g(1),
                g(4) - g(2) - 2 * g(1),
                g(6) - g(3) - g(2) - g(1),
            ];
            let sum: i32 = weights
                .into_iter()
                .zip(d.powers)
                .map(|(w, e)| w * i32::from(e))
                .sum();
            pair[t] = pair[t] * (p - 1) - sum;
        }
        if pair != [u, v] || unit != i32::from(rate.is_one() && pair == [0, 0]) {
            return None;
        }
    }
    Some(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (d, claims) = serde_json::from_str(&line?)?;
        println!("{}", check(d, claims).is_some());
    }
    Ok(())
}
