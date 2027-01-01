//! Check prime obstructions on a verified product decomposition.
//! This is a necessary condition on the shift, not a proof of a series.
use num_rational::BigRational as Q;
use num_traits::{One, Signed};
use std::io::{self, BufRead};
use verify::series_product::Decomposition;

fn required(d: Decomposition, primes: Vec<u32>) -> Option<()> {
    if d.rate.numer().bits().max(d.rate.denom().bits()) > 512
        || d.powers.iter().any(|v| v.unsigned_abs() > 8)
        || primes.len() > 64
    {
        return None;
    }
    let mut rate = d.rate.abs();
    // The unnormalized factorial ratios are products of multinomials.
    // Their p-adic orders are at most logarithmic in the index.
    for (k, e) in [4, 27, 64, 432].into_iter().zip(d.powers) {
        rate /= Q::from_integer(k.into()).pow(i32::from(e));
    }
    let mut value = rate.numer() * rate.denom();
    if value <= 0.into() || primes.windows(2).any(|a| a[0] >= a[1]) {
        return None;
    }
    for p in primes {
        if !(2..=1_000_000).contains(&p)
            || (2..)
                .take_while(|d| d <= &(p / d))
                .any(|d| p.is_multiple_of(d))
            || &value % p != 0.into()
        {
            return None;
        }
        while &value % p == 0.into() {
            value /= p;
        }
    }
    value.is_one().then_some(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (d, primes) = serde_json::from_str(&line?)?;
        println!("{}", required(d, primes).is_some());
    }
    Ok(())
}
