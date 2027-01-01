//! Check an exact peak position and its value using a binomial expansion.
use num_rational::BigRational as Q;
use num_traits::{One, Signed};
use std::io::{self, BufRead};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

fn choose(n: i64, k: i64) -> Q {
    (1..=k).fold(Q::one(), |x, i| x * q(n + 1 - i) / q(i))
}

fn check([n, p, d, m]: [i64; 4], value: Q, grows: bool) -> Option<()> {
    if !(1..=128).contains(&n)
        || !(2..=4096).contains(&d)
        || !(1..=d / 2).contains(&p)
        || !(0..=3 * n).contains(&m)
        || !value.is_positive()
        || value.numer().bits().max(value.denom().bits()) > 8192
    {
        return None;
    }
    let z = q(p) / q(d);
    if grows != (4 * p * d > (d - p).pow(2)) {
        return None;
    }
    // Before n, consecutive ratios increase. The maximum is at an endpoint.
    // After n the ratio at j is z*(2n+j+1)/(j+3/2). Ties use the first peak.
    let gap = 2 * p * (2 * n + 1) - 3 * d;
    let j = if gap <= 0 {
        0
    } else {
        (gap + 2 * (d - p) - 1) / (2 * (d - p))
    };
    let peak =
        q(2 * n - 1) * q(4).pow((n + j) as i32) * z.pow((n + j) as i32) * choose(2 * n + j, j)
            / (q(2 * j + 1) * choose(2 * j, j));
    if peak > Q::one() {
        (m == n + j && value == peak).then_some(())
    } else {
        (m == 0 && value.is_one()).then_some(())
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (key, value, grows) = serde_json::from_str(&line?)?;
        println!("{}", check(key, value, grows).is_some());
    }
    Ok(())
}
