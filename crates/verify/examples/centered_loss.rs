//! Check a bound for every polynomial weight by testing monomials.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn check([j, n, s, k]: [i64; 4], weights: Vec<Q>, bound: Q) -> Option<()> {
    if !(2..=32).contains(&j)
        || !(1..=128).contains(&n)
        || !(1..j).contains(&s)
        || !(0..=n).contains(&k)
        || j * k + s <= n
        || weights.len() != (j / 2 + 2) as usize
        || weights
            .iter()
            .chain([&bound])
            .any(|v| !v.denom().is_positive() || v.numer().bits().max(v.denom().bits()) > 32768)
    {
        return None;
    }
    let mut moments = vec![Q::zero(); weights.len()];
    let mut norm = Q::zero();
    for (i, w) in weights.iter().enumerate() {
        let r = j * (k + i as i64) + s;
        let x = q(r) / q(j);
        let mut v = w.clone();
        for a in &mut moments {
            *a += &v;
            v *= &x * &x;
        }
        // Direct products at each point, without a forward ratio.
        let mut a = x.pow(3);
        for t in 1..=n {
            let h = t * t * j * j - r * r;
            a *= q(h * h) / q(j.pow(4) * t * t * (t * t - r * r));
        }
        norm += (w * a).abs();
    }
    (moments[0].is_one() && moments[1..].iter().all(Zero::is_zero) && (norm * bound).is_one())
        .then_some(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (key, w, b) = serde_json::from_str(&line?)?;
        println!("{}", check(key, w, b).is_some());
    }
    Ok(())
}
