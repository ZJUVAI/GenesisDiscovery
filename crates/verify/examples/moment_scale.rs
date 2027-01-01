//! Bind a scaled law to the source coefficients and decide its polynomial identity.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
type Record = (((usize, usize, usize), Vec<Q>), (Vec<Q>, bool));
fn eval(v: &[Q], x: &Z, stride: usize) -> Q {
    v.iter()
        .step_by(stride)
        .rev()
        .fold(Q::zero(), |r, y| r * x + y)
}
fn check((((a, n, c), v), (scaled, universal)): Record) -> Option<()> {
    if !(2..=8).contains(&a)
        || !(1..a).contains(&c)
        || !(1..=32).contains(&n)
        || v.len() != 2 * c + a
        || scaled.len() != v.len()
        || v.iter()
            .chain(&scaled)
            .any(|x| !x.denom().is_positive() || x.denom().bits() > 4096 || x.numer().bits() > 4096)
    {
        return None;
    }
    let j = v[2 * c..].iter().rposition(|x| !x.is_zero())?;
    let factor = &v[2 * c + j] * Z::from(n).pow(j as u32);
    if !scaled[2 * c + j].is_one() {
        return None;
    }
    let mut exact = true;
    for i in 0..a + c {
        let x = Z::from(i);
        let k = &x * n;
        let p = eval(&scaled[..c], &x, 1);
        let q = eval(&scaled[c..2 * c], &x, 1);
        let t = eval(&scaled[2 * c..], &x, 1);
        if &p * &factor != eval(&v[..2 * c], &k, 2)
            || &q * &factor != eval(&v[1..2 * c], &(&k - 1i32), 2)
            || &t * &factor != eval(&v[2 * c..], &k, 1)
        {
            return None;
        }
        if !(p * (Z::one() - &x).pow(a as u32) + q * x.pow(a as u32) + t).is_zero() {
            exact = false;
        }
    }
    // Degree <= a+c-1. The same bound gives a witness on k/(a+c-1) if false.
    (exact == universal).then_some(())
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
