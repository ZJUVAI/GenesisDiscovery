//! Lift the verified odd denominator rule by another series integration.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde_json::{Value, json};
use std::io::{self, BufRead};
use verify::binomial_log::odd::{Goal, Rule};
fn int(n: usize) -> Q {
    Q::from_integer(n.into())
}
// Use the same polynomial division for every positive linear denominator.
// The final remainder picks the primitive integral automatically.
fn lift([j, step, d]: [usize; 3]) -> Option<(Vec<Q>, Q)> {
    if !(2..=25).contains(&j)
        || !(1..=6).contains(&step)
        || !(1..=15).contains(&d)
        || !((j - 1) * d).is_multiple_of(step)
        || (j - 1) * d > 72 * step
    {
        return None;
    }
    let m = (j - 1) * d / step - 1;
    let start = (d - 1) / step;
    let residue = d - start * step;
    let size = m + start + 1;
    // Recover the coefficients of the first primitive from its derivative.
    let mut u = vec![Q::zero(); size];
    let mut b = Q::one();
    for k in 0..=m {
        let i = start + k;
        u[i] = &b / int(step * i + residue);
        b = -b * int(m - k) / int(k + 1);
    }
    // Cancel the highest remaining power in (1-t)K'=(1-jt)U.
    let j = int(j);
    let mut v = vec![Q::zero(); size];
    let mut next = Q::zero();
    for i in (0..size).rev() {
        let cur = &j * &u[i] + next - u.get(i + 1).cloned().unwrap_or_default();
        v[i] = &cur / int(step * i + residue);
        next = cur;
    }
    let c = &u[0] - next;
    Some((v, c))
}
fn general(params: [usize; 3]) -> Option<Value> {
    let (v, c) = lift(params)?;
    Some(json!({"poly":v.iter().map(Q::to_string).collect::<Vec<_>>(),"coefficient":c.to_string()}))
}
fn solve((g, rule): (Goal, Rule)) -> Option<Value> {
    if g.shift < 1 {
        return None;
    }
    rule.check(&g)?;
    let h = g.h as usize;
    let d = g.shift as usize;
    let (v, c) = lift([2 * h + 1, 2, d])?;
    let t = &g.r * &g.r;
    let x = &g.r * (Q::one() - &t).pow(h as i32);
    let scale = x.pow(d as i32);
    let value = v.iter().rev().fold(Q::zero(), |a, k| a * &t + k) * &g.r;
    let offset = value / &scale - Q::one() / int(d * d);
    let log = &c / (int(2) * scale);
    Some(
        json!({"poly":v.iter().map(Q::to_string).collect::<Vec<_>>(),"atanh":c.to_string(),"offset":offset.to_string(),"log":log.to_string()}),
    )
}
fn main() -> io::Result<()> {
    let all = std::env::args().any(|s| s == "--general");
    for line in io::stdin().lock().lines() {
        let s = line?;
        let result = if s.len() > 16384 {
            None
        } else if all {
            serde_json::from_str(&s).ok().and_then(general)
        } else {
            serde_json::from_str(&s).ok().and_then(solve)
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
