//! Check an alternating extremal polynomial on the grid and bound its infinite tail.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use std::io::{self, BufRead};

fn check([j, n, s]: [i64; 3], nodes: Vec<i64>, poly: Vec<Z>, local: bool) -> Option<Q> {
    let d = j / 2 + 1;
    if !(2..=32).contains(&j)
        || !(1..=128).contains(&n)
        || !(1..j).contains(&s)
        || 3 * d > 2 * n
        || nodes.len() != (d + 1) as usize
        || poly.len() != nodes.len()
        || poly.iter().any(|v| v.bits() > 32768)
        || !poly[0].is_positive()
        || nodes.windows(2).any(|v| v[0] >= v[1])
        || nodes[0] < 0
        || *nodes.last()? >= 2 * n
        || nodes[0] * j + s <= n
    {
        return None;
    }
    let term = |k: i64| {
        let r = j * k + s;
        let y = r * r;
        let value = poly.iter().rev().fold(Z::zero(), |v, c| v * y + c);
        let mut a = value * j.pow(3);
        let mut b = Z::from(r.pow(3));
        for t in 1..=n {
            a *= j.pow(4) * t * t * (y - t * t);
            b *= (y - j * j * t * t).pow(2);
        }
        (a, b)
    };
    let (num, den) = term(nodes[0]);
    if !num.is_positive() {
        return None;
    }
    let mut next = 0;
    for k in 0..=4 * n {
        if k * j + s <= n {
            continue;
        }
        // When every root is below N, check neighbors up to N and
        // use the tail test from N or 2N according to the last node.
        if local && *nodes.last()? < n {
            if k < n && !nodes.iter().any(|i| (k - i).abs() <= 1) {
                continue;
            }
            if k > 2 * n || (k >= n && *nodes.last()? < n - d) {
                break;
            }
        }
        let (a, b) = term(k);
        let l = a.abs() * &den;
        let r = &num * b;
        if nodes.get(next) == Some(&k) {
            if l != r || a.is_negative() != (next % 2 == 1) {
                return None;
            }
            next += 1;
        } else if l > r {
            return None;
        }
    }
    // Alternation places every root below (2N)^2 in x^2.
    // Beyond 4N the absolute product decreases. See CENTERED_LOSS.md.
    if next != nodes.len() {
        return None;
    }
    Some(Q::new(num, den * &poly[0]))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (key, nodes, poly) = serde_json::from_str(&line?)?;
        println!(
            "{}",
            serde_json::to_string(&check(
                key,
                nodes,
                poly,
                std::env::args().nth(1).as_deref() == Some("local")
            ))?
        );
    }
    Ok(())
}
