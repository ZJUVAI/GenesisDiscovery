//! Check the cubic boundary and all reduced exceptional residues. See ROUNDING.md.
use num_rational::BigRational as Q;
use num_traits::Signed;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::io::{self, BufRead};
use verify::shifted_wz::endpoint::{Parent, Rule};

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b > 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn q(a: i64) -> Q {
    Q::from_integer(a.into())
}
#[derive(Deserialize)]
#[serde(untagged)]
enum Claim {
    Sets(Vec<Vec<u32>>),
    Frequencies(Vec<BTreeMap<String, Q>>),
}
fn check(parent: &Parent, rule: &Rule, claims: &Claim) -> Option<()> {
    let size = match claims {
        Claim::Sets(v) => v.len(),
        Claim::Frequencies(v) => v.len(),
    };
    if !matches!(parent, Parent::Cubic(_)) || size == 0 || size > 96 {
        return None;
    }
    rule.check(parent)?;
    // Recover the positive scale at n=y=1. The score has degree at most three.
    let scale = rule.value(1, &q(1)) / q(3);
    if !scale.is_positive() {
        return None;
    }
    for n in 1..=4 {
        for y in 1..=4 {
            let z = n + y;
            if rule.value(n, &q(y)) != &scale * q((z - 1) * (2 * z * z - 2 * z - 4 * n * n + 3 * n))
            {
                return None;
            }
        }
    }
    for i in 0..size {
        let d = i as u32 + 1;
        let m = 8 * d;
        let mut got = BTreeMap::<u32, Q>::new();
        // Every positive orbit has a least Y, with 3Y < X and X < 3d.
        // Work backwards on residues. The matrix has determinant one.
        for x in 1..3 * d {
            for y in 0..=(x - 1) / 3 {
                let norm = x * x - 8 * y * y;
                if norm >= d * d || norm % 8 != d * d % 8 {
                    continue;
                }
                let (mut a, mut b) = (x, y);
                let mut hits = Vec::new();
                let mut left = m * m;
                loop {
                    if a == 5 * d && (b + d).is_multiple_of(2) {
                        let p = ((b + d) / 2) % d;
                        if gcd(p, d) == 1 {
                            hits.push(p);
                        }
                    }
                    (a, b) = ((3 * a + 8 * (m - b)) % m, (3 * b + m - a) % m);
                    left = left.checked_sub(1)?;
                    if (a, b) == (x, y) {
                        break;
                    }
                }
                for p in hits {
                    *got.entry(p).or_default() += q(1) / q((m * m - left).into());
                }
            }
        }
        match claims {
            Claim::Sets(v) if got.keys().eq(v[i].iter()) => (),
            Claim::Frequencies(v)
                if got.len() == v[i].len()
                    && got.iter().all(|(k, a)| v[i].get(&k.to_string()) == Some(a)) => {}
            _ => return None,
        }
    }
    Some(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (parent, rule, claims): (Parent, Rule, Claim) = serde_json::from_str(&line?)?;
        println!("{}", check(&parent, &rule, &claims).is_some());
    }
    Ok(())
}
