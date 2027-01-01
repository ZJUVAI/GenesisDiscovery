//! Search three coefficient boxes for an unnamed positive fixed-point input.
use super::*;
use std::collections::BTreeSet;
pub(super) fn run() -> Result<Vec<Hit>, Box<dyn std::error::Error>> {
    let mut digits = String::new();
    std::io::stdin().read_line(&mut digits)?;
    let digits = digits.trim();
    if digits.len() > 602 || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid target".into());
    }
    let scale = I::from(10).pow(600);
    let value = digits.parse::<I>()?;
    if value <= I::zero() || value >= &scale * 8 {
        return Err("out of range".into());
    }
    let t = Target {
        value,
        scale,
        radius: I::from(2),
    };
    let table = Lookup::build(&t, 20);
    let mut rows = BTreeSet::new();
    for degree in 1..=3 {
        let mut aa = vec![];
        let mut bb = vec![];
        match degree {
            1 => {
                for i in 1..=36 {
                    for j in 0..=18 {
                        aa.push(vec![i, j])
                    }
                }
                for i in -256..=256 {
                    bb.push(vec![i, 0, 0])
                }
                for i in -12..=12 {
                    for j in -6..=6 {
                        if j != 0 {
                            bb.push(vec![i, j, 0])
                        }
                    }
                }
                for i in -8..=8 {
                    bb.push(vec![0, 0, i])
                }
            }
            2 => {
                for i in 1..=12 {
                    for j in 0..=12 {
                        for k in 0..=5 {
                            aa.push(vec![i, j, k])
                        }
                    }
                }
                for i in -12..=12 {
                    for j in -4..=4 {
                        bb.push(vec![i, j, 0, 0, 0])
                    }
                }
            }
            _ => {
                for i in 1..=20 {
                    for j in -2..=7 {
                        for k in -3..=3 {
                            aa.push(vec![2 * i, 3 * i, i + 2 * j + k, j])
                        }
                    }
                }
                for i in -24..=24 {
                    bb.push(vec![i, 0, 0, 0, 0, 0, 0])
                }
            }
        }
        bb.retain(|b| (1..128).all(|n| poly(b, n) != 0));
        let pairs: Vec<_> = aa
            .par_iter()
            .flat_map_iter(|a| {
                let mut pairs = vec![];
                for b in &bb {
                    let key = key_at(a, b, 128);
                    table.visit(key, |m| pairs.push((a, b, m)));
                }
                pairs
            })
            .collect();
        eprintln!(
            "degree={degree} count={} pairs={}",
            aa.len() * bb.len(),
            pairs.len()
        );
        for (a, b, m) in pairs {
            let (p, q) = exact(a, b, 1000);
            if t.matches(m, &p, &q, 100) {
                rows.insert(("opaque".to_owned(), a.clone(), b.clone(), m));
            }
        }
    }
    Ok(rows.into_iter().collect())
}
