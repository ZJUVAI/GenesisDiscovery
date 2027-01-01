//! Exact exchange search for the least possible peak at fixed polynomial degree.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};

type ResultRow = (Vec<i64>, Vec<Z>, usize);
fn fit(nodes: &[i64], points: &[(Z, Q)]) -> Vec<Z> {
    let mut poly = vec![Z::zero(); nodes.len()];
    let mut common = Z::one();
    for (i, k) in nodes.iter().enumerate() {
        let (x, w) = &points[*k as usize];
        let mut term = vec![Z::one()];
        let mut divisor = w.numer().clone();
        for h in nodes {
            if h == k {
                continue;
            }
            let y = &points[*h as usize].0;
            divisor *= y - x;
            term.push(Z::zero());
            for t in (1..term.len()).rev() {
                term[t] = &term[t] * y - &term[t - 1];
            }
            term[0] *= y;
        }
        let value = Q::new(
            if i % 2 == 0 {
                w.denom().clone()
            } else {
                -w.denom()
            },
            divisor,
        );
        let ratio = Q::new(common.clone(), value.denom().clone());
        for (a, b) in poly.iter_mut().zip(term) {
            *a = &*a * ratio.denom() + b * value.numer() * ratio.numer();
        }
        common *= ratio.denom();
    }
    poly
}

fn search([j, n, s]: [i64; 3], mut nodes: Vec<i64>, local: bool) -> Option<ResultRow> {
    if !(2..=32).contains(&j)
        || !(1..=128).contains(&n)
        || !(1..j).contains(&s)
        || 3 * (j / 2 + 1) > 2 * n
        || nodes.len() != (j / 2 + 2) as usize
        || nodes.windows(2).any(|x| x[0] >= x[1])
    {
        return None;
    }
    let start = (n - s).div_euclid(j) + 1;
    if nodes[0] < start || *nodes.last()? >= 4 * n {
        return None;
    }
    let mut points = vec![(Z::zero(), Q::zero()); (4 * n + 1) as usize];
    let point = |k: i64| {
        let r = j * k + s;
        let mut a = Z::from(j.pow(3));
        let mut b = Z::from(r.pow(3));
        for i in 1..=n {
            a *= j.pow(4) * i * i * (r * r - i * i);
            b *= (r * r - i * i * j * j).pow(2);
        }
        (Z::from(r * r), Q::new(a, b))
    };
    for turn in 0..4096 {
        let mut scan = Vec::new();
        if local && *nodes.last()? < n {
            for &k in &nodes {
                scan.extend((k - 1).max(start)..=k + 1);
            }
            if *nodes.last()? >= n - (j / 2 + 1) {
                scan.extend(n..=2 * n);
            }
            scan.sort_unstable();
            scan.dedup();
        } else {
            scan.extend(start..=4 * n);
        }
        for &k in &scan {
            let p = &mut points[k as usize];
            if p.0.is_zero() {
                *p = point(k);
            }
        }
        let poly = fit(&nodes, &points);
        let mut peak = Z::zero();
        let mut den = Z::one();
        let mut best = 0;
        let mut negative = false;
        for i in scan {
            let (x, w) = &points[i as usize];
            let v = poly.iter().rev().fold(Z::zero(), |y, c| y * x + c) * w.numer();
            if v.abs() * &den > &peak * w.denom() {
                peak = v.abs();
                den = w.denom().clone();
                best = i;
                negative = v.is_negative();
            }
        }
        let pos = match nodes.binary_search(&best) {
            Ok(_) => return Some((nodes, poly, turn)),
            Err(i) => i,
        };
        if (pos % 2 == 1) == negative {
            if pos == nodes.len() {
                nodes.remove(0);
                nodes.push(best);
            } else {
                nodes[pos] = best;
            }
        } else if pos == 0 {
            nodes.pop();
            nodes.insert(0, best);
        } else {
            nodes[pos - 1] = best;
        }
    }
    None
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let (key, nodes) = serde_json::from_str(&line?)?;
        println!(
            "{}",
            serde_json::to_string(&search(
                key,
                nodes,
                std::env::args().nth(1).as_deref() == Some("local")
            ))?
        );
    }
    Ok(())
}
