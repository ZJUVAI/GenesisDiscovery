//! Align two sparse rows at their private columns. Factor each residual.
use serde::Serialize;
use std::io::{self, BufRead};
type Mon = Vec<i32>;
#[derive(Serialize)]
struct Lift {
    scale: [Vec<usize>; 3],
    residual: Vec<(usize, i32, Vec<usize>)>,
}
fn factors(v: &Mon) -> Vec<usize> {
    v.iter()
        .enumerate()
        .flat_map(|(i, &x)| std::iter::repeat_n(i, x as usize))
        .collect()
}
// Choose node factors from the most frequent difference between two rows.
fn reduce(n: usize, edge: (usize, usize)) -> Option<Vec<i32>> {
    let e = |i, j| i32::from(![edge.0, edge.1].contains(&i) && ![edge.0, edge.1].contains(&j));
    let mut shift = vec![0; n];
    for (i, v) in shift.iter_mut().enumerate().skip(1) {
        let mut count = [0; 3];
        for j in 1..n {
            if j != i {
                count[(e(i, j) - e(0, j) + 1) as usize] += 1;
            }
        }
        *v = count.iter().position(|&t| t * 2 > n - 2)? as i32 - 1;
    }
    let floor = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .map(|(i, j)| e(i, j) - shift[i] - shift[j])
        .min()?;
    shift.push(floor);
    Some(shift)
}
fn solve((n, r, law): (usize, usize, Vec<i32>), short: bool) -> Option<Lift> {
    if !(4..=32).contains(&n)
        || r == 0
        || r >= n - 1
        || law.len() != 21
        || law.iter().any(|&x| !(-1..=1).contains(&x))
    {
        return None;
    }
    let edges: Vec<_> = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .collect();
    let offsets = if short {
        edges
            .iter()
            .map(|&e| reduce(n, e))
            .collect::<Option<Vec<_>>>()?
    } else {
        vec![vec![0; n + 1]; edges.len()]
    };
    let row = |omit: usize, i: usize| -> Mon {
        edges
            .iter()
            .zip(&offsets)
            .map(|(&(a, b), v)| {
                i32::from(![a, b].contains(&omit) && ![a, b].contains(&i)) - v[omit] - v[i] - v[n]
            })
            .collect()
    };
    let l = n - 1;
    let diff = |a: Mon, b: Mon| a.iter().zip(b).map(|(x, y)| x - y).collect::<Mon>();
    let sum = |a: &Mon, b: Mon| a.iter().zip(b).map(|(x, y)| x + y).collect::<Mon>();
    let left = diff(row(r, 0), row(l, 0));
    let right = diff(row(r, l), row(0, l));
    let common: Mon = left
        .iter()
        .zip(&right)
        .map(|(&a, &b)| 0.max(-a).max(-b))
        .collect();
    let scales = [sum(&common, left), sum(&common, right), common];
    let mut residual = vec![];
    for i in 1..l {
        if i == r {
            continue;
        }
        let terms = [l, 0, r]
            .into_iter()
            .enumerate()
            .map(|(j, o)| {
                let sign = if (i - usize::from(o < i)) % 2 == 0 {
                    1
                } else {
                    -1
                };
                (
                    if j == 2 { sign } else { -sign },
                    sum(&scales[j], row(o, i)),
                )
            })
            .collect::<Vec<_>>();
        let base: Mon = (0..edges.len())
            .map(|j| terms[0].1[j].min(terms[1].1[j]).min(terms[2].1[j]))
            .collect();
        let mut support: Vec<_> = terms
            .iter()
            .flat_map(|(_, v)| factors(&diff(v.clone(), base.clone())))
            .collect();
        support.sort_unstable();
        support.dedup();
        if support.len() != 6 {
            return None;
        }
        let mut v = vec![0; 21];
        for (sign, t) in terms {
            let pair = factors(&diff(t, base.clone()));
            if pair.len() != 2 {
                return None;
            }
            let a = support.binary_search(&pair[0]).ok()?;
            let b = support.binary_search(&pair[1]).ok()?;
            v[a * (13 - a) / 2 + b - a] += sign;
        }
        let s = [1, -1]
            .into_iter()
            .find(|&s| law.iter().zip(&v).all(|(x, y)| s * x == *y))?;
        residual.push((i, s, factors(&base)));
    }
    Some(Lift {
        scale: scales.each_ref().map(factors),
        residual,
    })
}
// Perturb one edge of a gap model and solve the endpoint equations.
fn counter((n, r, i): (usize, usize, usize)) -> Option<Vec<i64>> {
    if !(4..=8).contains(&n) || r == 0 || i == 0 || i == r || i >= n - 1 || r >= n - 1 {
        return None;
    }
    let l = n - 1;
    let k = |a: usize, b: usize| (b - a) as i64 + i64::from((a, b) == (i.min(r), i.max(r)));
    let mut out: Vec<_> = (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| k(a, b)))
        .collect();
    let mut t = vec![0; n];
    t[i] = k(0, l);
    t[0] = -k(i, l);
    t[l] = -k(0, i);
    let value = t[0] * k(0, r) - t[l] * k(r, l) + t[i] * if i < r { k(i, r) } else { -k(r, i) };
    for (a, u) in t.into_iter().enumerate() {
        let d = (0..n)
            .filter(|&b| a != b)
            .map(|b| k(a.min(b), a.max(b)))
            .product::<i64>();
        out.push(-value.signum() * u * d * if a % 2 == 0 { 1 } else { -1 });
    }
    Some(out)
}
type Shifts = (Vec<i32>, Vec<i32>);
fn bridge(n: usize) -> Option<Vec<Shifts>> {
    if !(4..=32).contains(&n) {
        return None;
    }
    (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .map(|edge| {
            let v = reduce(n, edge)?;
            let top = *v[..n].iter().max()?;
            Some((
                v[..n].iter().map(|x| top - x).collect(),
                v[..n].iter().map(|x| x + top + v[n]).collect(),
            ))
        })
        .collect()
}
fn main() -> discover::Result<()> {
    let short = std::env::args().nth(1).as_deref() == Some("--short");
    let ablate = std::env::args().nth(1).as_deref() == Some("--remove");
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--bridge") {
            println!(
                "{}",
                serde_json::to_string(&bridge(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        if ablate {
            println!(
                "{}",
                serde_json::to_string(&counter(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?, short))?
        );
    }
    Ok(())
}
