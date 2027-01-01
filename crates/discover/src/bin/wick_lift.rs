//! Eliminate products of minimum weight while tracking generator multiples.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};
type Mon = [usize; 4];
type Row = BTreeMap<usize, Q>;
type Trace = Vec<(usize, usize, Vec<usize>, Q)>;
fn axpy(v: &mut Row, b: &Row, x: &Q) {
    for (&i, c) in b {
        let val = v.entry(i).or_default();
        *val -= x * c;
        if val.is_zero() {
            v.remove(&i);
        }
    }
}
fn solve(high: Vec<usize>, cubic: bool) -> Option<Trace> {
    if high.iter().any(|&i| i >= 64 || i.count_ones() % 2 == 1) {
        return None;
    }
    let mut rules = vec![];
    let mut seen = BTreeSet::new();
    for a in (1usize..64).filter(|i| i.count_ones() % 2 == 1) {
        for b in (0..a).filter(|i| i.count_ones() % 2 == 1 && (i ^ a).count_ones() >= 4) {
            let pairs: Vec<_> = (0..6)
                .map(|i| 1 << i)
                .filter(|i| i & (a ^ b) != 0)
                .map(|i| (a ^ i, b ^ i))
                .collect();
            let key: BTreeSet<_> = pairs.iter().map(|&(x, y)| (x.min(y), x.max(y))).collect();
            if seen.insert(key) {
                rules.push((a, b, pairs));
            }
        }
    }
    let low: Vec<_> = (0usize..64)
        .filter(|i| i.count_ones() % 2 == 0 && !high.contains(i))
        .collect();
    let mut cols = BTreeSet::new();
    let mut sources = vec![];
    for &u in &low {
        if cubic && u != 0 {
            continue;
        }
        for &v in low.iter().filter(|&&v| v >= u) {
            for (a, b, row) in &rules {
                let (x, y) = row[0];
                if (0..6).any(|i| {
                    [x, y, u, v].iter().filter(|&&k| k & (1 << i) != 0).count()
                        != if cubic { 1 } else { 2 }
                }) {
                    continue;
                }
                let terms: Vec<_> = row
                    .iter()
                    .enumerate()
                    .filter(|&(_, &(x, y))| low.contains(&x) && low.contains(&y))
                    .map(|(i, &(x, y))| {
                        let mut mon: Mon = [u, v, x, y];
                        mon.sort_unstable();
                        cols.insert(mon);
                        (mon, if i % 2 == 0 { Q::one() } else { -Q::one() })
                    })
                    .collect();
                if !terms.is_empty() {
                    sources.push((*a, *b, if cubic { vec![v] } else { vec![u, v] }, terms));
                }
            }
        }
    }
    let index: BTreeMap<_, _> = cols.into_iter().enumerate().map(|(i, m)| (m, i)).collect();
    let mut basis: BTreeMap<usize, (Row, Row)> = BTreeMap::new();
    for (id, (_, _, _, terms)) in sources.iter().enumerate() {
        let mut r: Row = terms.iter().map(|(m, q)| (index[m], q.clone())).collect();
        let mut w = Row::from([(id, Q::one())]);
        while let Some((&i, c)) = r.first_key_value() {
            let c = c.clone();
            if let Some((old, cert)) = basis.get(&i) {
                axpy(&mut r, old, &c);
                axpy(&mut w, cert, &c);
            } else {
                for v in r.values_mut().chain(w.values_mut()) {
                    *v /= &c;
                }
                basis.insert(i, (r, w));
                break;
            }
        }
    }
    let mut best = None;
    for i in (0..index.len()).rev() {
        let Some((r, w)) = basis.remove(&i) else {
            continue;
        };
        for (row, trace) in basis.values_mut() {
            if let Some(c) = row.get(&i).cloned() {
                axpy(row, &r, &c);
                axpy(trace, &w, &c);
            }
        }
        if r.len() == 1 && best.as_ref().is_none_or(|t: &Trace| w.len() < t.len()) {
            best = Some(
                w.into_iter()
                    .map(|(id, q)| {
                        let (a, b, m, _) = &sources[id];
                        (*a, *b, m.clone(), q)
                    })
                    .collect(),
            );
        }
    }
    best
}
fn main() -> discover::Result<()> {
    let cubic = std::env::args().nth(1).as_deref() == Some("--cubic");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?, cubic))?
        );
    }
    Ok(())
}
