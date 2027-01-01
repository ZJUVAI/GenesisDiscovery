//! Exhaust binary supports by growing representatives with one more subset.
mod wick_common;
use std::collections::BTreeSet;
use std::io::{self, BufRead};
fn orbit(s: u64) -> BTreeSet<u64> {
    let mut seen = BTreeSet::from([s]);
    let mut todo = vec![s];
    while let Some(value) = todo.pop() {
        let mut images = [0; 6];
        let mut rest = value;
        while rest != 0 {
            let k = rest.trailing_zeros();
            rest &= rest - 1;
            for (i, v) in images[..5].iter_mut().enumerate() {
                let flip = ((k >> i) ^ (k >> (i + 1))) & 1;
                *v |= 1u64 << (k ^ ((3 * flip) << i));
            }
            images[5] |= 1u64 << (k ^ 3);
        }
        for v in images {
            if seen.insert(v) {
                todo.push(v);
            }
        }
    }
    seen
}
type Group = (Vec<usize>, usize);
fn scan(n: usize) -> Option<Vec<Vec<Group>>> {
    if n > 8 {
        return None;
    }
    let mut prev = vec![0u64];
    let mut out = vec![];
    let mut total = 1usize;
    for j in 0..=n {
        let mut next = BTreeSet::new();
        let mut reps = vec![];
        let mut count = 0;
        let mut accepted = vec![];
        if j == 0 {
            next.insert(0);
        } else {
            for s in prev {
                for k in (0usize..64).filter(|x| x.count_ones() % 2 == 0) {
                    let t = s | (1 << k);
                    if t != s {
                        next.insert(t);
                    }
                }
            }
            total = (total * (33 - j)).checked_div(j)?;
        }
        while let Some(v) = next.pop_first() {
            let images = orbit(v);
            let rep = images.first().copied()?;
            count += images.len();
            for t in &images {
                next.remove(t);
            }
            reps.push(rep);
            let w = std::array::from_fn(|i| ((rep >> i) & 1) as u8);
            if wick_common::audit(&w).is_some() {
                accepted.push(((0..64).filter(|&i| w[i] != 0).collect(), images.len()));
            }
        }
        if count != total {
            return None;
        }
        prev = reps;
        out.push(accepted);
    }
    Some(out)
}
type Rule = Vec<(usize, usize)>;
fn enumerate(
    n: usize,
    s: u64,
    coords: &[usize],
    rules: &[Vec<Rule>],
    accepted: &mut BTreeSet<u64>,
) -> u64 {
    if n == coords.len() {
        accepted.insert(s);
        return 1;
    }
    let mut count = 0;
    let k = coords[n];
    for v in [s, s | (1u64 << k)] {
        if rules[k].iter().all(|r| {
            let mut histogram = [0; 3];
            for &(a, b) in r {
                histogram[(((v >> a) & 1) + ((v >> b) & 1)) as usize] += 1;
            }
            histogram.into_iter().find(|&x| x > 0) != Some(1)
        }) {
            count += enumerate(n + 1, v, coords, rules, accepted);
        } else {
            count += 1u64 << (coords.len() - n - 1);
        }
    }
    count
}
fn full() -> Option<Vec<Vec<Group>>> {
    let coords: Vec<_> = (0usize..64).filter(|i| i.count_ones() % 2 == 0).collect();
    let mut unique = BTreeSet::new();
    for a in (0usize..64).filter(|i| i.count_ones() % 2 == 1) {
        for b in (0..a).filter(|i| i.count_ones() % 2 == 1 && (a ^ i).count_ones() >= 4) {
            let mut row: Rule = (0..6)
                .map(|i| 1 << i)
                .filter(|i| i & (a ^ b) != 0)
                .map(|i| ((a ^ i).min(b ^ i), (a ^ i).max(b ^ i)))
                .collect();
            row.sort_unstable();
            unique.insert(row);
        }
    }
    if unique.len() != 76 {
        return None;
    }
    let mut rules = vec![vec![]; 64];
    for r in unique {
        rules[r.iter().map(|p| p.1).max()?].push(r);
    }
    let mut accepted = BTreeSet::new();
    if enumerate(0, 0, &coords, &rules, &mut accepted) != 1u64 << 32 {
        return None;
    }
    let mut out = vec![vec![]; 33];
    while let Some(v) = accepted.first().copied() {
        let all = orbit(v);
        for k in &all {
            if !accepted.remove(k) {
                return None;
            }
        }
        let rep: Vec<_> = coords
            .iter()
            .copied()
            .filter(|&i| v >> i & 1 != 0)
            .collect();
        let weights = std::array::from_fn(|i| ((v >> i) & 1) as u8);
        wick_common::audit(&weights)?;
        out[rep.len()].push((rep, all.len()));
    }
    Some(out)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args().nth(1).as_deref() == Some("--all") {
        println!("{}", serde_json::to_string(&full())?);
        return Ok(());
    }
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&scan(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
