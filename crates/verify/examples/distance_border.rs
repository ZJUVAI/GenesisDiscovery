//! Check a frontier of boxes by exact distances and disjoint prefix covers.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};
type Row = Vec<i64>;
type Collision = (Row, Row, Row);
type Record = (u32, Vec<(Row, Vec<Collision>)>);
fn image(v: &[i64], e: u32) -> [i64; 3] {
    [0, 1, e].map(|k| {
        v.iter()
            .enumerate()
            .map(|(i, x)| (i as i64).pow(k) * x)
            .sum()
    })
}
fn distance(x: [i64; 3], y: [i64; 3]) -> i64 {
    x.iter().zip(y).map(|(a, b)| (a - b).pow(2)).sum()
}
fn check((e, frontier): Record) -> Option<()> {
    if !(1..=4).contains(&e) || !(1..=8).contains(&frontier.len()) || frontier.last()?.0.len() != 1
    {
        return None;
    }
    let mut prev = usize::MAX;
    for (k, (v, collisions)) in frontier.iter().enumerate() {
        if v.len() > prev || (k > 0 && prev == 1) {
            return None;
        }
        prev = v.len();
        check_row(e, k as i64 + 1, v, collisions, true)?;
    }
    Some(())
}

fn check_row(e: u32, width: i64, v: &Row, collisions: &[Collision], complete: bool) -> Option<()> {
    if !(1..=4).contains(&e) || !(1..=8).contains(&width) {
        return None;
    }
    let radix = width + 1;
    let n = v.len();
    if !(1..=18).contains(&n)
        || radix.checked_pow(n as u32 + u32::from(complete))? > 262144
        || collisions.len() > 262144
    {
        return None;
    }

    let legal = |r: &Row| r.iter().all(|x| (0..radix).contains(x));
    if !legal(v) {
        return None;
    }
    let center = image(v, e);
    let mut seen = BTreeMap::new();
    for mut id in 0..radix.pow(n as u32) {
        let r: Row = (0..n)
            .map(|_| {
                let x = id % radix;
                id /= radix;
                x
            })
            .collect();
        let p = image(&r, e);
        if seen.insert(distance(center, p), p).is_some_and(|q| q != p) {
            return None;
        }
    }
    if !complete {
        return collisions.is_empty().then_some(());
    }
    let mut cover = BTreeSet::new();
    for (probe, a, b) in collisions {
        let l = probe.len();
        if !(1..=n + 1).contains(&l)
            || a.len() != l
            || b.len() != l
            || !legal(probe)
            || !legal(a)
            || !legal(b)
        {
            return None;
        }
        let x = image(a, e);
        let y = image(b, e);
        let c = image(probe, e);
        if x == y || distance(x, c) != distance(y, c) {
            return None;
        }
        // Append the probe suffix to both endpoints. Distances stay fixed.
        let first = probe.iter().fold(0, |v, x| v * radix + x);
        let size = radix.pow((n + 1 - l) as u32);
        if !cover.insert((first * size, (first + 1) * size)) {
            return None;
        }
    }
    let mut pos = 0;
    for (start, end) in cover {
        if start != pos {
            return None;
        }
        pos = end;
    }
    if pos != radix.pow(n as u32 + 1) {
        return None;
    }
    Some(())
}
fn main() -> io::Result<()> {
    let single = std::env::args().nth(1).as_deref() == Some("--row");
    for line in io::stdin().lock().lines() {
        let line = line?;
        let valid = if single {
            type Trial = (u32, i64, Row, Vec<Collision>, bool);
            serde_json::from_str::<Trial>(&line)
                .ok()
                .and_then(|(e, b, v, c, complete)| check_row(e, b, &v, &c, complete))
        } else {
            serde_json::from_str(&line).ok().and_then(check)
        };
        println!("{}", valid.is_some());
    }
    Ok(())
}
