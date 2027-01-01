//! Learn local signs of cancellations from a proof and reuse them in elimination.
use super::{Row, combine};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

type System = (Vec<Vec<i64>>, Vec<i64>);
type Parent = (Vec<Vec<i64>>, Vec<i64>, Vec<i64>);
type Signature = [usize; 8];
type ResultRow = (Option<Vec<i64>>, usize, usize);
type Output = (Vec<Signature>, Vec<ResultRow>);

fn key(a: &Row, b: &Row, w: usize) -> Signature {
    let mut counts = [0; 8];
    for (&x, &y) in a[1..w].iter().zip(&b[1..w]) {
        if x != 0 && y != 0 {
            counts[usize::from(x < 0) * 2 + usize::from(y < 0)] += 1;
        } else if x != 0 {
            counts[4 + usize::from(x < 0)] = 1;
        } else if y != 0 {
            counts[6 + usize::from(y < 0)] = 1;
        }
    }
    counts
}

fn run(
    (rows, goal): System,
    mut learn: Option<&mut BTreeSet<Signature>>,
    policy: Option<&BTreeSet<Signature>>,
) -> Option<ResultRow> {
    let w = goal.len();
    if !(2..=24).contains(&w) || rows.len() > 64 || rows.iter().any(|r| r.len() != w) {
        return None;
    }
    let n = rows.len();
    let mut active = Vec::new();
    for (i, r) in rows.into_iter().enumerate() {
        let mut v: Row = r.into_iter().map(i128::from).collect();
        v.resize(w + n, 0);
        v[w + i] = 1;
        active.push(v);
    }
    let mut cols: Vec<_> = (1..w).filter(|&i| goal[i] == 0).collect();
    let mut made = 0;
    let mut skipped = 0;
    while !cols.is_empty() {
        let i = *cols.iter().min_by_key(|&&i| {
            active.iter().filter(|r| r[i] > 0).count() * active.iter().filter(|r| r[i] < 0).count()
        })?;
        cols.retain(|&j| j != i);
        let mut next = BTreeMap::new();
        let mut add = |v: Row| {
            let g = v[..w].iter().fold(0i128, |x, y| x.gcd(y)).max(1);
            let dir: Row = v[..w].iter().map(|t| t / g).collect();
            next.entry(dir).or_insert(v);
        };
        for a in &active {
            if a[i] == 0 {
                add(a.clone())
            }
            if a[i] > 0 {
                for b in active.iter().filter(|r| r[i] < 0) {
                    let sig = key(a, b, w);
                    if policy.is_some_and(|p| !p.contains(&sig)) {
                        skipped += 1;
                        continue;
                    }
                    if let Some(ref mut dest) = learn {
                        dest.insert(sig);
                    }
                    made += 1;
                    if made > 20000 {
                        return None;
                    }
                    add(combine(a, b, i)?);
                }
            }
        }
        if next.len() > 512 {
            return None;
        }
        active = next.into_values().collect();
    }
    for row in active {
        let i = goal.iter().position(|&x| x != 0)?;
        let x = i128::from(goal[i]);
        let y = row[i];
        if x.signum() != y.signum() {
            continue;
        }
        let g = x.gcd(&y);
        let u = x.abs() / g;
        let v = y.abs() / g;
        if goal.iter().zip(&row).all(|(&q, &a)| {
            a.checked_mul(u)
                .is_some_and(|t| Some(t) == i128::from(q).checked_mul(v))
        }) {
            let mut proof = row[w..]
                .iter()
                .map(|x| i64::try_from(x.checked_mul(u)?).ok())
                .collect::<Option<Vec<_>>>()?;
            proof.extend([0, i64::try_from(v).ok()?]);
            return Some((Some(proof), made, skipped));
        }
    }
    Some((None, made, skipped))
}

pub fn solve(parents: Vec<Parent>, test: Vec<System>, restrict: bool) -> Option<Output> {
    if parents.len() > 64 || test.len() > 1024 {
        return None;
    }
    let mut rules = BTreeSet::new();
    for (rows, g, weights) in parents {
        if rows.len() + 2 != weights.len() {
            return None;
        }
        let active = rows
            .into_iter()
            .zip(weights)
            .filter_map(|(row, c)| (c > 0).then_some(row))
            .collect();
        let mut tmp = BTreeSet::new();
        if run((active, g), Some(&mut tmp), None)?.0.is_some() {
            rules.extend(tmp);
        }
    }
    let results = test
        .into_iter()
        .map(|s| run(s, None, restrict.then_some(&rules)))
        .collect::<Option<_>>()?;
    Some((rules.into_iter().collect(), results))
}
