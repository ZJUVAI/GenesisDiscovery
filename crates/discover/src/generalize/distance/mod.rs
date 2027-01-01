mod cover;
mod tight;
pub use tight::run as bounded_collision;
pub type Pair = (Vec<i64>, Vec<i64>);

// For a fixed difference, adding the same entries on both sides leaves
// one bounded linear equation. Prune impossible residual ranges.
pub fn complete(delta: &[i64]) -> Option<Pair> {
    if delta.len() > 24 || delta.iter().any(|x| !(-3..=3).contains(x)) {
        return None;
    }
    let h = delta.iter().sum::<i64>();
    if h <= 0 || h % 2 != 0 {
        return None;
    }
    let q = h / 2;
    let goal = q * q + 1;
    let mut lo = 0;
    let mut hi = 0;
    for (i, &d) in delta.iter().enumerate() {
        let w = q - i as i64;
        let p = w * d.max(0);
        let r = w * (3 + d.min(0));
        lo += p.min(r);
        hi += p.max(r);
    }
    if goal < lo || goal > hi {
        return None;
    }
    let mut bounds = vec![(0, 0); delta.len() + 1];
    for (i, &d) in delta.iter().enumerate().rev() {
        let p = (q - i as i64) * d.max(0);
        let r = (q - i as i64) * (3 + d.min(0));
        bounds[i] = (bounds[i + 1].0 + p.min(r), bounds[i + 1].1 + p.max(r));
    }
    let mut x = vec![];
    let mut left = goal;
    let mut states = std::collections::BTreeMap::from([(left, 0u64)]);
    for (i, &d) in delta.iter().enumerate() {
        let mut next = std::collections::BTreeMap::new();
        for (r, key) in states {
            for t in d.max(0)..=3 + d.min(0) {
                left = r - (q - i as i64) * t;
                if (bounds[i + 1].0..=bounds[i + 1].1).contains(&left) {
                    next.entry(left).or_insert(key | ((t as u64) << (2 * i)));
                }
            }
        }
        states = next;
    }
    let key = states.get(&0)?;
    for i in 0..delta.len() {
        x.push(((key >> (2 * i)) & 3) as i64);
    }
    let y = x.iter().zip(delta).map(|(t, d)| t - d).collect();
    Some((x, y))
}

use crate::{
    Result,
    engine::{Job, Run},
    evidence::{Attempt, Claim, Evidence, Record, Source},
    knowledge::Library,
};
use std::collections::{BTreeSet, HashMap};
use verify::distance::{Goal, Proof};

fn parent(r: &Record) -> Option<(Goal, &Proof)> {
    if let (Claim::Distance(g), Evidence::Distance(p)) = (&r.source.claim, &r.evidence) {
        Some((*g, p))
    } else {
        None
    }
}
fn transfer(g: Goal, r: &Record) -> Option<Proof> {
    let (old, p) = parent(r)?;
    if old.exponent != g.exponent {
        return None;
    }
    match p {
        Proof::Cover(v) if g.length >= old.length => Some(Proof::Cover(v.clone())),
        Proof::Separated { modulus } if g.length <= old.length && g.width <= old.width => {
            Some(Proof::Separated { modulus: *modulus })
        }
        Proof::Probe(v) if g.length <= old.length && g.width <= old.width => Some(Proof::Probe(
            v[..g.length].iter().map(|&x| x.min(g.width)).collect(),
        )),
        Proof::Collision(a, b) if g.length >= old.length && g.width >= old.width => {
            let pad = |v: &[u8]| {
                let mut w = v.to_vec();
                w.resize(g.length, 0);
                w
            };
            Some(Proof::Collision(pad(a), pad(b)))
        }
        _ => None,
    }
}
fn trial(g: Goal, p: Vec<u8>) -> Option<Proof> {
    let radix = usize::from(g.width) + 1;
    let size = radix.checked_pow(g.length as u32)?;
    if size > 262144 {
        return None;
    }
    let decode = |mut k: usize| {
        (0..g.length)
            .map(|_| {
                let v = (k % radix) as u8;
                k /= radix;
                v
            })
            .collect::<Vec<_>>()
    };
    let mut seen = HashMap::<i128, ([i128; 3], usize)>::new();

    for k in 0..size {
        let v = decode(k);
        let point = [0, 1, g.exponent].map(|e| {
            v.iter()
                .zip(&p)
                .enumerate()
                .map(|(i, (&a, &b))| (i128::from(a) - i128::from(b)) * (i as i128).pow(e))
                .sum()
        });
        let norm = point.iter().map(|x| x * x).sum();
        if let Some((prev, id)) = seen.insert(norm, (point, k))
            && prev != point
        {
            return Some(Proof::Collision(decode(id), v));
        }
    }
    Some(Proof::Probe(p))
}

pub(crate) fn solve(g: Goal, lib: &Library, reuse: bool, attempt: &mut Attempt) -> Evidence {
    let unknown = || Evidence::Unknown("no resolving certificate within budget".into());
    if !g.valid() || attempt.budget == 0 {
        return unknown();
    }
    if reuse && let [id] = attempt.parents.as_slice() {
        attempt.states += 1;
        if let Some(p) = lib
            .records
            .iter()
            .filter(|r| &r.id == id)
            .find_map(|r| transfer(g, r))
            && g.replay(&p).is_some()
        {
            attempt
                .observations
                .push("transported distance proof".into());
            return Evidence::Distance(p);
        }
        attempt.observations.push("distance transfer failed".into());
    }
    if attempt.states >= attempt.budget {
        return unknown();
    }
    if (usize::from(g.width) + 1)
        .checked_pow(g.length as u32)
        .is_some_and(|s| s <= 262144)
    {
        for i in 0..=g.length {
            if attempt.states >= attempt.budget {
                break;
            }
            attempt.states += 1;
            let mut p = vec![0; g.length];
            if i > 0 {
                p[i - 1] = 1
            }
            if let Some(proof) = trial(g, p)
                && g.replay(&proof).is_some()
            {
                return Evidence::Distance(proof);
            }
            if g.width >= 2 {
                break;
            }
        }
    } else if g.width == 3 && g.length <= 24 && g.exponent >= 4 {
        attempt.states += 1;
        let (count, result) = bounded_collision(g.length, g.exponent);
        attempt
            .observations
            .push(format!("difference nodes {count}"));
        if let Some((a, b)) = result {
            let convert = |v: Vec<i64>| v.into_iter().map(|x| x as u8).collect();
            let p = Proof::Collision(convert(a), convert(b));
            if g.replay(&p).is_some() {
                return Evidence::Distance(p);
            }
        }
    }
    if g.width == 1 && attempt.states < attempt.budget {
        attempt.states += 1;
        attempt.observations.push("binary prefix search".into());
        if let Some(p) = cover::search(g)
            && g.replay(&p).is_some()
        {
            return Evidence::Distance(p);
        }
    }
    if attempt.states < attempt.budget
        && g.length <= 21
        && g.width <= 3
        && (3..=10).contains(&g.exponent)
    {
        let modulus = (2u8..=12)
            .rev()
            .filter(|m| m.is_multiple_of(2))
            .find(|&m| (0..g.length as i64).all(|i| (i.pow(g.exponent) - i) % i64::from(m) == 0))
            .unwrap_or(2);
        let proof = Proof::Separated { modulus };
        attempt.states += 1;
        attempt
            .observations
            .push(format!("test separation modulo {modulus}"));
        if g.replay(&proof).is_some() {
            return Evidence::Distance(proof);
        }
    }
    unknown()
}

pub fn round(lib: Library, mut goals: Vec<Goal>, reuse: bool, reverse: bool) -> Result<Run> {
    let mut known = BTreeSet::new();
    for r in &lib.records {
        r.check(&r.source)?;
        let Some((g, p)) = parent(r) else { continue };
        known.insert(g);
        if reverse {
            let (n, b) = match p {
                Proof::Probe(_) | Proof::Separated { .. } => {
                    (g.length.saturating_sub(1), g.width.saturating_sub(1))
                }
                Proof::Collision(..) | Proof::Cover(_) => (g.length + 1, g.width + 1),
            };
            goals.extend(
                [Goal { length: n, ..g }, Goal { width: b, ..g }]
                    .into_iter()
                    .filter(|x| x.valid()),
            );
        }
    }
    let mut queue = vec![];
    for g in goals {
        if !g.valid() {
            return Err("invalid distance goal".into());
        }
        if !known.insert(g) {
            continue;
        }
        let parents = if reuse {
            lib.records
                .iter()
                .find(|r| transfer(g, r).is_some())
                .map(|r| vec![r.id.clone()])
                .unwrap_or_default()
        } else {
            vec![]
        };
        queue.push(Job {
            source: Source {
                claim: Claim::Distance(g),
                parameters: Default::default(),
            },
            parents,
            generator: "distance".into(),
        });
    }
    let mut run = Run::new("distance-v1".into(), 0, queue);
    run.snapshot = lib.records;
    run.retrieve = reuse;
    run.max_states = 20;
    Ok(run)
}
