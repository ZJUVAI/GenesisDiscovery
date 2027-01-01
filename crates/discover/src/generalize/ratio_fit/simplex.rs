//! Infer a rule for redundant probes from small exact rank calculations.
use num_bigint::BigInt as Z;
use serde::Serialize;
use verify::relative::simplex::{Basis, Probe};

pub(super) fn nodes(r: u8, d: u8) -> Vec<Vec<u8>> {
    let mut out = vec![vec![0; r.into()]];
    let mut prev = 0;
    for _ in 0..d {
        let end = out.len();
        for j in prev..end {
            let x = out[j].clone();
            for i in 0..x.len() {
                let mut y = x.clone();
                y[i] += 1;
                out.push(y);
                if x[i] > 0 {
                    break;
                }
            }
        }
        prev = end;
    }
    out
}

fn all([r, d]: [u8; 2]) -> Vec<Probe> {
    (0..usize::from(r))
        .flat_map(|i| nodes(r, 2 * d - 1).into_iter().map(move |x| (i, x)))
        .collect()
}

fn training(g: [u8; 2]) -> Option<Vec<(Probe, bool)>> {
    let exps = nodes(g[0], g[1]);
    let mut rows = vec![None; exps.len() * (exps.len() - 1) / 2];
    let mut labels = vec![];
    for (i, x) in all(g) {
        let at = |v: &[u8]| -> Vec<Z> {
            exps.iter()
                .map(|e| {
                    e.iter()
                        .zip(v)
                        .map(|(&a, &b)| Z::from(b).pow(a.into()))
                        .product()
                })
                .collect()
        };
        let a = at(&x);
        let mut y = x.clone();
        y[i] += 1;
        let b = at(&y);
        let mut row = vec![];
        for k in 1..a.len() {
            for j in 0..k {
                row.push(&a[j] * &b[k] - &a[k] * &b[j]);
            }
        }
        labels.push(((i, x), !super::grid::add(&mut rows, row)));
    }
    let probes = labels
        .iter()
        .filter(|(_, omit)| !*omit)
        .map(|(p, _)| p.clone())
        .collect();
    Basis { probes }.check(&g)?;
    Some(labels)
}

#[derive(Clone, Copy, Serialize, Debug)]
pub enum Feature {
    Boundary,
    First,
    Last,
    Active,
    Earlier,
    Later,
    Single,
}

impl Feature {
    fn test(self, d: u8, (i, x): &Probe) -> bool {
        match self {
            Self::Boundary => x.iter().sum::<u8>() == 2 * d - 1,
            Self::First => *i == 0,
            Self::Last => *i + 1 == x.len(),
            Self::Active => x[*i] > 0,
            Self::Earlier => x[..*i].iter().all(|&v| v == 0),
            Self::Later => x[*i + 1..].iter().all(|&v| v == 0),
            Self::Single => x.iter().filter(|&&v| v > 0).count() == 1,
        }
    }
}

pub fn infer() -> Option<Vec<Feature>> {
    use Feature::*;
    let features = [Boundary, First, Last, Active, Earlier, Later, Single];
    let mut labels = vec![];
    for g in [[1, 1], [2, 1], [2, 2], [3, 2]] {
        for (p, b) in training(g)? {
            labels.push((g[1], p, b));
        }
    }
    let mut rules = vec![];
    for mask in 0..1usize << features.len() {
        let rule: Vec<_> = features
            .iter()
            .enumerate()
            .filter(|(j, _)| mask & (1 << j) != 0)
            .map(|(_, f)| *f)
            .collect();
        if labels
            .iter()
            .all(|(d, p, b)| *b == rule.iter().all(|f| f.test(*d, p)))
        {
            rules.push(rule);
        }
    }
    let [rule] = rules.as_slice() else {
        return None;
    };
    Some(rule.clone())
}

pub fn predict(g: [u8; 2], rule: &[Feature]) -> Option<Basis> {
    if !(1..=6).contains(&g[0])
        || !(1..=5).contains(&g[1])
        || u16::from(g[0]) * u16::from(g[1]) > 12
    {
        return None;
    }
    let probes = all(g)
        .into_iter()
        .filter(|p| !rule.iter().all(|f| f.test(g[1], p)))
        .collect();
    let b = Basis { probes };
    b.check(&g)?;
    Some(b)
}

/// Reuse the fitted rule by grouping incoming edges at the outer endpoints.
pub fn partition(g: [u8; 2], rule: &[Feature]) -> Option<verify::relative::simplex::Partition> {
    use std::collections::{BTreeMap, BTreeSet};
    let baseline: BTreeSet<_> = predict(g, rule)?.probes.into_iter().collect();
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (i, x) in all(g) {
        if x.iter().sum::<u8>() == 2 * g[1] - 1 {
            let mut end = x.clone();
            end[i] += 1;
            let weight = end[i];
            groups.entry(end).or_default().push(((i, x), weight));
        }
    }
    let groups: Vec<_> = groups.into_values().collect();
    if !groups
        .iter()
        .all(|v| v.iter().filter(|(p, _)| !baseline.contains(p)).count() == 1)
    {
        return None;
    }
    let count = groups
        .iter()
        .map(|v| Z::from(v.len()))
        .product::<Z>()
        .to_string();
    let w = verify::relative::simplex::Partition { groups, count };
    w.check(&g)?;
    Some(w)
}

/// Lift each relation on the last layer by successive backward differences.
pub fn lift(
    g: [u8; 2],
    groups: &verify::relative::simplex::Partition,
    rule: &[Feature],
) -> Option<verify::relative::simplex::Dual> {
    use std::collections::BTreeMap;
    groups.check(&g)?;
    let mut points = all(g);
    points.sort();
    let mut rows = vec![];
    for group in &groups.groups {
        let mut row = BTreeMap::<usize, i32>::new();
        for ((axis, x), w) in group {
            let mut terms = BTreeMap::from([(x.clone(), i32::from(*w))]);
            for (i, &n) in x.iter().enumerate() {
                for _ in 0..n {
                    let mut next = terms.clone();
                    for (mut y, c) in terms {
                        y[i] = y[i].checked_sub(1)?;
                        *next.entry(y).or_default() -= c;
                    }
                    terms = next;
                }
            }
            for (y, c) in terms {
                let j = points.binary_search(&(*axis, y)).ok()?;
                *row.entry(j).or_default() += c;
            }
        }
        rows.push(row.into_iter().filter(|(_, c)| *c != 0).collect());
    }
    let w = verify::relative::simplex::Dual {
        basis: predict(g, rule)?,
        rows,
    };
    w.check(&g)?;
    Some(w)
}
