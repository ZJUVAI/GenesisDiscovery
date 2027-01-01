//! Fit all moment updates from coefficients of short finite sums.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};

use verify::finite_sum::moments::Transition;

fn coefficients(n: usize, a: usize) -> Vec<Z> {
    let mut weights = vec![Z::one()];
    for k in 1..=n {
        weights.push(&weights[k - 1] * (n + 1 - k) / k);
    }
    weights.into_iter().map(|w| w.pow(a as u32)).collect()
}

fn snapshot(n: usize, a: usize) -> Option<Vec<Vec<Q>>> {
    let old = coefficients(n - 1, a);
    let new = coefficients(n, a);
    let matrix = (0..2 * a)
        .map(|k| {
            let mut row = vec![];
            for shift in 0..2 {
                for j in 0..a {
                    let v = k
                        .checked_sub(shift)
                        .and_then(|u| old.get(u).map(|w| w * Z::from(u).pow(j as u32)))
                        .unwrap_or_default();
                    row.push(Q::from_integer(v));
                }
            }
            for j in 0..a {
                row.push(Q::from_integer(
                    -&new[k] * Z::from(k).pow(j as u32) * Z::from(n).pow((a - 1 - j) as u32),
                ));
            }
            row
        })
        .collect();
    let basis = algebra::rational_nullspace_basis(matrix, 3 * a)?;
    if basis.len() != a {
        return None;
    }
    for (j, v) in basis.iter().enumerate() {
        for (t, x) in v[2 * a..].iter().enumerate() {
            if (j == t && !x.is_one()) || (j != t && !x.is_zero()) {
                return None;
            }
        }
    }
    Some(basis)
}

pub fn fit(a: usize) -> Option<Transition> {
    if !(1..=8).contains(&a) {
        return None;
    }
    let data = (2 * a..3 * a)
        .map(|n| snapshot(n, a))
        .collect::<Option<Vec<_>>>()?;
    let mut rows = vec![vec![[vec![], vec![]]; a]; a];
    for (j, row) in rows.iter_mut().enumerate() {
        for (t, entry) in row.iter_mut().enumerate() {
            for (shift, p) in entry.iter_mut().enumerate() {
                let mut v: Vec<_> = data.iter().map(|m| m[j][t + a * shift].clone()).collect();
                for i in 1..a {
                    for k in (i..a).rev() {
                        v[k] = &v[k] - &v[k - 1];
                    }
                }
                for _ in 1..2 * a {
                    for k in (0..a - 1).rev() {
                        v[k] = &v[k] - &v[k + 1];
                    }
                }
                if v.iter().any(|q| !q.is_integer()) {
                    return None;
                }
                *p = v.into_iter().map(|x| x.to_integer()).collect();
            }
        }
    }
    let law = Transition { rows };
    law.check(a)?;
    Some(law)
}

fn features(a: usize, j: usize, t: usize) -> [Z; 4] {
    [a.into(), j.into(), t.into(), Z::one()]
}
type Rule = Vec<Z>;
fn learn(parents: &[Transition], side: usize) -> Option<Rule> {
    let mut matrix = vec![];
    for parent in parents {
        let a = parent.rows.len();
        for (j, row) in parent.rows.iter().enumerate() {
            let skip = if side == 0 { j } else { 0 };
            let v: Vec<_> = row[skip..]
                .iter()
                .enumerate()
                .map(|(t, col)| {
                    let x = &col[side][0];
                    if side == 1 && t % 2 == 1 {
                        -x
                    } else {
                        x.clone()
                    }
                })
                .collect();
            if !v[0].is_one() {
                return None;
            }
            for (t, pair) in v.windows(2).enumerate() {
                let f = features(a, j, t);
                matrix.push(
                    f.iter()
                        .map(|x| Q::from_integer(&pair[0] * x))
                        .chain(f.iter().map(|x| Q::from_integer(-&pair[1] * x)))
                        .collect(),
                );
            }
        }
    }
    let basis = algebra::rational_nullspace_basis(matrix, 8)?;
    let [v] = basis.as_slice() else { return None };
    if v[7].is_zero() {
        return None;
    }
    v.iter()
        .map(|x| {
            let q = x / &v[7];
            q.is_integer().then(|| q.to_integer())
        })
        .collect()
}
fn series(rule: &Rule, a: usize, j: usize, len: usize) -> Option<Vec<Z>> {
    let mut v = vec![Z::one()];
    for t in 0..len - 1 {
        let f = features(a, j, t);
        let value = |r: &[Z]| f.iter().zip(r).map(|(x, y)| x * y).sum::<Z>();
        let d = value(&rule[4..]);
        if d.is_zero() {
            return None;
        }
        let q = Q::new(&v[t] * value(&rule[..4]), d);
        if !q.is_integer() {
            return None;
        }
        v.push(q.to_integer());
    }
    Some(v)
}

fn binom(n: usize, k: usize) -> Z {
    (0..k).fold(Z::one(), |x, i| x * (n - i) / (i + 1))
}
fn predict(a: usize, rules: &[Rule; 2]) -> Option<Transition> {
    if !(1..=8).contains(&a) {
        return None;
    }
    let mut rows = vec![vec![[vec![], vec![]]; a]; a];
    for (j, row) in rows.iter_mut().enumerate() {
        let left = series(&rules[0], a, j, a - j)?;
        let right = series(&rules[1], a, j, a)?;
        for (t, entry) in row.iter_mut().enumerate() {
            for n in 1..=a {
                let x = Z::from(n);
                let y = Z::from(n - 1);
                let p = if t < j {
                    Z::zero()
                } else {
                    &left[t - j] * x.pow((a - 1 - t) as u32)
                };
                let q: Z = (t..a)
                    .map(|i| {
                        &right[i] * binom(i, t) * y.pow((i - t) as u32) * x.pow((a - 1 - i) as u32)
                    })
                    .sum();
                entry[0].push(p);
                entry[1].push(if t % 2 == 1 { -q } else { q });
            }
            for col in entry {
                for i in 1..a {
                    for k in (i..a).rev() {
                        col[k] = &col[k] - &col[k - 1];
                    }
                }
            }
        }
    }
    let law = Transition { rows };
    law.check(a)?;
    Some(law)
}
type Output = ([Rule; 2], Vec<Transition>);
pub fn attempt((parents, targets): (Vec<Transition>, Vec<usize>)) -> Option<Output> {
    if parents.len() > 8 || targets.len() > 8 {
        return None;
    }
    for p in &parents {
        let a = p.rows.len();
        if targets.contains(&a) {
            return None;
        }
        p.check(a)?;
    }
    let rules = [learn(&parents, 0)?, learn(&parents, 1)?];
    let result = targets
        .into_iter()
        .map(|a| predict(a, &rules))
        .collect::<Option<Vec<_>>>()?;
    Some((rules, result))
}

use crate::{
    engine::{Job, Run},
    evidence::{Attempt, Claim, Evidence, Record, Source},
    knowledge::Library,
};
use std::{collections::BTreeMap, sync::OnceLock};

#[derive(Default)]
pub(crate) struct Cache {
    data: BTreeMap<usize, (String, Transition)>,
    rules: OnceLock<Option<[Rule; 2]>>,
}
impl Cache {
    // Only called while building the immutable, replayed snapshot.
    pub(crate) fn add(&mut self, r: &Record) {
        if let (Claim::Moments(a), Evidence::Moments(p)) = (&r.source.claim, &r.evidence) {
            self.data
                .entry(*a)
                .or_insert_with(|| (r.id.clone(), p.clone()));
        }
    }
    fn sources(&self) -> Vec<String> {
        self.data.values().map(|(id, _)| id.clone()).collect()
    }
    pub(crate) fn solve(&self, a: usize, reuse: bool, attempt: &mut Attempt) -> Evidence {
        if reuse
            && attempt.budget > 0
            && !self.data.is_empty()
            && !self.data.contains_key(&a)
            && self.sources() == attempt.parents
        {
            attempt.states += 1;
            let rules = self.rules.get_or_init(|| {
                let parents: Vec<_> = self.data.values().map(|(_, p)| p.clone()).collect();
                Some([learn(&parents, 0)?, learn(&parents, 1)?])
            });
            if let Some(r) = rules
                && let Some(proof) = predict(a, r)
            {
                attempt.observations.push(format!("moment ratios {r:?}"));
                return Evidence::Moments(proof);
            }
            attempt
                .observations
                .push("no verified moment prediction".into());
        }
        if attempt.states < attempt.budget {
            attempt.states += 1;
            if let Some(p) = fit(a) {
                return Evidence::Moments(p);
            }
        }
        Evidence::Unknown("no moment certificate within limits".into())
    }
}

pub fn round(lib: Library, through: usize, reuse: bool) -> crate::Result<Run> {
    if !(1..=8).contains(&through) {
        return Err("invalid moment power".into());
    }
    let mut cache = Cache::default();
    for r in &lib.records {
        r.check(&r.source)?;
        cache.add(r);
    }
    let parents = if reuse { cache.sources() } else { Vec::new() };
    let queue = (1..=through)
        .filter(|a| !cache.data.contains_key(a))
        .map(|a| Job {
            source: Source {
                claim: Claim::Moments(a),
                parameters: Default::default(),
            },
            parents: parents.clone(),
            generator: "moment".into(),
        })
        .collect();
    let mut run = Run::new("moment-v1".into(), 0, queue);
    run.snapshot = lib.records;
    run.retrieve = reuse;
    run.max_states = 2;
    Ok(run)
}
