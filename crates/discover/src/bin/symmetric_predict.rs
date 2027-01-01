//! Search multiplicative rules for partitions. At a singleton input
//! all power sums are one. Use this value to fix one unknown per degree.
mod symmetric;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use std::io::{self, BufRead};
use symmetric::{Term, parts};

type Law = Vec<(u32, Vec<Term>)>;
type Data = (Law, u32);
#[derive(serde::Serialize)]
struct Model {
    equal: bool,
    distinct: bool,
    degree: i32,
    factorial: i32,
    repeated: i32,
}

fn q(k: u32) -> Q {
    Q::from_integer(k.into())
}
fn fac(k: u32) -> Q {
    (2..=k).map(q).product()
}

impl Model {
    fn extend(&self, step: u32, end: u32) -> Option<Law> {
        let mut law = vec![];
        let mut atoms = BTreeMap::new();
        for n in (step..=end).step_by(step as usize) {
            let mut basis = vec![];
            parts(n, n, &mut vec![], &mut basis);
            let mut total = Q::zero();
            let mut row = vec![];
            for p in basis {
                if p.iter().any(|v| !v.is_multiple_of(step)) || (self.equal && p[0] != *p.last()?) {
                    continue;
                }
                let mut counts = BTreeMap::new();
                for &k in &p {
                    *counts.entry(k).or_insert(0u32) += 1;
                }
                let mut coeff = q(n).pow(self.degree) * fac(n).pow(self.factorial);
                for (&k, &count) in &counts {
                    coeff *=
                        fac(k).pow(-self.factorial * count as i32) * fac(count).pow(self.repeated);
                    if k < n {
                        let atom: &Q = atoms.get(&k)?;
                        coeff *= atom.pow(if self.distinct { 1 } else { count as i32 });
                    }
                }
                if p.len() == 1 {
                    let value = Q::one() - &total;
                    atoms.insert(n, &value / coeff);
                    coeff = value;
                }
                total += &coeff;
                if !coeff.is_zero() {
                    row.push((
                        p,
                        coeff.numer().try_into().ok()?,
                        coeff.denom().try_into().ok()?,
                    ));
                }
            }
            if !total.is_one() {
                return None;
            }
            law.push((n, row));
        }
        Some(law)
    }
}

fn predict((train, end): Data) -> Vec<(Model, Law)> {
    let mut hits = vec![];
    if !(2..=12).contains(&end) || train.len() < 2 {
        return hits;
    }
    let step = train[1].0.saturating_sub(train[0].0);
    if !(1..=2).contains(&step) || train.iter().any(|(n, _)| *n == 0 || *n >= end) {
        return hits;
    }
    let last = train.iter().map(|v| v.0).max().unwrap_or_default();
    for equal in [false, true] {
        for distinct in [false, true] {
            for degree in [0, 1, -1] {
                for factorial in [0, 1, -1] {
                    for repeated in [0, 1, -1] {
                        let model = Model {
                            equal,
                            distinct,
                            degree,
                            factorial,
                            repeated,
                        };
                        if let Some(rows) = model.extend(step, last)
                            && train.iter().all(|v| rows.contains(v))
                            && let Some(mut all) = model.extend(step, end)
                        {
                            all.retain(|(n, _)| *n > last);
                            hits.push((model, all));
                        }
                    }
                }
            }
        }
    }
    hits
}

type Reading = (u32, u32, i64);

fn evaluate(law: &Law, n: u32, count: u32) -> Option<Q> {
    let (_, terms) = law.iter().find(|v| v.0 == n)?;
    Some(
        terms
            .iter()
            .map(|(p, a, b)| Q::new((*a).into(), (*b).into()) * q(count).pow(p.len() as i32))
            .sum(),
    )
}

// Pick the smallest equal-weight experiment among those with the
// smallest worst remaining group. The checker is outside this process.
fn ask(hits: &[(Model, Law)]) -> Option<(u32, u32)> {
    let mut best = None;
    for (n, _) in &hits.first()?.1 {
        for count in 2..=4 {
            let mut groups = BTreeMap::new();
            for (_, v) in hits {
                *groups.entry(evaluate(v, *n, count)?).or_insert(0usize) += 1;
            }
            let score = (*groups.values().max()?, *n, count);
            if groups.len() > 1 && best.is_none_or(|v| score < v) {
                best = Some(score);
            }
        }
    }
    best.map(|(_, n, c)| (n, c))
}

fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let (input, readings): (Data, Vec<Reading>) = serde_json::from_str(&line?)?;
        let mut hits = predict(input);
        for (n, c, value) in readings {
            if !(2..=4).contains(&c) {
                return Err("outside probe range".into());
            }
            hits.retain(|(_, v)| evaluate(v, n, c) == Some(Q::from_integer(value.into())));
        }
        println!("{}", serde_json::to_string(&(ask(&hits), hits))?);
    }
    Ok(())
}
