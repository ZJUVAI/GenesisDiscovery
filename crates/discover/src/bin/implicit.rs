//! Find polynomial equations between observations by sparse elimination.
use expr::{Monomial, Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
use num_traits::One;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Task {
    features: Vec<String>,
    degree: usize,
    #[serde(default)]
    reuse: Vec<String>,
    #[serde(default)]
    prune: bool,
}

fn divides(a: &Monomial, b: &Monomial) -> bool {
    a.powers()
        .iter()
        .all(|(v, k)| b.powers().get(v).is_some_and(|h| h >= k))
}
fn key(m: &Monomial) -> (u32, Vec<String>) {
    (
        m.degree(),
        m.powers()
            .iter()
            .flat_map(|(v, k)| std::iter::repeat_n(v.clone(), *k as usize))
            .collect(),
    )
}
fn solve(t: Task) -> Option<Value> {
    if !(2..=16).contains(&t.features.len()) || !(1..=8).contains(&t.degree) || t.reuse.len() > 256
    {
        return None;
    }
    let lim = PolyLimits {
        max_degree: 24,
        max_monomials: 8192,
    };
    let read = |x: &str| Poly::from_expr(&parse(x).ok()?, lim).ok();
    let mut sources = BTreeMap::new();
    for (i, f) in t.features.iter().enumerate() {
        let p = read(f)?;
        if p.degree() == 0
            || p.terms().keys().any(|m| {
                m.powers()
                    .keys()
                    .any(|v| v.starts_with('y') && v[1..].parse::<usize>().is_ok())
            })
        {
            return None;
        }
        sources.insert(format!("y{i}"), p);
    }
    let mut leads = vec![];
    let mut prior = vec![];
    let mut rejected = 0;
    for s in t.reuse {
        let a = read(&s)?;
        if a.degree() > t.degree as u32
            || a.num_terms() < 2
            || a.terms()
                .keys()
                .any(|m| m.powers().keys().any(|v| !sources.contains_key(v)))
        {
            rejected += 1;
            continue;
        }
        let image = a.to_expr().substitute(
            &sources
                .iter()
                .map(|(k, p)| (k.clone(), p.to_expr()))
                .collect(),
        );
        if a.is_zero() || !Poly::from_expr(&image, lim).ok()?.is_zero() {
            rejected += 1;
            continue;
        }
        leads.push(a.terms().keys().max_by_key(|m| key(m))?.clone());
        prior.push(s);
    }
    let mut rows: BTreeMap<Monomial, (Poly, Poly)> = BTreeMap::new();
    let mut frontier = BTreeSet::from([key(&Monomial::one())]);
    let mut laws = vec![];
    let mut reductions = 0;
    let mut expanded = 0;
    let mut skipped = 0;
    let mut products = BTreeMap::from([(vec![], Poly::one())]);
    while let Some((degree, word)) = frontier.pop_first() {
        if expanded + skipped >= 10000 || reductions > 500000 {
            return None;
        }
        let mut powers = BTreeMap::new();
        for f in &word {
            *powers.entry(f.clone()).or_default() += 1;
        }
        let m = Monomial::from_powers(powers);
        let redundant = leads.iter().any(|a| divides(a, &m));
        if redundant && t.prune {
            skipped += 1;
            continue;
        }
        let mut p = if let Some((last, prefix)) = word.split_last() {
            products.get(prefix)?.mul(&sources[last], lim).ok()?
        } else {
            Poly::one()
        };
        expanded += 1;
        if (degree as usize) < t.degree {
            products.insert(word.clone(), p.clone());
            for v in sources
                .keys()
                .filter(|v| word.last().is_none_or(|a| a <= *v))
            {
                let mut next = word.clone();
                next.push(v.clone());
                frontier.insert((degree + 1, next));
            }
        }
        let mut relation = Poly::from_terms(BTreeMap::from([(m.clone(), Q::one())]));
        loop {
            let Some((pivot, c)) = p.terms().last_key_value() else {
                if !redundant {
                    leads.push(m);
                    laws.push(relation.to_expr().to_string());
                }
                break;
            };
            if let Some((base, recipe)) = rows.get(pivot) {
                relation = relation.sub(&recipe.scale(c), lim).ok()?;
                p = p.sub(&base.scale(c), lim).ok()?;
                reductions += 1;
            } else {
                let inv = c.recip();
                rows.insert(pivot.clone(), (p.scale(&inv), relation.scale(&inv)));
                break;
            }
        }
    }
    Some(
        json!({"laws":laws,"prior":prior,"rejected":rejected,"rank":rows.len(),"expanded":expanded,"skipped":skipped,"reductions":reductions}),
    )
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let result = if line.len() <= 65536 {
            serde_json::from_str(&line).ok().and_then(solve)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
