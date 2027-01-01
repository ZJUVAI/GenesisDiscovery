//! Recover a homogeneous symmetric polynomial from partition values.
//! Expand the falling factorial interpolation basis by merging indices.
mod symmetric;
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::collections::BTreeMap;
use std::io::{self, BufRead};
use symmetric::{Term, parts};

type Part = Vec<u32>;
type Expansion = BTreeMap<Part, i128>;
type Cache = BTreeMap<Part, Expansion>;

fn fact(n: u32) -> i128 {
    (2..=n).map(i128::from).product()
}

fn add(out: &mut Expansion, key: Part, a: i128) -> Option<()> {
    let entry = out.entry(key).or_default();
    *entry = entry.checked_add(a)?;
    Some(())
}

fn stirling(k: u32) -> Vec<i128> {
    let mut row = vec![1];
    for r in 0..k {
        row.push(0);
        for i in (1..row.len()).rev() {
            row[i] = row[i - 1] - i128::from(r) * row[i];
        }
        row[0] = 0;
    }
    row
}

// Sum the product of falling factorials over injections of labelled
// parts into coordinates. Subtract all collisions of the first part
// with one of the other, already distinct, coordinates.
fn expand(v: &[u32], cache: &mut Cache) -> Option<()> {
    if cache.contains_key(v) {
        return Some(());
    }
    let mut out = Expansion::new();
    if let Some((&k, rest)) = v.split_first() {
        expand(rest, cache)?;
        let row = stirling(k);
        for (part, c) in cache.get(rest)? {
            for (j, &a) in row.iter().enumerate().skip(1) {
                let mut next = part.clone();
                next.push(j as u32);
                next.sort_unstable_by(|a, b| b.cmp(a));
                add(&mut out, next, a.checked_mul(*c)?)?;
            }
        }
        for (i, &j) in rest.iter().enumerate() {
            for overlap in 0..=j.min(k) {
                let ways =
                    fact(k) * fact(j) / (fact(overlap) * fact(k - overlap) * fact(j - overlap));
                let mut merged = rest.to_vec();
                merged[i] = k + j - overlap;
                merged.sort_unstable_by(|a, b| b.cmp(a));
                expand(&merged, cache)?;
                for (term, c) in cache.get(&merged)? {
                    add(&mut out, term.clone(), c.checked_mul(-ways)?)?;
                }
            }
        }
    } else {
        out.insert(vec![], 1);
    }
    out.retain(|_, v| *v != 0);
    cache.insert(v.to_vec(), out);
    Some(())
}

fn fit(n: u32, data: Vec<(Part, i64)>, cache: &mut Cache) -> Option<Vec<Term>> {
    if !(1..=12).contains(&n) || data.len() > 77 {
        return None;
    }
    let mut basis = vec![];
    parts(n, n, &mut vec![], &mut basis);
    if data.len() != basis.len() {
        return None;
    }
    let values = data.into_iter().collect::<BTreeMap<_, _>>();
    let mut polynomial = BTreeMap::<Part, Z>::new();
    for p in &basis {
        let mut count = [0; 13];
        let mut scale = fact(n);
        for &k in p {
            count[k as usize] += 1;
            scale /= fact(k) * count[k as usize];
        }
        let weight = Z::from(scale) * *values.get(p)?;
        if weight.is_zero() {
            continue;
        }
        expand(p, cache)?;
        for (q, c) in cache.get(p)? {
            *polynomial.entry(q.clone()).or_default() += &weight * *c;
        }
    }
    let mut homogeneous = BTreeMap::<Part, Z>::new();
    for (mut p, c) in polynomial {
        let degree = p.iter().sum::<u32>();
        p.resize(p.len() + (n - degree) as usize, 1);
        *homogeneous.entry(p).or_default() += c * Z::from(n).pow(degree);
    }
    let den = Z::from(fact(n)) * Z::from(n).pow(n);
    let mut out = vec![];
    for p in basis {
        let c = Q::new(homogeneous.remove(&p).unwrap_or_default(), den.clone());
        if !c.is_zero() {
            out.push((p, c.numer().try_into().ok()?, c.denom().try_into().ok()?));
        }
    }
    Some(out)
}

fn main() -> discover::Result<()> {
    let mut cache = Cache::new();
    for line in io::stdin().lock().lines() {
        let (n, data) = serde_json::from_str(&line?)?;
        println!("{}", serde_json::to_string(&fit(n, data, &mut cache))?);
    }
    Ok(())
}

#[test]
fn exact_and_missing() {
    let mut cache = Cache::new();
    let v = vec![(vec![2], 4), (vec![1, 1], 2)];
    assert_eq!(fit(2, v, &mut cache), Some(vec![(vec![2], 1, 1)]));
    assert!(fit(2, vec![(vec![2], 4); 2], &mut cache).is_none());
}
