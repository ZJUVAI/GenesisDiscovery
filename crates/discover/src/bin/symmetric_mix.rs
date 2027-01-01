//! Fit short linear combinations of checked families and single
//! partition terms. Keep every minimal fit up to three components.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

type Part = Vec<usize>;
type Term = (Part, i64, i64);
type Law = Vec<(usize, Vec<Term>)>;
type Column = BTreeMap<Part, Q>;
type Model = Vec<(usize, i64, i64)>;
type Reply = Vec<(Model, Law)>;

fn read(law: Law) -> Option<Column> {
    let mut out = Column::new();
    for (n, terms) in law {
        if !(2..=12).contains(&n) || terms.len() > 77 {
            return None;
        }
        for (p, a, b) in terms {
            if b <= 0
                || a == 0
                || p.len() > n
                || p.iter().any(|&k| k == 0 || k > n)
                || p.iter().sum::<usize>() != n
                || out.insert(p, Q::new(a.into(), b.into())).is_some()
            {
                return None;
            }
        }
    }
    Some(out)
}

fn solve(
    columns: &[Column],
    target: &Column,
    indices: &[usize],
    rows: &[Part],
) -> Option<(Model, Law)> {
    let matrix = rows
        .iter()
        .map(|p| {
            let mut row = indices
                .iter()
                .map(|&i| columns[i].get(p).cloned().unwrap_or_default())
                .collect::<Vec<_>>();
            row.push(-target.get(p).cloned().unwrap_or_default());
            row
        })
        .collect();
    let kernel = algebra::rational_nullspace_basis(matrix, indices.len() + 1)?;
    let [v] = kernel.as_slice() else {
        return None;
    };
    if !v.last()?.is_one() || v.iter().any(Zero::is_zero) {
        return None;
    }
    let mut mix = Column::new();
    let mut model = vec![];
    for (&i, c) in indices.iter().zip(v) {
        model.push((i, c.numer().try_into().ok()?, c.denom().try_into().ok()?));
        for (p, y) in &columns[i] {
            *mix.entry(p.clone()).or_default() += c * y;
        }
    }
    let mut out = Law::new();
    for n in 2..=12 {
        let mut terms = vec![];
        for (p, c) in &mix {
            if p.iter().sum::<usize>() == n && !c.is_zero() {
                terms.push((
                    p.clone(),
                    c.numer().try_into().ok()?,
                    c.denom().try_into().ok()?,
                ));
            }
        }
        out.push((n, terms));
    }
    Some((model, out))
}

fn fit((train, parents, split): (Law, Vec<Law>, bool)) -> Option<Reply> {
    if parents.len() > 4 {
        return None;
    }
    let degrees = train.iter().map(|r| r.0).collect::<BTreeSet<_>>();
    let target = read(train)?;
    let mut columns = vec![];
    for law in parents {
        let v = read(law)?;
        let mut signed = v.clone();
        for (p, c) in &mut signed {
            if (p.iter().sum::<usize>() - p.len()) % 2 == 1 {
                *c = -c.clone();
            }
        }
        columns.extend([v, signed]);
    }
    // Tile as many places as possible with equal blocks. Keep zero
    // or one complete block as singletons, plus the remainder.
    for d in 1..=4 {
        for mode in 0..=usize::from(d > 1) * (1 + 2 * usize::from(split)) {
            let mut col = Column::new();
            for n in 2usize..=12 {
                let reserve = usize::from(match mode {
                    0 => false,
                    1 => true,
                    2 => n.is_multiple_of(d),
                    _ => !n.is_multiple_of(d),
                });
                let count = (n / d).saturating_sub(reserve);
                let mut p = vec![d; count];
                p.resize(count + n - d * count, 1);
                col.insert(p, Q::one());
            }
            columns.push(col);
        }
    }
    let rows = columns
        .iter()
        .chain([&target])
        .flat_map(|col| col.keys())
        .filter(|p| degrees.contains(&p.iter().sum::<usize>()))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    let mut hits = vec![];
    for size in 1..=3 {
        for mask in 1usize..1 << columns.len() {
            if mask.count_ones() != size {
                continue;
            }
            let indices = (0..columns.len())
                .filter(|i| mask & (1 << i) != 0)
                .collect::<Vec<_>>();
            if let Some(answer) = solve(&columns, &target, &indices, &rows) {
                hits.push(answer);
            }
        }
        if !hits.is_empty() {
            break;
        }
    }
    Some(hits)
}
fn evaluate(law: &Law, n: usize, count: usize) -> Option<Q> {
    let (_, terms) = law.iter().find(|v| v.0 == n)?;
    Some(
        terms
            .iter()
            .map(|(p, a, b)| {
                Q::new((*a).into(), (*b).into()) * Q::from_integer(count.pow(p.len() as u32).into())
            })
            .sum(),
    )
}

fn ask(hits: &Reply, cutoff: usize) -> Option<(usize, usize)> {
    let mut best = None;
    for n in cutoff + 1..=12 {
        for count in 2..=4 {
            let mut groups = BTreeMap::new();
            for (_, v) in hits {
                *groups.entry(evaluate(v, n, count)?).or_insert(0usize) += 1;
            }
            let score = (*groups.values().max()?, n, count);
            if groups.len() > 1 && best.is_none_or(|v| score < v) {
                best = Some(score);
            }
        }
    }
    best.map(|(_, n, c)| (n, c))
}

type Job = (Law, Vec<Law>, bool, Vec<(usize, usize, i64)>);
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let (train, parents, split, readings): Job = serde_json::from_str(&line?)?;
        let cutoff = train.iter().map(|v| v.0).max().ok_or("no training")?;
        let mut hits = fit((train, parents, split)).ok_or("bad data")?;
        for (n, c, v) in readings {
            if !(2..=4).contains(&c) {
                return Err("bad count".into());
            }
            hits.retain(|(_, law)| evaluate(law, n, c) == Some(Q::from_integer(v.into())));
        }
        println!("{}", serde_json::to_string(&(ask(&hits, cutoff), hits))?);
    }
    Ok(())
}
