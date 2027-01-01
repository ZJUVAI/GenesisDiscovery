//! Count the kernel of homogeneous observation products by vertex support.
//! Check independent identities on the terms using all vertices.
use expr::{Monomial, Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
use num_traits::One;
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    n: usize,
    dimension: usize,
    degree: usize,
    #[serde(default)]
    laws: Option<Vec<String>>,
}
type Matrix = BTreeMap<Monomial, Poly>;
fn append(rows: &mut Matrix, mut x: Poly) -> Option<bool> {
    while let Some((pivot, c)) = x.terms().first_key_value() {
        if let Some(y) = rows.get(pivot) {
            x = x.sub(&y.scale(c), PolyLimits::default()).ok()?;
        } else {
            rows.insert(pivot.clone(), x.scale(&(Q::one() / c)));
            return Some(true);
        }
    }
    Some(false)
}
fn products(
    f: &[(usize, usize, Poly)],
    k: usize,
    mask: usize,
    p: &Poly,
    rows: &mut Matrix,
    count: &mut usize,
) -> Option<()> {
    if mask.count_ones() as usize > 2 * k {
        return Some(());
    }
    if k == 0 {
        *count += 1;
        append(rows, p.clone())?;
    } else {
        for (h, (i, j, q)) in f.iter().enumerate() {
            products(
                &f[h..],
                k - 1,
                mask & !(1 << i | 1 << j),
                &p.mul(q, PolyLimits::default()).ok()?,
                rows,
                count,
            )?;
        }
    }
    Some(())
}
fn check(t: Request) -> Option<(usize, usize)> {
    let n = t.n;
    if !(1..=8).contains(&n) || !(1..=4).contains(&t.dimension) || !(1..=4).contains(&t.degree) {
        return None;
    }
    let lim = PolyLimits::default();
    let mut rows = Matrix::new();
    let mut count = 0;
    if let Some(laws) = t.laws {
        let edges: Vec<_> = (0..n)
            .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
            .collect();
        if laws.is_empty() || laws.len() > 512 {
            return None;
        }
        for law in laws {
            let f = Poly::from_expr(&parse(&law).ok()?, lim).ok()?;
            let mut top = BTreeMap::new();
            for (m, c) in f.terms() {
                if m.degree() != t.degree as u32 {
                    return None;
                }
                let mut support = BTreeSet::new();
                for v in m.powers().keys() {
                    let h = v.strip_prefix('y')?.parse::<usize>().ok()?;
                    if v != &format!("y{h}") {
                        return None;
                    }
                    let &(i, j) = edges.get(h)?;
                    support.extend([i, j]);
                }
                if support.len() == n {
                    top.insert(m.clone(), c.clone());
                }
            }
            if !append(&mut rows, Poly::from_terms(top))? {
                return None;
            }
            count += 1;
        }
    } else {
        if t.degree * t.dimension * n > 60 {
            return None;
        }
        let mut features = vec![];
        for i in 0..n {
            for j in i..n {
                let mut p = Poly::zero();
                for a in 0..t.dimension {
                    let v = |k| Poly::var(format!("x{k}_{a}"));
                    p = p.add(&v(i).mul(&v(j), lim).ok()?, lim).ok()?;
                }
                features.push((i, j, p));
            }
        }
        products(
            &features,
            t.degree,
            (1 << n) - 1,
            &Poly::one(),
            &mut rows,
            &mut count,
        )?;
    }
    Some((count, rows.len()))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let result = if line.len() <= 1_000_000 {
            serde_json::from_str(&line).ok().and_then(check)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
