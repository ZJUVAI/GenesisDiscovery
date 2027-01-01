//! Align a product's factors to keep a rank defect, then perturb one entry.
use expr::Poly;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::collections::BTreeMap;
use verify::{
    delay::Delay,
    observation_tree::{System, Tree, limits},
};

type Matrix = Vec<Vec<Poly>>;

fn factor(s: &System) -> Option<Matrix> {
    if s.transition.len() != 4 || s.parameters.iter().any(|x| x == "h") {
        return None;
    }
    let m: Matrix = s
        .transition
        .iter()
        .map(|row| {
            row.iter()
                .map(|x| Poly::from_expr(&expr::parse(x).ok()?, limits()).ok())
                .collect()
        })
        .collect::<Option<_>>()?;
    let blocks: Vec<Matrix> = (0..4)
        .map(|k| {
            (0..2)
                .map(|i| {
                    (0..2)
                        .map(|j| m[2 * (k / 2) + i][2 * (k % 2) + j].clone())
                        .collect()
                })
                .collect()
        })
        .collect();
    for b in &blocks {
        if b.iter()
            .flatten()
            .any(|p| p.to_expr().free_vars().contains("n"))
        {
            continue;
        }
        let Some(index) = b.iter().flatten().position(|p| p == &Poly::one()) else {
            continue;
        };
        if blocks.iter().all(|a| {
            let q = &a[index / 2][index % 2];
            a.iter()
                .flatten()
                .zip(b.iter().flatten())
                .all(|(p, t)| q.mul(t, limits()).ok().as_ref() == Some(p))
        }) {
            return Some(b.clone());
        }
    }
    None
}

fn tensor(a: &Matrix, b: &Matrix) -> Option<Matrix> {
    (0..4)
        .map(|i| {
            (0..4)
                .map(|j| a[i / 2][j / 2].mul(&b[i % 2][j % 2], limits()).ok())
                .collect()
        })
        .collect()
}

pub(super) fn hidden(m: &Matrix) -> Option<Vec<Q>> {
    let mut row = vec![Poly::one(), Poly::zero(), Poly::zero(), Poly::zero()];
    let mut constraints = vec![];
    for _ in 0..3 {
        let mut coeff = BTreeMap::new();
        for (j, p) in row.iter().enumerate() {
            for (term, c) in p.terms() {
                coeff
                    .entry(term.clone())
                    .or_insert_with(|| vec![Q::zero(); 4])[j] = c.clone();
            }
        }
        constraints.extend(coeff.into_values());
        let mut next = vec![Poly::zero(); 4];
        for (a, b) in row.iter().zip(m) {
            for (p, t) in next.iter_mut().zip(b) {
                *p = p.add(&t.mul(a, limits()).ok()?, limits()).ok()?;
            }
        }
        row = next;
    }
    let mut basis = algebra::rational_nullspace_basis(constraints, 4)?;
    if basis.len() != 1 {
        return None;
    }
    basis.pop()
}

pub fn search(s: &System, t: &Tree) -> Option<Vec<(System, Delay)>> {
    t.check(s)?;
    if t.branches.len() < 2 {
        return None;
    }
    let b = factor(s)?;
    let base = tensor(&b, &b)?;
    let v = hidden(&base)?;
    let j = v.iter().position(|q| !q.is_zero())?;
    let lambda = base[j].iter().zip(&v).try_fold(Poly::zero(), |p, (a, c)| {
        p.add(&a.scale(&(c / &v[j])), limits()).ok()
    })?;
    let mut out = vec![];
    // Swapping factors permutes columns 1 and 2 and preserves the output.
    'entry: for i in 0..4 {
        // If a single entry fails, perturb the row along a row of B.
        for repair in std::iter::once(None).chain(b.iter().map(Some)) {
            let mut a = b.clone();
            if let Some(row) = repair {
                if row[i % 2].is_zero() {
                    continue;
                }
                for (value, q) in a[i / 2].iter_mut().zip(row) {
                    *value = value
                        .add(&q.mul(&Poly::var("h"), limits()).ok()?, limits())
                        .ok()?;
                }
            } else {
                a[i / 2][i % 2] = a[i / 2][i % 2].add(&Poly::var("h"), limits()).ok()?;
            }
            let m = tensor(&a, &b)?;
            let parameters: Vec<_> = s
                .parameters
                .iter()
                .filter(|x| {
                    b.iter()
                        .flatten()
                        .any(|p| p.to_expr().free_vars().contains(*x))
                })
                .cloned()
                .chain(["h".into()])
                .collect();
            let goal = System {
                nonzero: s
                    .nonzero
                    .iter()
                    .filter(|x| parameters.contains(x))
                    .cloned()
                    .collect(),
                parameters,
                transition: m
                    .iter()
                    .map(|row| row.iter().map(|p| p.to_expr().to_string()).collect())
                    .collect(),
            };
            for lag in 1..=2 {
                let proof = Delay {
                    direction: v.iter().map(ToString::to_string).collect(),
                    omitted: j,
                    multiplier: lambda.to_expr().to_string(),
                    lag,
                };
                if proof.check(&goal).is_some() {
                    if !out
                        .iter()
                        .any(|(prev, _): &(System, Delay)| prev.transition == goal.transition)
                    {
                        out.push((goal, proof));
                    }
                    continue 'entry;
                }
            }
        }
    }
    Some(out)
}
