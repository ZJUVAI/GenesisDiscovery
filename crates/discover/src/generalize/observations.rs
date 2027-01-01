//! Recover a prefix length and locate losses of rank under specialization.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::{observations::Profile, state_law::Pencil};

type Rows = Vec<Vec<Q>>;
fn forward(s: &Pencil, x: i64, k: usize) -> Option<Rows> {
    let m = s.specialize(x)?;
    let mut t: Rows = (0..m.len())
        .map(|i| {
            (0..m.len())
                .map(|j| Q::from_integer(Z::from(i == j)))
                .collect()
        })
        .collect();
    let mut a = vec![];
    for n in 0..k {
        a.push(t[0].clone());
        t = m
            .iter()
            .map(|row| {
                (0..m.len())
                    .map(|col| {
                        row.iter()
                            .zip(&t)
                            .map(|([a, b], r)| &r[col] * Z::from(a + b * n as i64))
                            .sum()
                    })
                    .collect()
            })
            .collect();
    }
    a.extend(t);
    Some(a)
}
fn count(s: &Pencil, x: i64) -> Option<usize> {
    for k in 1..=8 {
        let a = forward(s, x, k)?;
        if algebra::rank(a[..k].to_vec())? == algebra::rank(a)? {
            return Some(k);
        }
    }
    None
}
fn basis(rows: Rows) -> Option<Vec<usize>> {
    let mut selected = vec![];
    let mut indices = vec![];
    for (i, row) in rows.into_iter().enumerate() {
        selected.push(row);
        if algebra::rank(selected.clone())? == selected.len() {
            indices.push(i);
        } else {
            selected.pop();
        }
    }
    Some(indices)
}
fn determinant(mut a: Rows) -> Option<Z> {
    let mut value = Q::one();
    for i in 0..a.len() {
        let Some(j) = (i..a.len()).find(|&j| !a[j][i].is_zero()) else {
            return Some(Z::zero());
        };
        if j != i {
            value = -value;
            a.swap(i, j);
        }
        value *= &a[i][i];
        for j in i + 1..a.len() {
            let q = &a[j][i] / &a[i][i];
            for col in i + 1..a.len() {
                let d = &q * &a[i][col];
                a[j][col] -= d;
            }
        }
    }
    value.is_integer().then(|| value.to_integer())
}

pub fn profile(s: &Pencil) -> Option<Profile> {
    let k = count(s, 53)?;
    let a = forward(s, 53, k)?;
    let rows = basis(a[..k].to_vec())?;
    let columns = basis(
        (0..s.constant.len())
            .map(|j| rows.iter().map(|&i| a[i][j].clone()).collect())
            .collect(),
    )?;
    let at = |x| {
        let b = forward(s, x, k)?;
        determinant(
            rows.iter()
                .map(|&i| columns.iter().map(|&j| b[i][j].clone()).collect())
                .collect(),
        )
    };
    // Recover the pivot by integer interpolation. Only completely
    // factored pivots have a finite exception list in this search.
    let mut values = (0..=k * rows.len())
        .map(|x| at(x as i64))
        .collect::<Option<Vec<_>>>()?;
    let mut poly = vec![Z::zero(); values.len()];
    let mut term = vec![Z::one()];
    let mut fact = Z::one();
    for i in 0..values.len() {
        let c = &values[0] / &fact;
        for (u, v) in poly.iter_mut().zip(&term) {
            *u += v * &c;
        }
        for j in 1..values.len() - i {
            values[j - 1] = &values[j] - &values[j - 1];
        }
        term.push(Z::zero());
        for j in (1..term.len()).rev() {
            term[j] = &term[j - 1] - &term[j] * i;
        }
        term[0] *= -(i as i64);
        fact *= i + 1;
    }
    while poly.last().is_some_and(Zero::is_zero) {
        poly.pop();
    }
    let scale = poly.last()?.clone();
    let mut roots = vec![];
    let mut exceptions = std::collections::BTreeMap::new();
    for x in -64..=64 {
        while poly.len() > 1 {
            let mut q = poly.clone();
            for j in (1..q.len()).rev() {
                let v = &q[j] * x;
                q[j - 1] += v;
            }
            if !q[0].is_zero() {
                break;
            }
            poly = q[1..].to_vec();
            roots.push(x);
            exceptions.insert(x, count(s, x)?);
        }
    }
    if poly.len() != 1 {
        return None;
    }
    let w = Profile {
        count: k,
        rows,
        columns,
        scale,
        roots,
        exceptions,
    };
    w.check(s).map(|()| w)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recover_an_exception_at_an_unseen_integer() {
        let system = Pencil {
            constant: vec![vec![[1, 0], [-7, 1]], vec![[0, 0], [1, 0]]],
            linear: vec![vec![[0, 0], [1, 0]], vec![[0, 0], [0, 0]]],
        };
        let Some(w) = profile(&system) else {
            panic!("expected a profile")
        };
        assert_eq!(w.count, 2);
        assert_eq!(w.exceptions.get(&7), Some(&3));
        assert!(w.check(&system).is_some());
    }
}
