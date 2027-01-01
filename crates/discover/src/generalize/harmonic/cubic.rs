//! Search for homogeneous harmonic corrections by finite field sampling.
//! Only exact symbolic replay can accept a recovered rational vector.
pub mod generator;
pub mod shift;
pub mod transfer;
use super::{Proof, Q, Sum, q};
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use verify::harmonic::cubic::{Term, Witness};

const P: i64 = 1_000_003;
fn md(n: i64) -> i64 {
    n.rem_euclid(P)
}
fn pow(mut n: i64, mut k: i64) -> i64 {
    let mut v = 1;
    while k > 0 {
        if k % 2 == 1 {
            v = md(v * n);
        }
        n = md(n * n);
        k /= 2;
    }
    v
}
fn inv(n: i64) -> i64 {
    pow(n, P - 2)
}
fn harmonic(n: i64, p: i64) -> i64 {
    md((1..=n).map(|i| pow(inv(i), p)).sum())
}

fn basis_for(order: u8) -> Vec<Term> {
    transfer::basis(order, &[[order; 4]; 3])
}
fn basis() -> Vec<Term> {
    basis_for(3)
}

fn evaluate(terms: &[Term], m: i64, k: i64) -> (Vec<i64>, Vec<i64>) {
    let u = 2 * m + k;
    let v = m + k;
    let h: [i64; 12] =
        std::array::from_fn(|a| harmonic([m - 1, k, u - 1, v - 1][a / 3], (a % 3 + 1) as i64));
    let r = md((m + u) * inv(2 * u));
    let rate = md(v * inv(u));
    let iv = inv(v);
    terms
        .iter()
        .map(|term| {
            let mut d = 3;
            let mut value = 1;
            for &a in &term.atoms {
                d -= i64::from(a % 3 + 1);
                value = md(value * h[a as usize]);
            }
            value = md(value * pow(iv, d));
            if term.pole == 0 {
                (value, md(value * r))
            } else {
                (0, md(value * pow(rate, term.pole.into())))
            }
        })
        .unzip()
}

// Extra columns are the path split, the three weights and the zeta multiple.
fn matrix(terms: &[Term], split: bool) -> Vec<Vec<i64>> {
    let mut mat = vec![];
    for m in 1..=13 {
        for k in 0..13 {
            let u = 2 * m + k;
            let v = m + k;
            let down = md(m * m * v * inv(u * (u + 1) * (v + 1)));
            let across = md(-(k + 1) * v * inv(u * (v + 1)));
            let (y, z) = evaluate(terms, m, k);
            let next = evaluate(terms, m + 1, k).0;
            let other = evaluate(terms, m, k + 1).1;
            let mut row: Vec<_> = (0..terms.len())
                .map(|i| md(down * next[i] - y[i] - across * other[i] + z[i]))
                .collect();
            row.extend([0; 5]);
            mat.push(row);
        }
    }
    for m in 1..=18 {
        let t = inv(m);
        let t2 = md(t * t);
        let t3 = md(t * t2);
        let mut right = evaluate(terms, m, 0).1;
        for x in &mut right {
            *x = md(2 * *x);
        }
        right.extend([
            0,
            md(-t3),
            md(-harmonic(m, 1) * t2),
            md(-harmonic(2 * m, 1) * t2),
            0,
        ]);
        mat.push(right);
        let mut left = evaluate(terms, 1, m - 1).0;
        let h = harmonic(m - 1, 1);
        let h2 = harmonic(m - 1, 2);
        let h3 = harmonic(m - 1, 3);
        let e2 = md(md(h * h - h2) * inv(2));
        let e3 = md(md(md(h * h) * h - 3 * h * h2 + 2 * h3) * inv(6));
        left.extend([
            md(h * t2 - e2 * t + 2 * e3 + t3 * inv(15)),
            0,
            0,
            0,
            md(-16 * t3 * inv(15)),
        ]);
        mat.push(left);
    }
    if !split {
        let mut row = vec![0; terms.len() + 5];
        row[terms.len()] = 1;
        mat.push(row);
    }
    mat
}

fn eliminate(mut mat: Vec<Vec<i64>>, width: usize) -> (Vec<Vec<i64>>, Vec<usize>) {
    let mut pivots = vec![];
    for j in 0..width {
        let i = pivots.len();
        let Some(pivot) = (i..mat.len()).find(|&r| mat[r][j] != 0) else {
            continue;
        };
        mat.swap(i, pivot);
        let scale = inv(mat[i][j]);
        for a in &mut mat[i][j..] {
            *a = md(*a * scale);
        }
        let top = mat[i][j..].to_vec();
        for (index, row) in mat.iter_mut().enumerate() {
            let factor = row[j];
            if index == i || factor == 0 {
                continue;
            }
            for (x, y) in row[j..].iter_mut().zip(&top) {
                *x = md(*x - factor * y);
            }
        }
        pivots.push(j);
    }
    (mat, pivots)
}

fn lift(v: i64) -> Option<(i64, i64)> {
    for d in 1..=700 {
        let n = md(v * d + P / 2) - P / 2;
        if n.abs() <= 700 {
            return Some((n, d));
        }
    }
    None
}

fn witness(terms: &[Term], values: &[i64]) -> Option<Proof> {
    let coeffs = values
        .iter()
        .map(|&v| lift(v))
        .collect::<Option<Vec<_>>>()?;
    let mut den = 1i64;
    for &(_, d) in &coeffs {
        den = den.lcm(&d);
        if den > i64::from(i32::MAX) {
            return None;
        }
    }
    let mut out = vec![];
    for (mut term, &(n, d)) in terms.iter().cloned().zip(&coeffs) {
        if n != 0 {
            term.coefficient = (n * (den / d)).try_into().ok()?;
            out.push(term);
        }
    }
    let (n, d) = coeffs[terms.len()];
    Some(Proof::Cubic(Witness {
        denominator: den as i32,
        terms: out,
        split: (n * (den / d)).try_into().ok()?,
    }))
}

fn residue(x: &Q) -> Option<i64> {
    let d = md(x.denom().to_i64()?);
    if d == 0 {
        return None;
    }
    Some(md(md(x.numer().to_i64()?) * inv(d)))
}

pub fn search(s: &Sum, split: bool) -> Option<Proof> {
    if !s.inverse
        || s.z != q(1) / q(4)
        || s.target != "zeta5"
        || s.power != 4
        || !s.weights[3].is_zero()
    {
        return None;
    }
    let terms = basis();
    let mut mat = matrix(&terms, split);
    let target = [
        residue(&s.weights[0])?,
        residue(&s.weights[1])?,
        residue(&s.weights[2])?,
        residue(&s.multiple)?,
    ];
    let w = terms.len() + 1;
    for row in &mut mat {
        let b = md(-row[w..].iter().zip(target).map(|(a, b)| a * b).sum::<i64>());
        row.truncate(w);
        row.push(b);
    }
    let (rows, pivots) = eliminate(mat, w);
    if rows[pivots.len()..].iter().any(|r| r[w] != 0) {
        return None;
    }
    let mut vector = vec![0; w];
    for (i, j) in pivots.into_iter().enumerate() {
        vector[j] = rows[i][w];
    }
    let proof = witness(&terms, &vector)?;
    proof.check(s)?;
    Some(proof)
}

pub fn reverse(split: bool) -> Option<Vec<(Sum, Proof)>> {
    let terms = basis();
    let w = terms.len() + 5;
    let (rows, pivots) = eliminate(matrix(&terms, split), w);
    let mut hits = vec![];
    for j in w - 4..w {
        if pivots.contains(&j) {
            continue;
        }
        let mut vector = vec![0; w];
        vector[j] = 1;
        for (i, &p) in pivots.iter().enumerate() {
            vector[p] = md(-rows[i][j]);
        }
        let [a, b, c, multiple]: [Q; 4] = vector[w - 4..]
            .iter()
            .map(|&x| {
                let (n, d) = lift(x)?;
                Some(q(n) / q(d))
            })
            .collect::<Option<Vec<_>>>()?
            .try_into()
            .ok()?;
        if multiple.is_zero() {
            continue;
        }
        let s = Sum {
            inverse: true,
            inverse_square: false,
            z: q(1) / q(4),
            power: 4,
            weights: [a, b, c, q(0)],
            target: "zeta5".into(),
            multiple,
        };
        let proof = witness(&terms, &vector[..w - 4])?;
        proof.check(&s)?;
        hits.push((s, proof));
    }
    Some(hits)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn split_and_symbolic_replay() -> crate::Result<()> {
        let g = Sum {
            inverse: true,
            inverse_square: false,
            z: q(1) / q(4),
            power: 4,
            weights: [q(2), -q(1), q(1), q(0)],
            target: "zeta5".into(),
            multiple: q(11) / q(9),
        };
        assert!(search(&g, false).is_none());
        let p = search(&g, true).ok_or("fit")?;
        let Proof::Cubic(w) = p else {
            return Err("wrong type".into());
        };
        for i in 0..4 {
            let mut bad = w.clone();
            match i {
                0 => bad.split += 1,
                1 => bad.denominator = 0,
                2 => bad.terms[0].pole = 255,
                _ => bad.terms[0].atoms = vec![255],
            }
            assert!(Proof::Cubic(bad).check(&g).is_none());
        }
        // H_n H_k is zero on both axes. Only the interior can reject it.
        let mut bad = w.clone();
        bad.terms.push(Term {
            atoms: vec![0, 3],
            pole: 0,
            coefficient: 1,
        });
        assert!(Proof::Cubic(bad).check(&g).is_none());
        let mut other = g.clone();
        other.weights[0] += q(1);
        assert!(Proof::Cubic(w).check(&other).is_none());
        Ok(())
    }
}
