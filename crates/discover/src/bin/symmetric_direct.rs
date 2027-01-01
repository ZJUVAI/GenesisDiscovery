//! Solve full square sample designs by fraction-free elimination.
mod symmetric;
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::io::{self, BufRead};
use symmetric::{Term, parts};

fn solve(mut matrix: Vec<Vec<Z>>) -> Option<Vec<Q>> {
    let n = matrix.len();
    if matrix.iter().any(|r| r.len() != n + 1) {
        return None;
    }
    let mut prev = Z::one();
    for i in 0..n {
        let k = (i..n).find(|&k| !matrix[k][i].is_zero())?;
        matrix.swap(i, k);
        let (head, tail) = matrix.split_at_mut(i + 1);
        let pivot = &head[i];
        for r in tail {
            for j in i + 1..=n {
                let v = &r[j] * &pivot[i] - &r[i] * &pivot[j];
                let (a, b) = v.div_rem(&prev);
                if !b.is_zero() {
                    return None;
                }
                r[j] = a;
            }
            r[i] = Z::zero();
        }
        prev = pivot[i].clone();
    }
    let mut out = vec![Q::zero(); n];
    for i in (0..n).rev() {
        let row = &matrix[i];
        let mut v = Q::from_integer(row[n].clone());
        for j in i + 1..n {
            v -= &out[j] * &row[j];
        }
        out[i] = v / &row[i];
    }
    Some(out)
}

fn fit(n: u32, data: Vec<(Vec<u32>, i64)>) -> Option<Vec<Term>> {
    if !(1..=12).contains(&n) {
        return None;
    }
    let mut basis = vec![];
    parts(n, n, &mut vec![], &mut basis);
    if data.len() != basis.len() {
        return None;
    }
    let mut matrix = vec![];
    for (x, y) in data {
        if x.len() > 12 || x.iter().any(|&a| a > 12) {
            return None;
        }
        let powers = (0..=n)
            .map(|d| x.iter().map(|&a| i128::from(a).pow(d)).sum::<i128>())
            .collect::<Vec<_>>();
        let mut row = basis
            .iter()
            .map(|p| Z::from(p.iter().map(|&d| powers[d as usize]).product::<i128>()))
            .collect::<Vec<_>>();
        row.push(y.into());
        matrix.push(row);
    }
    let mut terms = vec![];
    for (p, c) in basis.into_iter().zip(solve(matrix)?) {
        if !c.is_zero() {
            terms.push((p, c.numer().try_into().ok()?, c.denom().try_into().ok()?));
        }
    }
    Some(terms)
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let (n, data) = serde_json::from_str(&line?)?;
        println!("{}", serde_json::to_string(&fit(n, data))?);
    }
    Ok(())
}

#[test]
fn pivot_and_singular() {
    let a = vec![
        vec![0.into(), 2.into(), 1.into()],
        vec![3.into(), 1.into(), 2.into()],
    ];
    let h = Q::new(1.into(), 2.into());
    assert_eq!(solve(a), Some(vec![h.clone(), h]));
    assert!(solve(vec![vec![0.into(), 1.into()]]).is_none());
}
