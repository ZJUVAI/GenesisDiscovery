//! Change a fixed coefficient identity to the variable x=k/n.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::io::{self, BufRead};
type Source = ((usize, usize, usize), Vec<Q>);

fn substitute(v: &[Q], n: usize, shift: usize) -> Vec<Q> {
    let mut poly = vec![];
    for coef in v.iter().rev() {
        let mut next = vec![Q::zero(); poly.len() + 1];
        next[0] = coef.clone();
        for (i, x) in poly.into_iter().enumerate() {
            next[i] -= &x * Z::from(shift);
            next[i + 1] += x * Z::from(n);
        }
        poly = next;
    }
    poly
}
fn fit(((a, n, c), v): Source) -> Option<(Vec<Q>, bool)> {
    if !(2..=8).contains(&a)
        || !(1..a).contains(&c)
        || !(1..=32).contains(&n)
        || v.len() != 2 * c + a
    {
        return None;
    }
    let p = substitute(
        &v[..2 * c].iter().step_by(2).cloned().collect::<Vec<_>>(),
        n,
        0,
    );
    let q = substitute(
        &v[1..2 * c].iter().step_by(2).cloned().collect::<Vec<_>>(),
        n,
        1,
    );
    let t = substitute(&v[2 * c..], n, 0);
    let pivot = t.iter().rev().find(|x| !x.is_zero())?;
    let mut residual = t.clone();
    residual.resize(a + c, Q::zero());
    let mut term = p.clone();
    for _ in 0..a {
        term.push(Q::zero());
        for i in (1..term.len()).rev() {
            let x = term[i - 1].clone();
            term[i] -= x;
        }
    }
    for (x, y) in residual.iter_mut().zip(term) {
        *x += y;
    }
    for (x, y) in residual[a..].iter_mut().zip(&q) {
        *x += y;
    }
    Some((
        p.iter().chain(&q).chain(&t).map(|x| x / pivot).collect(),
        residual.iter().all(Zero::is_zero),
    ))
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&fit(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
