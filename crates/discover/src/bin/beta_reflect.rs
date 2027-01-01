//! Match two step polynomials under reflections one index apart.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::{
    collections::HashMap,
    io::{self, BufRead},
};
use verify::UniPoly as P;
type Step = [P; 2];
type Hit = (usize, usize, Q, Q, Q);
fn compose(p: &P, h: &Q, reverse: bool) -> Option<P> {
    let sign = if reverse { -Q::one() } else { Q::one() };
    let var = P::from_coeffs(vec![h.clone(), sign]);
    let mut a = P::zero();
    for v in p.coeffs.iter().rev() {
        a = a.mul(&var).ok()?.add(&P::constant(v.clone()))
    }
    Some(a)
}
fn key([a, b]: &Step, h: &Q, reverse: bool) -> Option<Step> {
    let monic = |p: &P| {
        let q = compose(p, h, reverse)?;
        Some(q.scale(&q.coeffs.last()?.recip()))
    };
    let first = if reverse { a.shift(1).ok()? } else { a.clone() };
    Some([monic(&first)?, monic(b)?])
}
fn center([a, b]: &Step) -> Option<Q> {
    let d = b.degree();
    if !(1..=12).contains(&d) || a.degree() != d || a.coeffs[d].is_zero() || b.coeffs[d].is_zero() {
        return None;
    }
    Some(-&b.coeffs[d - 1] / (&b.coeffs[d] * Q::from_integer(d.into())))
}
fn search(steps: Vec<Step>) -> Option<Vec<Hit>> {
    let centers = steps.iter().map(center).collect::<Option<Vec<_>>>()?;
    let mut seen: HashMap<Step, Vec<usize>> = HashMap::new();
    let mut out = vec![];
    for (j, s) in steps.iter().enumerate() {
        let h = &centers[j];
        seen.entry(key(s, h, false)?).or_default().push(j);
        if let Some(group) = seen.get(&key(s, h, true)?) {
            for &i in group {
                let factor = |k: usize| -> Option<Q> {
                    let p = &s[k];
                    let v = steps[i][k].coeffs.last()? / p.coeffs.last()?;
                    Some(if p.degree().is_multiple_of(2) { v } else { -v })
                };
                out.push((i, j, h + &centers[i] + Q::one(), factor(0)?, factor(1)?));
            }
        }
    }
    Some(out)
}
// Select the first negative shift with a simple sign proof for both reflected steps.
fn partner(step: Step) -> Option<(Step, i64)> {
    let d = step[0].degree();
    center(&step)?;
    let sign = if d.is_multiple_of(2) {
        Q::one()
    } else {
        -Q::one()
    };
    for h in (-24..=-1_i64).rev() {
        let make = |k: usize| -> Option<P> {
            let s = Q::from_integer((h - k as i64).into());
            let a = compose(&step[k], &s, true)?.scale(&sign);
            a.scale(&a.coeffs.last()?.recip())
                .is_positive_from(1)
                .then_some(a)
        };
        if let (Some(a), Some(b)) = (make(0), make(1)) {
            return Some(([a, b], h));
        }
    }
    None
}
// Cancel the two neighboring poles with a multiple of the shifted denominator.
fn cancel([d, s, a, b]: [i64; 4]) -> Option<(Q, P)> {
    if !(2..=12).contains(&d)
        || !(2..=20).contains(&s)
        || !(1..=24).contains(&a)
        || !(1..=24).contains(&b)
    {
        return None;
    }
    let num = |n: i64| Q::from_integer(n.into());
    let mut grid = vec![];
    for n in 0..=d + 2 {
        let g = num(a * n + b);
        let next = &g + num(a);
        let mut row = vec![num(s * n + 1).pow(d as i32) * &next - num(n + 1).pow(d as i32) * &g];
        row.extend((0..d).map(|i| -&g * &next * num(n).pow(i as i32)));
        row.push(-num(1));
        grid.push(row);
    }
    let basis = algebra::rational_nullspace_basis(grid, d as usize + 2)?;
    if basis.len() != 1 {
        return None;
    }
    let v = &basis[0];
    let last = v.last()?;
    if last.is_zero() {
        return None;
    }
    Some((
        &v[0] / last,
        P::from_coeffs(v[1..v.len() - 1].iter().map(|x| x / last).collect()),
    ))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--cancel") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(cancel))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--partner") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(partner))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(search))?
        );
    }
    Ok(())
}
