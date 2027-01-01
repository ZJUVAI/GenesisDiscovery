//! Force the first nonzero four-row determinant at the degree bound.
use expr::{Expr, Poly, PolyLimits};
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::observation_tree::System;
use verify::window::{Recovery, Schedule};

fn coeff(p: &Poly, i: u32) -> Q {
    p.terms()
        .iter()
        .find(|(m, _)| m.degree() == i)
        .map(|(_, c)| c.clone())
        .unwrap_or_else(Q::zero)
}
// Search uses univariate products of up to six degree-16 factors.
fn limits() -> PolyLimits {
    PolyLimits {
        max_degree: 96,
        max_monomials: 97,
    }
}
fn shift(p: &Poly) -> Option<Poly> {
    let e = Expr::mk_add(Expr::var("n"), Expr::int(1));
    Poly::from_expr(&p.to_expr().substitute(&[("n".into(), e)].into()), limits()).ok()
}

pub fn four(d: u32) -> Option<System> {
    if !(1..=4).contains(&d) {
        return None;
    }
    let (matrix, _, _) = construct(d, 1, false, false)?;
    Some(System {
        parameters: vec![],
        nonzero: vec![],
        transition: matrix
            .iter()
            .map(|row| row.iter().map(|v| v.to_expr().to_string()).collect())
            .collect(),
    })
}

fn construct(d: u32, k: i64, odd: bool, compact: bool) -> Option<(Vec<Vec<Poly>>, Q, usize)> {
    if !(1..=16).contains(&d) || k < 1 {
        return None;
    }
    let l = limits();
    let n = Poly::var("n");
    let pow = |i| n.pow(i, l).ok();
    let p = pow(d)?.scale(&Q::from_integer(k.into()));
    let next = shift(&p)?;
    let target = (0..6 * d).try_fold(Poly::one(), |q, i| {
        q.mul(&n.sub(&Poly::from_i64(i.into()), l).ok()?, l).ok()
    })?;
    let mut f = if odd {
        (1..6 * d).step_by(2).try_fold(Poly::one(), |q, i| {
            q.mul(&n.sub(&Poly::from_i64(i.into()), l).ok()?, l).ok()
        })?
    } else {
        pow(3 * d)?.add(&Poly::one(), l).ok()?
    };
    // Each next leading coefficient enters twice in f(n+1) f(n).
    for i in 1..2 * d {
        let a = algebra::divide(&f, &next, l)?.0;
        let residual = target
            .sub(&shift(&f)?.mul(&f.add(&a, l).ok()?, l).ok()?, l)
            .ok()?;
        let delta = coeff(&residual, 6 * d - i) / Q::from_integer(2.into());
        f = f.add(&pow(3 * d - i)?.scale(&delta), l).ok()?;
    }
    let g = shift(&f)?;
    let mut a = algebra::divide(&f, &next, l)?.0;
    let residual = target.sub(&g.mul(&f.add(&a, l).ok()?, l).ok()?, l).ok()?;
    // Solve the middle coefficients for corrections to a and b.
    let equations = (2 * d + 1..=4 * d)
        .map(|j| {
            (0..=d)
                .map(|i| coeff(&g, j - i))
                .chain((0..=d).map(|i| -coeff(&f, j - i)))
                .chain([-coeff(&residual, j)])
                .collect()
        })
        .collect();
    let size = (d + 1) as usize;
    let mut avoid = vec![];
    let multiplier = f.add(&a, l).ok()?;
    for i in 0..6 * d {
        let point = Q::from_integer(i.into());
        let mut row = vec![Q::zero(); 2 * size + 1];
        row[0] = Q::one();
        for j in 1..size {
            row[j] = &row[j - 1] * &point;
        }
        row[2 * size] = multiplier.eval_rational(&[("n".into(), point)].into())?;
        avoid.push(row);
    }
    let (sol, trial) = super::avoid::solve(equations, 2 * size + 1, &avoid, compact)?;
    let part = |start: usize| {
        (0..=d).try_fold(Poly::zero(), |q, i| {
            q.add(&pow(i)?.scale(&sol[start + i as usize]), l).ok()
        })
    };
    a = a.add(&part(0)?, l).ok()?;
    let b = part(size)?;
    let c = target
        .sub(&g.mul(&f.add(&a, l).ok()?, l).ok()?, l)
        .ok()?
        .add(&f.mul(&b, l).ok()?, l)
        .ok()?;
    let mut matrix = vec![vec![Poly::one(), Poly::one(), p.clone(), Poly::zero()]];
    for (q, last) in [
        (
            f.sub(&next.mul(&a, l).ok()?, l).ok()?,
            next.add(&Poly::one(), l).ok()?,
        ),
        (a, Poly::from_i64(-1)),
        (c, b),
    ] {
        let (high, low) = algebra::divide(&q, &p, l)?;
        matrix.push(vec![Poly::zero(), high.neg(), low, last]);
    }
    // One common scale preserves every observation rank.
    let mut scale = Q::one();
    for q in matrix.iter().flatten().flat_map(|p| p.terms().values()) {
        scale *= Q::from_integer((&scale * q).denom().clone());
    }
    for p in matrix.iter_mut().flatten() {
        *p = p.scale(&scale);
    }
    Some((matrix, coeff(&f, 0), trial))
}

/// Search over nonzero rational perturbations of the odd-root polynomial.
pub fn generate(d: u32) -> Option<(Schedule, Recovery, i64, usize)> {
    for (k, compact) in (1..=8).flat_map(|k| [(k, false), (k, true)]) {
        let Some((m, constant, trial)) = construct(d, k, true, compact) else {
            continue;
        };
        let mut schedule = vec![];
        for row in m {
            let mut values = vec![];
            for p in row {
                let mut v = if p.is_zero() {
                    vec![]
                } else {
                    vec![Z::zero(); p.degree() as usize + 1]
                };
                for (term, c) in p.terms() {
                    if !c.is_integer() {
                        return None;
                    }
                    v[term.degree() as usize] = c.to_integer();
                }
                values.push(v);
            }
            schedule.push(values);
        }
        let count = 6 * d as usize + 4;
        let w = Recovery {
            count,
            hidden: vec![
                Z::zero(),
                Z::zero(),
                constant.denom().clone(),
                -constant.numer(),
            ],
            basis: vec![0, 1, 2, count - 1],
        };
        let bits = schedule.iter().flatten().flatten().map(Z::bits).max()?;
        if std::env::var_os("WINDOW_STATS").is_some() {
            eprintln!("D={d} k={k} compact={compact} bits={bits}");
        }
        if w.check(&schedule).is_some() {
            return Some((schedule, w, k, trial));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::window::search;
    #[test]
    fn four_state_examples_reach_the_bound() -> crate::Result<()> {
        for d in 1..=4 {
            let s = four(d).ok_or("construction failed")?;
            let w = search(&s).ok_or("rank proof failed")?;
            assert_eq!((w.width, w.rank, w.count), (4, 4, 6 * d as usize + 4));
        }
        Ok(())
    }
}
