//! Search for a low-degree differential equation after x = t exp(-s t).
use super::Q;
use num_traits::{One, Zero};
use serde::Serialize;
use verify::{UniPoly as P, relative::log_series::Ode};

fn q(n: usize) -> Q {
    Q::from_integer(n.into())
}

fn fit(data: &[Q], s: i32) -> Option<Ode> {
    let mut c = vec![Q::zero(); data.len()];
    let mut factorial = Q::one();
    for (i, v) in data.iter().enumerate() {
        if i > 0 {
            factorial *= q(i);
        }
        let mut a = v / &factorial;
        let z = Q::from_integer((-s).into()) * q(i);
        for (j, t) in c[i..].iter_mut().enumerate() {
            *t += &a;
            a *= &z / q(j + 1);
        }
    }
    for total in 0..=4 {
        for p in 0..=2usize {
            if p > total || total - p > 2 {
                continue;
            }
            let b = total - p;
            let rows = (0..c.len() - 1)
                .map(|k| {
                    let at = |j: usize| k.checked_sub(j).map(|i| c[i].clone()).unwrap_or_default();
                    (0..=p)
                        .map(at)
                        .chain((0..=b).map(|j| {
                            k.checked_sub(j)
                                .map(|i| -q(i + 1) * &c[i + 1])
                                .unwrap_or_default()
                        }))
                        .collect()
                })
                .collect();
            if let Some(v) = crate::generalize::series::unique(rows, total + 2, p + 1) {
                return Some(Ode {
                    numerator: P::from_coeffs(v[..=p].to_vec()),
                    denominator: P::from_coeffs(v[p + 1..].to_vec()),
                });
            }
        }
    }
    None
}

// Compute n! [t^n] (1-s t) exp(s n t) G(t) using its differential equation.
fn predict(law: &Ode, s: i32, n: usize) -> Option<Q> {
    let base = P::from_i64(&[1, -i64::from(s)]);
    let slope = Q::from_integer(s.into());
    let b = &law.denominator;
    let lhs = base.mul(b).ok()?;
    let rhs = base
        .mul(&law.numerator.add(&b.scale(&(&slope * q(n)))))
        .ok()?
        .sub(&b.scale(&slope));
    let mut coeff = vec![Q::one()];
    for k in 0..n {
        let mut next = Q::zero();
        let mut falling = Q::one();
        for j in 0..=k.min(lhs.degree().max(rhs.degree())) {
            if let Some(v) = rhs.coeffs.get(j) {
                next += v * &falling * &coeff[k - j];
            }
            if j != 0
                && let Some(v) = lhs.coeffs.get(j)
            {
                next -= v * &falling * &coeff[k - j + 1];
            }
            falling *= q(k - j);
        }
        coeff.push(next);
    }
    coeff.pop()
}

#[derive(Serialize)]
pub struct ResultRow {
    pub slope: i32,
    pub law: Ode,
    pub values: Vec<Q>,
}

pub fn search(data: &[Q], limit: usize) -> Option<ResultRow> {
    if !(7..=16).contains(&data.len()) || !data[0].is_one() || limit > 128 || limit < data.len() {
        return None;
    }
    for s in [0, 1, -1, 2, -2] {
        if let Some(law) = fit(data, s) {
            let values = (0..=limit)
                .map(|n| predict(&law, s, n))
                .collect::<Option<Vec<_>>>()?;
            if values.starts_with(data) {
                return Some(ResultRow {
                    slope: s,
                    law,
                    values,
                });
            }
        }
    }
    None
}

/// Evaluate a single diagonal with integer coefficients after clearing denominators.
fn fast(law: &Ode, n: usize) -> Option<num_bigint::BigInt> {
    use num_bigint::BigInt as Z;
    use num_integer::Integer;
    let u = P::from_i64(&[1, -1]);
    let b = &law.denominator;
    let lhs = u.mul(b).ok()?;
    let rhs = u.mul(&law.numerator.add(&b.scale(&q(n)))).ok()?.sub(b);
    let scale = lhs
        .coeffs
        .iter()
        .chain(&rhs.coeffs)
        .fold(Z::one(), |a, c| a.lcm(c.denom()));
    let ints = |p: &P| {
        p.coeffs
            .iter()
            .map(|v| (v * &scale).to_integer())
            .collect::<Vec<_>>()
    };
    let (a, b) = (ints(&rhs), ints(&lhs));
    let mut c = vec![Z::one()];
    for k in 0..n {
        let mut value = Z::zero();
        for (j, v) in a.iter().enumerate().take(k + 1) {
            let factor = (0..j).fold(v.clone(), |x, t| x * (k - t));
            value += &c[k - j] * factor;
        }
        for (j, v) in b.iter().enumerate().take(k + 1).skip(1) {
            let factor = (0..j).fold(v.clone(), |x, t| x * (k - t));
            value -= &c[k - j + 1] * factor;
        }
        let (x, r) = value.div_rem(&scale);
        if !r.is_zero() {
            return None;
        }
        c.push(x);
    }
    c.pop()
}

pub fn count(law: Ode, indices: &[usize]) -> Option<verify::relative::log_series::Counts> {
    let b = &law.denominator;
    if indices.len() > 16
        || *indices.iter().max()? > 4096
        || b.coeffs.first() != Some(&Q::one())
        || !b.eval_i64(1).is_zero()
    {
        return None;
    }
    let derivative = b
        .coeffs
        .iter()
        .enumerate()
        .skip(1)
        .fold(Q::zero(), |a, (k, v)| a + v * q(k));
    if derivative.is_zero() {
        return None;
    }
    let pole = -law.numerator.eval_i64(1) / derivative;
    let values = indices
        .iter()
        .map(|&n| fast(&law, n))
        .collect::<Option<_>>()?;
    Some(verify::relative::log_series::Counts { law, values, pole })
}
