//! Differentiate the proposed primitive. Clear the leading coefficient of the ODE.
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::io::{self, BufRead};
type Cert = (Vec<Vec<Q>>, Vec<Q>, [Q; 2]);
type Task = (usize, Vec<i64>);
fn check(((d, w), (q, p, r)): (Task, Cert)) -> Option<bool> {
    let n = w.len();
    if !(2..=12).contains(&d)
        || !(2..=66).contains(&n)
        || q.len() != d
        || p.len() != n
        || !p[0].is_zero()
        || q.iter().any(|a| a.len() != n)
        || q.iter()
            .flatten()
            .chain(&p)
            .chain(&r)
            .any(|x| x.numer().bits() > 4096 || x.denom().bits() > 4096)
    {
        return None;
    }
    // Apply the Euler derivative to p + sum q_i D^i f. The last column is constant.
    let mut deriv = vec![vec![Q::zero(); n + 2]; d + 1];
    for j in 0..n {
        let power = Q::from_integer(j.into());
        deriv[d][j] = &power * &p[j];
        for i in 0..d {
            deriv[i][j] += &power * &q[i][j];
            if i + 1 < d {
                deriv[i + 1][j] += &q[i][j]
            }
        }
        deriv[0][j] -= Q::from_integer(w[j].into());
    }
    deriv[0][0] += &r[0];
    deriv[0][1] += &r[1];
    let mut binom = vec![0i64; d + 1];
    binom[0] = 1;
    for _ in 0..d {
        for j in (1..binom.len()).rev() {
            binom[j] += binom[j - 1]
        }
    }
    for (i, row) in deriv.iter_mut().enumerate() {
        for j in (0..n).rev() {
            let v = row[j].clone();
            row[j + 2] -= v;
        }
        let (shift, factor) = if i == d { (1, 4) } else { (2, binom[i]) };
        for j in 0..n {
            row[j + shift] += Q::from_integer(factor.into()) * &q[d - 1][j]
        }
        if row.iter().any(|x| !x.is_zero()) {
            return None;
        }
    }
    Some(true)
}
// Test the homogeneous polynomial at d+1 points with the second variable set to 1.
fn quadratic((d, c): (usize, Vec<Q>)) -> Option<bool> {
    if !(2..=17).contains(&d)
        || c.len() != d
        || c.iter()
            .any(|x| x.numer().bits() > 256 || x.denom().bits() > 256)
    {
        return None;
    }
    for i in 0..=d {
        let x = Q::from_integer(i.into());
        let one = Q::from_integer(1.into());
        let a = c.iter().rev().fold(Q::zero(), |a, b| a * &x + b);
        if a * (&x + &one) != x.pow(d as i32) + one {
            return None;
        }
    }
    Some(true)
}
// Endpoint basis: 1, pi, pi times Catalan's constant, zeta(3).
fn endpoint((w, (cert, values)): (Vec<i64>, (Cert, [Q; 4]))) -> Option<bool> {
    check(((2, w), cert.clone()))?;
    let (q, p, [a, b]) = cert;
    if q.iter().any(|v| !v.iter().sum::<Q>().is_zero()) {
        return None;
    }
    let int = |x: i64| Q::from_integer(x.into());
    let slope: Q = q[1]
        .iter()
        .enumerate()
        .map(|(j, x)| x * int(j as i64))
        .sum();
    // For P(theta)=u theta^2+v pi theta, twice its derivative at pi/2
    // gives the sine term. The other term is -4u times the odd cube sum.
    let u = int(2) * b - int(4) * &a;
    let v = int(2) * a;
    let expected = [
        p.iter().sum(),
        -slope,
        int(2) * (&u + v),
        -int(7) * u / int(2),
    ];
    (values == expected).then_some(true)
}
// Product differentiation adds one to either exponent.
fn mixed((d, c): (usize, Vec<Q>)) -> Option<bool> {
    if !(2..=17).contains(&d)
        || c.len() != d
        || c.iter()
            .any(|x| x.numer().bits() > 256 || x.denom().bits() > 256)
    {
        return None;
    }
    let mut product = vec![Q::zero(); d + 1];
    for (j, v) in c.iter().enumerate() {
        product[j] += v;
        product[j + 1] += v
    }
    product[0] -= Q::from_integer(1.into());
    product[d] += Q::from_integer(if d.is_multiple_of(2) {
        1.into()
    } else {
        (-1).into()
    });
    product.iter().all(Q::is_zero).then_some(true)
}
type Query = (usize, i64, usize);
fn coefficients(((d, z, n), c, values): (Query, Vec<Q>, Vec<Q>)) -> Option<bool> {
    if n > 256
        || z.unsigned_abs() > 513
        || z % 2 == 0
        || values.len() != n + 1
        || values
            .iter()
            .any(|v| v.numer().bits() > 65536 || v.denom().bits() > 65536)
    {
        return None;
    }
    mixed((d, c))?;
    let int = |x: i64| Q::from_integer(x.into());
    let (mut a, mut b, mut db) = (int(4), int(1), int(0));
    let d = d as i32;
    for (m, y) in values.into_iter().enumerate() {
        let j = 2 * m as i64;
        if j > 0 {
            a *= (int(j) / int(j + 1)).pow(d);
            let ratio = int(j - 1 + z) / int(j + z);
            // Propagate the derivative before the value. No division by a numerator.
            db = db * ratio.pow(d) + &b * int(d.into()) * ratio.pow(d - 1) / int(j + z).pow(2);
            b *= ratio.pow(d);
        }
        if j + 1 + z == 0 {
            if y != int(4) * &db + int(d.into()) * int(-z).pow(d - 1) * &a {
                return None;
            }
        } else if y * int(j + 1 + z) + int(-z).pow(d) * &a != int(4) * &b {
            return None;
        }
    }
    Some(true)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--coefficients") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(coefficients))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--endpoint") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(endpoint))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--mixed") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(mixed))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--quadratic") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(quadratic))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        );
    }
    Ok(())
}
