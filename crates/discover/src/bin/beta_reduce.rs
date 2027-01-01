//! Reduce an integral of a polynomial times a beta moment series.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::io::{self, BufRead};
type Cert = (Vec<Vec<Q>>, Vec<Q>, [Q; 2]);
fn num(n: usize) -> Q {
    Q::from_integer(n.into())
}
fn reduce((d, weight): (usize, Vec<i64>)) -> Option<Cert> {
    let n = weight.len();
    if !(2..=12).contains(&d) || !(2..=66).contains(&n) {
        return None;
    }
    // Weight coefficients start at x^-1. Eliminate the largest power first.
    let mut r = weight
        .into_iter()
        .map(|x| Q::from_integer(x.into()))
        .collect::<Vec<_>>();
    let mut t = vec![Q::zero(); n];
    for j in (0..n - 2).rev() {
        let c = &r[j + 2] / num(j + 1).pow(d as i32);
        r[j] += num(j).pow(d as i32) * &c;
        t[j] = if d.is_multiple_of(2) { c } else { -c };
    }
    let mut q = vec![vec![Q::zero(); n]; d];
    let mut p = vec![Q::zero(); n];
    for j in 0..n - 2 {
        p[j + 1] = -num(4) * &t[j] / num(j + 1);
        q[d - 1][j] += &t[j];
        q[d - 1][j + 2] -= &t[j];
    }
    let mut choose = Q::one();
    for k in (1..d).rev() {
        choose *= num(k + 1) / num(d - k);
        for j in 0..n {
            let mut v = -num(j) * &q[k][j];
            if j >= 2 {
                v -= &choose * &t[j - 2]
            }
            q[k - 1][j] = v;
        }
    }
    Some((q, p, [r[0].clone(), r[1].clone()]))
}
// Fit a symmetric quadratic in the Euler derivatives from the first coefficients.
fn quadratic(d: usize) -> Option<Vec<Q>> {
    if !(2..=17).contains(&d) {
        return None;
    }
    let unknowns = d.div_ceil(2);
    let mut a = vec![num(4)];
    let mut rows = vec![];
    for n in 1..=unknowns + 2 {
        let mut row = vec![Q::zero(); unknowns];
        for (m, offset, sign) in [(n, 1, 1_i32), (n - 1, 2, -1)] {
            for i in 0..m {
                let j = m - 1 - i;
                let weight = &a[i] * &a[j];
                for k in 0..d {
                    let term = &weight
                        * num(2 * i + offset).pow(k as i32)
                        * num(2 * j + offset).pow((d - 1 - k) as i32);
                    row[k.min(d - 1 - k)] += if sign == 1 { term } else { -term };
                }
            }
        }
        row.push(-num(8) * &a[n - 1] / num(2 * n));
        rows.push(row);
        a.push(&a[n - 1] * (num(2 * n) / num(2 * n + 1)).pow(d as i32));
    }
    let basis = algebra::rational_nullspace_basis(rows, unknowns + 1)?;
    if basis.len() != 1 || basis[0][unknowns].is_zero() {
        return None;
    }
    let b = &basis[0];
    Some(
        (0..d)
            .map(|i| &b[i.min(d - 1 - i)] / &b[unknowns])
            .collect(),
    )
}
// At x=1, sum the quotient coefficients of Q1/(1-x^2).
fn endpoint(w: Vec<i64>) -> Option<(Cert, [Q; 4])> {
    let cert = reduce((2, w))?;
    let (q, p, [a, b]) = &cert;
    let mut t = vec![Q::zero(); q[1].len()];
    for (i, c) in q[1].iter().enumerate() {
        t[i] = if i < 2 { c.clone() } else { c + &t[i - 2] };
    }
    let values = [
        p.iter().sum(),
        num(2) * t.iter().sum::<Q>(),
        num(4) * (b - a),
        num(7) * (num(2) * a - b),
    ];
    Some((cert, values))
}
// Fit a bilinear expression from the leading coefficient of two distinct series.
fn mixed(d: usize) -> Option<Vec<Q>> {
    if !(2..=17).contains(&d) {
        return None;
    }
    let mut grid = vec![];
    for j in 1..=d + 2 {
        let z = num(j) / num(d + 3);
        let mut row = (0..d).map(|i| z.pow(i as i32)).collect::<Vec<_>>();
        row.push(((-&z).pow(d as i32) - num(1)) / (num(1) + z));
        grid.push(row);
    }
    let kernel = algebra::rational_nullspace_basis(grid, d + 1)?;
    if kernel.len() != 1 || kernel[0][d].is_zero() {
        return None;
    }
    Some(kernel[0][..d].iter().map(|v| v / &kernel[0][d]).collect())
}
type Query = (usize, i64, usize);
fn convolution((d, z, n): Query, fast: bool) -> Option<Vec<Q>> {
    if !(2..=12).contains(&d) || n > 256 || z.unsigned_abs() > 513 || z % 2 == 0 {
        return None;
    }
    let d = d as i32;
    let z = Q::from_integer(z.into());
    let mut a = vec![num(4)];
    let mut b = vec![num(1)];
    let mut out = vec![];
    for m in 0..=n {
        let den = num(2 * m + 1) + &z;
        let value = if fast && !den.is_zero() {
            (num(4) * &b[m] - (-&z).pow(d) * &a[m]) / den
        } else if fast {
            let mut h = Q::zero();
            for j in 1..=2 * m + 1 {
                h += if j % 2 == 1 { num(1) } else { -num(1) } / num(j)
            }
            num(4) * num(d as usize) * &b[m] * h
        } else {
            let mut total = Q::zero();
            for offset in 0..=1 {
                for (i, ai) in a.iter().enumerate().take(m + 1 - offset) {
                    let j = m - offset - i;
                    let u = num(2 * i + 1 + offset);
                    let v = num(2 * j + offset) + &z;
                    let factor = if den.is_zero() {
                        num(d as usize) * u.pow(d - 1)
                    } else {
                        (u.pow(d) - (-v).pow(d)) / &den
                    };
                    let term = ai * &b[j] * factor;
                    total += if offset == 0 { term } else { -term };
                }
            }
            total
        };
        out.push(value);
        a.push(&a[m] * (num(2 * m + 2) / num(2 * m + 3)).pow(d));
        b.push(&b[m] * ((num(2 * m + 1) + &z) / (num(2 * m + 2) + &z)).pow(d));
    }
    Some(out)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let mode = std::env::args().nth(1);
        if matches!(mode.as_deref(), Some("--direct" | "--reuse")) {
            let v = serde_json::from_str(&line?)
                .ok()
                .and_then(|q| convolution(q, mode.as_deref() == Some("--reuse")));
            println!("{}", serde_json::to_string(&v)?);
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
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(reduce))?
        );
    }
    Ok(())
}
