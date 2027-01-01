//! Test full column rank in the weighted cancellation problem.
//! Rebuild coefficients in x. The search instead samples values of x.
use std::io::{self, BufRead};

const P: i64 = 1_000_033;
fn pow(mut a: i64, mut b: usize) -> i64 {
    let mut v = 1;
    while b > 0 {
        if b % 2 == 1 {
            v = v * a % P;
        }
        b /= 2;
        a = a * a % P;
    }
    v
}
fn factor(p: &mut Vec<i64>, a: i64, b: i64) {
    p.push(0);
    for k in (1..p.len()).rev() {
        p[k] = (p[k] * a + p[k - 1] * b) % P;
    }
    p[0] = p[0] * a % P;
}
fn reduce(rows: &mut [Vec<i64>], count: usize) -> Option<()> {
    for k in 0..count {
        let pivot = (k..rows.len()).find(|&i| rows[i][k] != 0)?;
        rows.swap(k, pivot);
        let (head, tail) = rows.split_at_mut(k + 1);
        let r = &mut head[k];
        let inv = pow(r[k], (P - 2) as usize);
        if (r[k] * inv).rem_euclid(P) != 1 {
            return None;
        }
        for v in &mut r[k..] {
            *v = *v * inv % P;
        }
        for row in tail {
            let a = row[k];
            for (v, b) in row[k..].iter_mut().zip(&r[k..]) {
                *v = (*v - a * b) % P;
            }
        }
    }
    Some(())
}
fn check(j: usize, claimed: usize) -> Option<()> {
    if !(2..=16).contains(&j) {
        return None;
    }
    let m = j / 2;
    let degree = m * (m + 1) + 2;
    let width = 1 + (0..=m).map(|i| degree - 2 * i - 1).sum::<usize>();
    if width != claimed {
        return None;
    }
    let den = |n: i64| {
        (1..=m).fold(n * n, |v, t| {
            let u = n + t as i64;
            v * pow(u * (2 * u - 1), m + 1 - t) % P
        })
    };
    let mut all = vec![];
    for n in (m + 4) as i64..(m + 4 + degree + 9) as i64 {
        let mut rows = vec![vec![0; 2 + width]; m + 3];
        let h = j as i64;
        for side in [-1i64, 1] {
            for col in [0, 1] {
                let mut p = vec![side];
                for t in 0..h {
                    factor(&mut p, side * (n + t), h);
                }
                for _ in 0..2 {
                    factor(&mut p, -side * n, 1);
                }
                for _ in 0..(j + 1) % 2 + 2 * col {
                    factor(&mut p, side, 2);
                }
                for (r, &v) in p.iter().enumerate() {
                    if r % 2 == 0 {
                        rows[r / 2][col] = (rows[r / 2][col] + v) % P;
                    }
                }
            }
        }
        let mut col = 2;
        for i in 0..=m {
            let (mut a, mut b) = (den(n - 1), den(n));
            for _ in 0..degree - 2 * i - 1 {
                rows[i][col] = (a - b) * pow(n, 4) % P;
                rows[i + 1][col] = (2 * b - h * h * a) * n * n % P;
                rows[i + 2][col] = -b;
                a = a * n % P;
                b = b * (n - 1) % P;
                col += 1;
            }
        }
        let c = den(n) * den(n - 1) % P;
        rows[0][col] = (2 - h * h) * n * n * c % P;
        rows[1][col] = -c;
        reduce(&mut rows, 2)?;
        all.extend(rows.into_iter().skip(2).map(|r| r[2..].to_vec()));
    }
    reduce(&mut all, width)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (j, width) = serde_json::from_str(&line?)?;
        println!("{}", check(j, width).is_some());
    }
    Ok(())
}
