//! Verify equal readings and a finite cover of all competing probe classes.
use num_bigint::BigUint as Z;
use std::io::{self, BufRead};
type Row = Vec<u32>;
type Record = (u32, Row, Row);
fn image(e: u32, row: &[u32]) -> [Z; 3] {
    [0, 1, e].map(|k| {
        row.iter()
            .enumerate()
            .map(|(i, t)| Z::from(i).pow(k) * t)
            .sum()
    })
}
fn tie(e: u32, p: &[u32], x: &[u32], y: &[u32]) -> bool {
    let a = image(e, x);
    let b = image(e, y);
    let c = image(e, p);
    let distance = |s: &[Z; 3]| {
        s.iter()
            .zip(&c)
            .map(|(t, u)| {
                if t > u {
                    (t - u).pow(2)
                } else {
                    (u - t).pow(2)
                }
            })
            .sum::<Z>()
    };
    a != b && distance(&a) == distance(&b)
}
fn check((e, a, b): Record) -> bool {
    let n = a.len();
    if !(2..=64).contains(&n)
        || !(1..=32).contains(&e)
        || b.len() != n
        || a.iter().chain(&b).any(|&x| x > 3)
    {
        return false;
    }
    // If an entry is interior, hold every other entry equal to the probe.
    // Their contributions cancel by linearity of the three coordinates.
    for i in 0..n {
        for t in [1, 2] {
            let mut p = vec![0; n];
            p[i] = t;
            let mut x = p.clone();
            x[i] -= 1;
            let mut y = p.clone();
            y[i] += 1;
            if !tie(e, &p, &x, &y) {
                return false;
            }
        }
    }
    // For a mixed corner choose any index opposite the first one.
    for i in 1..n {
        for t in [0, 3] {
            let mut p = vec![0; n];
            p[0] = t;
            p[i] = 3 - t;
            let mut x = p.clone();
            x[i] = if t == 0 { 2 } else { 1 };
            let mut y = x.clone();
            y[0] = if t == 0 { 2 } else { 1 };
            if !tie(e, &p, &x, &y) {
                return false;
            }
        }
    }
    let flip = |x: &Row| x.iter().map(|v| 3 - v).collect::<Row>();
    tie(e, &vec![0; n], &a, &b) && tie(e, &vec![3; n], &flip(&a), &flip(&b))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}", serde_json::from_str(&line?).is_ok_and(check));
    }
    Ok(())
}
