//! Compare all coefficients with the exact sum of squared residuals.
use std::io::{self, BufRead};
type Row = Vec<i64>;
type Record = (Vec<Row>, Row, Row, Row);
fn check((a, b, q, x): Record) -> bool {
    let n = x.len();
    if !(1..=12).contains(&n)
        || !(1..=32).contains(&a.len())
        || a.len() != b.len()
        || a.iter().any(|r| r.len() != n)
        || a.iter()
            .flatten()
            .chain(&b)
            .chain(&x)
            .any(|v| !(-10_000..=10_000).contains(v))
    {
        return false;
    }
    let mut expected = vec![0; (n + 1) * (n + 2) / 2];
    for (r, target) in a.iter().zip(b) {
        if r.iter().zip(&x).map(|(a, b)| a * b).sum::<i64>() != target {
            return false;
        }
        expected[0] += 2 * target * target;
        let mut k = n + 1;
        for (i, t) in r.iter().enumerate() {
            expected[i + 1] -= 4 * t * target;
            for (j, s) in r.iter().enumerate().skip(i) {
                expected[k] += if i == j { 2 * t * s } else { 4 * t * s };
                k += 1;
            }
        }
    }
    expected == q
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}", serde_json::from_str(&line?).is_ok_and(check));
    }
    Ok(())
}
