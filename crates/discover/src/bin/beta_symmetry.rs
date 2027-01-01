//! Search integer linear fractional changes by sampling the normal form.
use std::io::{self, BufRead};
fn search(limit: i64) -> Option<Vec<[i64; 4]>> {
    if !(1..=8).contains(&limit) {
        return None;
    }
    let mut out = vec![];
    for a in 0..=limit {
        for b in -limit..=limit {
            if a == 0 && b <= 0 {
                continue;
            }
            for c in -limit..=limit {
                for d in -limit..=limit {
                    let m = [a, b, c, d];
                    if a * d == b * c || (2..=limit).any(|k| m.iter().all(|x| x % k == 0)) {
                        continue;
                    }
                    if (2..=6).all(|x: i128| {
                        let [a, b, c, d] = m.map(i128::from);
                        let u = a * x + b;
                        let v = c * x + d;
                        let left = (a * d - b * c) * (u * u + v * v) * x * (1 - x * x);
                        let right = (1 + x * x) * u * v * (v * v - u * u);
                        left == right || left == -right
                    }) {
                        out.push(m)
                    }
                }
            }
        }
    }
    Some(out)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(search))?
        );
    }
    Ok(())
}
