//! Verify a resolving set on a finite moment image. Prove the single-probe obstruction.
use std::collections::BTreeSet;
use std::io::{self, BufRead};
type Point = [i64; 3];
fn image([a, b, c, d]: [i64; 4]) -> Point {
    [a + b + c + d, b + 2 * c + 3 * d, b + 4 * c + 9 * d]
}
fn points(n: i64) -> BTreeSet<Point> {
    let mut set = BTreeSet::new();
    for a in 0..=n {
        for b in 0..=n {
            for c in 0..=n {
                for d in 0..=n {
                    set.insert(image([a, b, c, d]));
                }
            }
        }
    }
    set
}
fn resolves(set: &BTreeSet<Point>, p: &[Point]) -> bool {
    let mut seen = BTreeSet::new();
    set.iter().all(|x| {
        let keys: Vec<_> = p
            .iter()
            .map(|a| (0..3).map(|i| (a[i] - x[i]).pow(2)).sum::<i64>())
            .collect();
        seen.insert(keys)
    })
}
fn check((n, p): (i64, Vec<[i64; 4]>)) -> bool {
    if !(1..=24).contains(&n)
        || p.len() != if n == 1 { 1 } else { 2 }
        || p.iter().flatten().any(|x| !(0..=n).contains(x))
    {
        return false;
    }
    let set = points(n);
    let anchors: Vec<_> = p.into_iter().map(image).collect();
    if !resolves(&set, &anchors) {
        return false;
    }
    if n == 1 {
        return set.len() > 1;
    }
    // Every grid probe lies in a translated copy of [0,2]^4. Translate
    // each axis by min(probe_i,n-2). Linear images preserve differences.
    let small = points(2);
    small.iter().all(|s| !resolves(&small, &[*s]))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}", serde_json::from_str(&line?).is_ok_and(check));
    }
    Ok(())
}
