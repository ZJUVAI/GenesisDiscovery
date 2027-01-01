//! Verify the proposed image and reading directly from a source vector.
use num_bigint::BigUint as Z;
use std::io::{self, BufRead};
type Record = (u32, Vec<u8>, String, [String; 3]);
fn check((e, v, r, goal): Record, width: u8) -> bool {
    if !(1..=32).contains(&e) || v.is_empty() || v.len() > 1_000_000 || v.iter().any(|&x| x > width)
    {
        return false;
    }
    let mut sums: [Z; 3] = Default::default();
    for (i, x) in v.into_iter().enumerate() {
        if x > 0 {
            for (s, k) in sums.iter_mut().zip([0, 1, e]) {
                *s += Z::from(i).pow(k) * u32::from(x);
            }
        }
    }
    let reading: Z = sums.iter().map(|t| t * t).sum();
    reading.to_string() == r && sums.map(|x| x.to_string()) == goal
}
fn main() -> io::Result<()> {
    let width = match std::env::args().nth(1).as_deref() {
        None => 2,
        Some("--wide") => 3,
        _ => return Err(io::Error::other("unknown option")),
    };
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::from_str(&line?).is_ok_and(|r| check(r, width))
        );
    }
    Ok(())
}
