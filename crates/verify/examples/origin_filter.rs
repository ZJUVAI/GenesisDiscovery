//! Check the changes in the integer count and fractional sum at a shift.
//! See tools/v9/ORIGIN_FILTER.md for the scope of the two tests.
use std::io::{self, BufRead};
use verify::series_product::Decomposition;

fn changes(powers: [i8; 4], p: i32, q: i32) -> Option<[i32; 2]> {
    if !(2..=4096).contains(&q) || !(1..q).contains(&p) {
        return None;
    }
    let mut count = 0;
    let mut total = 0;
    for (d, power) in [2, 3, 4, 6].into_iter().zip(powers) {
        for j in 1..d {
            if j > 1 && j != d - 1 {
                continue;
            }
            // Each factor with shift j/d is paired with a denominator of shift 0.
            let num = j * q;
            let den = d * q;
            let after = (num - p * d).rem_euclid(den);
            let e = i32::from(power);
            count += e * (i32::from(after == 0) + 1);
            total += e * ((after - num) - (den - p * d)) / den;
        }
    }
    Some([count, total])
}
fn check(d: Decomposition, offsets: Vec<[i32; 4]>) -> Option<()> {
    if d.powers.iter().any(|v| v.unsigned_abs() > 8) || offsets.is_empty() || offsets.len() > 4096 {
        return None;
    }
    for [p, q, delta, sum] in offsets {
        if changes(d.powers, p, q)? != [delta, sum] {
            return None;
        }
    }
    Some(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (d, offsets) = serde_json::from_str(&line?)?;
        println!("{}", check(d, offsets).is_some());
    }
    Ok(())
}
