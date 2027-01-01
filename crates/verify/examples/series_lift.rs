//! Verify the two derivative identities over the entire real branch.
//! Coefficient i multiplies r^(a + i*m), with 1 <= a <= m.
use num_rational::BigRational;
use serde::Deserialize;
use std::io::{self, BufRead};
use verify::series_lift::{LiftParams, LiftWitness, check_lift_law};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawWitness {
    poly: Vec<String>,
    coefficient: String,
}

fn parse_canonical(s: &str) -> Option<BigRational> {
    if s.len() > 256 {
        return None;
    }
    let x = s.parse::<BigRational>().ok()?;
    (x.to_string() == s).then_some(x)
}

fn check(([j, m, d], raw): ([usize; 3], RawWitness)) -> Option<()> {
    let params = LiftParams { j, m, d };
    let witness = LiftWitness {
        poly: raw
            .poly
            .iter()
            .map(|s| parse_canonical(s))
            .collect::<Option<_>>()?,
        coefficient: parse_canonical(&raw.coefficient)?,
    };
    check_lift_law(&params, &witness)
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let s = line?;
        println!(
            "{}",
            s.len() <= 65536 && serde_json::from_str(&s).ok().and_then(check).is_some()
        );
    }
    Ok(())
}
