//! Check a second primitive by differentiation and exact coefficient comparison.
use num_rational::BigRational;
use serde::Deserialize;
use std::io::{self, BufRead};
use verify::binomial_log::odd::{Goal, Rule};
use verify::series_lift::{OddSquareProof, check_odd_square_point};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawProof {
    poly: Vec<String>,
    atanh: String,
    offset: String,
    log: String,
}

fn parse_canonical(s: &str) -> Option<BigRational> {
    if s.len() > 2048 {
        return None;
    }
    let q = s.parse::<BigRational>().ok()?;
    (q.to_string() == s).then_some(q)
}

fn check((goal, rule, raw): (Goal, Rule, RawProof)) -> Option<()> {
    let proof = OddSquareProof {
        poly: raw
            .poly
            .iter()
            .map(|s| parse_canonical(s))
            .collect::<Option<_>>()?,
        atanh: parse_canonical(&raw.atanh)?,
        offset: parse_canonical(&raw.offset)?,
        log: parse_canonical(&raw.log)?,
    };
    check_odd_square_point(&goal, &rule, &proof)
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let ok = line.len() <= 65536 && serde_json::from_str(&line).ok().and_then(check).is_some();
        println!("{ok}");
    }
    Ok(())
}
