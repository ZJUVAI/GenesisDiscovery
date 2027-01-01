//! Check a linear dependency of series statements. The coefficients apply
//! to (sum / target multiple) - target. No numerical constants enter.
use num_rational::BigRational;
use std::io::{self, BufRead};
use verify::series_links::{SeriesRow, check_linear_dependency};

fn check(rows: Vec<(SeriesRow, String)>) -> Option<()> {
    if rows.first()?.1 != "1" {
        return None;
    }
    let parsed: Vec<(SeriesRow, BigRational)> = rows
        .into_iter()
        .map(|(row, weight)| Some((row, weight.parse::<BigRational>().ok()?)))
        .collect::<Option<_>>()?;
    check_linear_dependency(&parsed)
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let s = line?;
        let valid = s.len() <= 131072 && serde_json::from_str(&s).ok().and_then(check).is_some();
        println!("{valid}");
    }
    Ok(())
}
