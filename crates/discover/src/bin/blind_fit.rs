//! One batch of anonymous oracles. Request the point before reading its values.
use discover::generalize::sampling::{Order, blind::Fit};
use num_rational::BigRational as Q;
use std::io::{self, BufRead, Write};
fn main() -> discover::Result<()> {
    let mut lines = io::stdin().lock().lines();
    let (order, n): (Order, usize) = serde_json::from_str(&lines.next().ok_or("missing setup")??)?;
    if !(1..=64).contains(&n) {
        return Err("invalid count".into());
    }
    let mut fits: Vec<_> = (0..n).map(|_| Fit::default()).collect();
    let mut out = io::stdout().lock();
    for point in order.points() {
        writeln!(out, "{}", serde_json::to_string(&point)?)?;
        out.flush()?;
        let Some(line) = lines.next() else {
            break;
        };
        let values: Vec<Option<Q>> = serde_json::from_str(&line?)?;
        if values.len() != n {
            return Err("bad frame".into());
        }
        let result: Vec<_> = fits
            .iter_mut()
            .zip(values)
            .map(|(fit, x)| x.map(|v| fit.observe(point, &v)))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&result)?)?;
        out.flush()?;
    }
    Ok(())
}
