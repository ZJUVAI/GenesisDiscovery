//! Enclose all requested orders after summing a finite prefix.
use num_rational::BigRational as Q;
use verify::shifted_wz::tail::Prefix;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (p, x, depth): (Prefix, Q, usize) = serde_json::from_reader(std::io::stdin().lock())?;
    let values = p.enclose(&x, depth).ok_or("invalid prefix")?;
    serde_json::to_writer(std::io::stdout().lock(), &values)?;
    Ok(())
}
