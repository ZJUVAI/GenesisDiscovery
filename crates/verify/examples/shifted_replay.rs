//! Replay one shifted proof at a positive rational argument.
use num_rational::BigRational as Q;
use verify::shifted_wz::Proof;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (p, x, count, depth): (Proof, Q, usize, usize) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let bounds = p.enclose(&x, count, depth).ok_or("invalid shifted proof")?;
    serde_json::to_writer(std::io::stdout().lock(), &bounds)?;
    Ok(())
}
