//! Check a tail certificate and return exact intervals for all requested orders.
use num_rational::BigRational as Q;
use verify::shifted_wz::{Proof, tail::Step};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (proof, x, count, depth, path): (Proof, Q, usize, usize, Vec<Step>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let bounds = proof
        .enclose_with_tail(&x, count, depth, &path)
        .ok_or("invalid tail")?;
    serde_json::to_writer(std::io::stdout().lock(), &bounds)?;
    Ok(())
}
