use num_rational::BigRational as Q;
use std::io::{self, BufRead};
use verify::shifted_wz::diagonal::{Crossing, Proof};
type Case = (Proof, Crossing, Vec<(Q, u32, u32)>);
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (p, law, queries): Case = serde_json::from_str(&line?)?;
        println!(
            "{}",
            law.check(&p).is_some()
                && queries
                    .iter()
                    .all(|(x, b, n)| law.endpoint(x, *b, *n).is_some())
        );
    }
    Ok(())
}
