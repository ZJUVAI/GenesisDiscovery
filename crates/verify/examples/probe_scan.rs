//! Direct rank tests on small grids. No predicted relations enter this process.
use std::io::{self, BufRead};
use verify::relative::simplex::Basis;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (shape, w): ([u8; 2], Basis) = serde_json::from_str(&line?)?;
        println!("{}", u8::from(w.check(&shape).is_some()));
    }
    Ok(())
}
