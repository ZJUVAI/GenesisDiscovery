use std::io::{self, BufRead};
use verify::shifted_wz::{endpoint::Parent, periodic::Recurrence};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (parent, law): (Parent, Recurrence) = serde_json::from_str(&line?)?;
        println!("{}", law.check(&parent).is_some());
    }
    Ok(())
}
