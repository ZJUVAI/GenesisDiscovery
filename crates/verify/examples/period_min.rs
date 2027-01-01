use std::io::{self, BufRead};
use verify::shifted_wz::{endpoint::Parent, periodic::minimum};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (parent, r, s, d): (Parent, u8, u8, u8) = serde_json::from_str(&line?)?;
        println!("{}", minimum(&parent, r, s, d).is_some());
    }
    Ok(())
}
