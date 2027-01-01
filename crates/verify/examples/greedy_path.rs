use std::io::{self, BufRead};
use verify::shifted_wz::endpoint::{Parent, Policy, Rule};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (p, rule, law): (Parent, Rule, Policy) = serde_json::from_str(&line?)?;
        println!("{}", law.check(&p, &rule).is_some());
    }
    Ok(())
}
