//! Verify one-probe results without importing a discovery journal.
use std::io::{self, BufRead};
use verify::distance::{Goal, Proof};
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let level = serde_json::from_str::<(Goal, Proof)>(&line?)
            .ok()
            .and_then(|(g, p)| g.replay(&p));
        println!("{}", serde_json::to_string(&level)?);
    }
    Ok(())
}
