//! Replay a finite exclusion separately from the full one-probe test.
use std::io::{self, BufRead};
use verify::distance::gap::check;
fn main() -> io::Result<()> {
    let tight = std::env::args().nth(1).as_deref() == Some("--envelope");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(
                &serde_json::from_str(&line?)
                    .ok()
                    .and_then(|g| check(g, tight))
            )?
        );
    }
    Ok(())
}
