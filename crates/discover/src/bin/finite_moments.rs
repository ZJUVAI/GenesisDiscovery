use discover::generalize::moments::fit;
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&fit(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
