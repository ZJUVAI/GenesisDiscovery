//! Read anonymous examples with the final correction withheld.
use discover::generalize::correction::{Example, infer};
use std::io::{self, BufRead, Write};
fn main() -> discover::Result<()> {
    let ratio = std::env::args().nth(1).as_deref() == Some("ratio");
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let examples: Vec<Example> = serde_json::from_str(&line?)?;
        writeln!(
            out,
            "{}",
            if ratio {
                serde_json::to_string(&discover::generalize::correction::rational(&examples))?
            } else {
                serde_json::to_string(&infer(&examples))?
            }
        )?;
        out.flush()?;
    }
    Ok(())
}
