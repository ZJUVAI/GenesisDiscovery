use discover::generalize::finite_sum::search;
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    let family = std::env::args().nth(1).as_deref() == Some("--family");
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--transform") {
            let (a, b) = serde_json::from_str(&line?)?;
            println!(
                "{}",
                serde_json::to_string(&discover::generalize::finite_sum::transforms(&a, &b))?
            );
            continue;
        }
        if family {
            let (exponents, limit) = serde_json::from_str(&line?)?;
            println!(
                "{}",
                serde_json::to_string(&discover::generalize::finite_sum::lift(exponents, limit))?
            );
            continue;
        }
        let (g, r, d) = serde_json::from_str(&line?)?;
        println!("{}", serde_json::to_string(&search(g, r, d))?);
    }
    Ok(())
}
