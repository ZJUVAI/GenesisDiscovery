//! Generate or replay a complete set of minimum degree witnesses.
use std::io::{self, BufRead};
use verify::sandwich::Certificate;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    match std::env::args().nth(1).as_deref() {
        Some("replay") => {
            let mut lines = io::stdin().lock().lines();
            for expected in 2..=41 {
                let line = lines.next().ok_or("missing witness")??;
                let (n, d, c): (u32, usize, Certificate) = serde_json::from_str(&line)?;
                if n != expected || c.check(n, d).is_none() {
                    return Err(format!("invalid witness for {expected}").into());
                }
            }
            if lines.next().is_some() {
                return Err("extra witness".into());
            }
            println!("40 minimum degrees passed");
        }
        None => {
            for n in 2..=41 {
                let (d, c) = discover::generalize::sandwich::search(n)
                    .ok_or_else(|| format!("unknown N={n}"))?;
                println!("{}", serde_json::to_string(&(n, d, c))?);
            }
        }
        _ => return Err("expected no argument or replay".into()),
    }
    Ok(())
}
