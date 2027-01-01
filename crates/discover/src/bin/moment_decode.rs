//! Decode a batch of anonymous decimal readings.
use discover::generalize::moment_decode::decode;
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    let solver = match std::env::args().nth(1).as_deref() {
        None => decode,
        Some("--wide") => discover::generalize::moment_decode::wide,
        _ => return Err("unknown mode".into()),
    };
    for line in io::stdin().lock().lines() {
        let (e, r): (u32, String) = serde_json::from_str(&line?)?;
        let result = if r.len() > 1240 {
            None
        } else {
            solver(&r.parse()?, e).map(|v| v.map(|x| x.to_string()))
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
