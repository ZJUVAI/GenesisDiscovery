//! Receive only public candidate domains and failed observations.
use discover::generalize::absolute::propose;
use std::io::{self, BufRead, Write};

type Job = (Vec<Vec<i16>>, Vec<(usize, u32)>);
fn main() -> discover::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let jobs: Vec<Job> = serde_json::from_str(&line?)?;
        if jobs.len() > 64 {
            return Err("batch".into());
        }
        let answers: Vec<_> = jobs.iter().map(|(p, h)| propose(p, h)).collect();
        writeln!(out, "{}", serde_json::to_string(&answers)?)?;
        out.flush()?;
    }
    Ok(())
}
