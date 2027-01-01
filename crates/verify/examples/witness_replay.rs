//! One expected goal and a batch of proposed witnesses per line.
use std::io::{self, BufRead, Write};
use verify::finite_witness::Goal;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let (goal, v): (Goal, Vec<Vec<i64>>) = serde_json::from_str(&line?)?;
        if v.len() > 8192 {
            return Err("oversized pool".into());
        }
        let hits: Vec<_> = v
            .iter()
            .enumerate()
            .filter_map(|(i, x)| goal.accepts(x).then_some(i))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&hits)?)?;
        out.flush()?;
    }
    Ok(())
}
