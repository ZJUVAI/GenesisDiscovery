//! Give the learner no access to the definitions or prepared checks.
use num_rational::BigRational as Q;
use std::io::{self, BufRead, Write};
use verify::families::Goal;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut lines = io::stdin().lock().lines();
    let goals: Vec<Goal> = serde_json::from_str(&lines.next().ok_or("missing input")??)?;
    if !(1..=64).contains(&goals.len()) {
        return Err("invalid count".into());
    }
    let prepared: Vec<_> = goals.iter().map(Goal::prepare).collect();
    let mut out = io::stdout().lock();
    for line in lines {
        let requests: Vec<(usize, Vec<Q>)> = serde_json::from_str(&line?)?;
        let flags: Vec<_> = requests
            .iter()
            .map(|(i, c)| {
                prepared
                    .get(*i)
                    .and_then(Option::as_ref)
                    .is_some_and(|p| p.accepts(c))
            })
            .collect();
        writeln!(out, "{}", serde_json::to_string(&flags)?)?;
        out.flush()?;
    }
    Ok(())
}
