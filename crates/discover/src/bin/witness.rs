//! Interactive order selection. No input descriptions or test files are needed.
use discover::generalize::witness::{POLICIES, Search, select};
use std::io::{self, BufRead, Write};
fn main() -> discover::Result<()> {
    let mut lines = io::stdin().lock().lines();
    let init = lines.next().ok_or("missing setup")??;
    let mut out = io::stdout().lock();
    if std::env::args().nth(1).as_deref() == Some("select") {
        let costs: Vec<[u16; 7]> = serde_json::from_str(&init)?;
        writeln!(
            out,
            "{}",
            serde_json::to_string(&select(&costs).ok_or("invalid costs")?)?
        )?;
        return Ok(());
    }
    let pools: Vec<Vec<Vec<i16>>> = serde_json::from_str(&init)?;
    if !(1..=64).contains(&pools.len()) {
        return Err("batch size".into());
    }
    let mut jobs = pools
        .iter()
        .flat_map(|p| POLICIES.map(|policy| Search::new(p, policy)))
        .collect::<Option<Vec<_>>>()
        .ok_or("invalid pool")?;
    for _ in 0..96 {
        let ids: Vec<_> = jobs.iter_mut().map(Search::choose).collect();
        writeln!(out, "{}", serde_json::to_string(&ids)?)?;
        out.flush()?;
        if ids.iter().all(Option::is_none) {
            break;
        }
        let scores: Vec<Option<u32>> =
            serde_json::from_str(&lines.next().ok_or("missing scores")??)?;
        if jobs.len() != scores.len() {
            return Err("missing job".into());
        }
        for ((job, id), score) in jobs.iter_mut().zip(ids).zip(scores) {
            match (id, score) {
                (Some(_), Some(n)) => job.feedback(n).ok_or("unsolicited feedback")?,
                (None, None) => {}
                _ => return Err("invalid reply".into()),
            }
        }
    }
    Ok(())
}
