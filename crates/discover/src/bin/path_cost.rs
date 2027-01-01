//! Each process starts with a parent certificate. Reuse must replay the
//! fitted law before answering any query in the supplied batch.
use discover::generalize::wz_path::{fit_predict, predict, scan};
use verify::wz_path::{Parent, Ratio};
fn main() -> discover::Result<()> {
    let (parent, budgets, law): (Parent, Vec<usize>, Option<Ratio>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let mode = std::env::args().nth(1).ok_or("expected mode")?;
    let results = if mode == "scan" && law.is_none() {
        scan(&parent, &budgets).ok_or("invalid scan")?
    } else {
        match (mode.as_str(), law) {
            ("fit", None) => fit_predict(&parent, &budgets),
            ("reuse", Some(v)) => predict(&parent, &v, &budgets),
            _ => return Err("unexpected rule".into()),
        }
        .ok_or("invalid rule")?
        .into_iter()
        .map(|x| x.0)
        .collect()
    };
    serde_json::to_writer(std::io::stdout().lock(), &results)?;
    Ok(())
}
