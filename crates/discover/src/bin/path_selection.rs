//! Choose endpoints for all prefixes of a batch of zeta orders.
use discover::generalize::wz_path::select;
use verify::wz_path::{Parent, Ratio};
fn main() -> discover::Result<()> {
    let (parent, law, budgets): (Parent, Ratio, Vec<usize>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    if budgets.len() > 128 {
        return Err("too many budgets".into());
    }
    let choices = budgets
        .into_iter()
        .map(|b| select(&parent, &law, b, 6))
        .collect::<Option<Vec<_>>>()
        .ok_or("invalid selection")?;
    serde_json::to_writer(std::io::stdout().lock(), &choices)?;
    Ok(())
}
