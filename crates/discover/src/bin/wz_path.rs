fn main() -> discover::Result<()> {
    let (p, budgets, d): (verify::wz_path::Parent, Vec<usize>, usize) =
        serde_json::from_reader(std::io::stdin().lock())?;
    if budgets.len() > 16 {
        return Err("too many budgets".into());
    }
    let rows = budgets
        .into_iter()
        .map(|b| discover::generalize::wz_path::search(&p, b, d))
        .collect::<Option<Vec<_>>>();
    serde_json::to_writer(std::io::stdout().lock(), &rows)?;
    Ok(())
}
