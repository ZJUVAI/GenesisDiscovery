//! Single isolated state elimination. No file or benchmark input.
fn main() -> discover::Result<()> {
    let task = serde_json::from_reader(std::io::stdin().lock())?;
    let out = discover::generalize::state::search(task).ok_or("invalid task or parent")?;
    serde_json::to_writer(std::io::stdout().lock(), &out)?;
    Ok(())
}
