use discover::generalize::wz_path::{infer, predict};
fn main() -> discover::Result<()> {
    let (parent, budgets): (verify::wz_path::Parent, Vec<usize>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let law = infer(&parent).ok_or("no verified ratio")?;
    let values = predict(&parent, &law, &budgets).ok_or("invalid request")?;
    serde_json::to_writer(std::io::stdout().lock(), &(law, values))?;
    Ok(())
}
