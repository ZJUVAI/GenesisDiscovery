use verify::wz_path::{Parent, Ratio};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (parent, law): (Parent, Ratio) = serde_json::from_reader(std::io::stdin().lock())?;
    law.check(&parent).ok_or("invalid ratio")?;
    Ok(())
}
