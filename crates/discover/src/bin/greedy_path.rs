use discover::generalize::shifted_wz::endpoint::policy;
use verify::shifted_wz::endpoint::{Parent, Rule};
fn main() -> discover::Result<()> {
    let (parent, rule): (Parent, Rule) = serde_json::from_reader(std::io::stdin().lock())?;
    let p = policy(&parent, &rule).ok_or("no policy")?;
    serde_json::to_writer(std::io::stdout().lock(), &p)?;
    Ok(())
}
