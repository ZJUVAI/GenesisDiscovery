use verify::{delay::Delay, observation_tree::System};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (s, p): (System, Delay) = serde_json::from_reader(std::io::stdin().lock())?;
    p.check(&s).ok_or("invalid delay proof")?;
    println!("N+{}", p.lag + 1);
    Ok(())
}
