use verify::window::{Recovery, Schedule};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (s, p): (Schedule, Recovery) = serde_json::from_reader(std::io::stdin().lock())?;
    p.check(&s).ok_or("invalid recovery")?;
    println!("{}", p.count);
    Ok(())
}
