use verify::window::Window;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (s, p): (_, Window) = serde_json::from_reader(std::io::stdin().lock())?;
    p.check(&s).ok_or("invalid window")?;
    Ok(())
}
