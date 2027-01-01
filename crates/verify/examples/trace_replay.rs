use verify::delay::Trace;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (s, p): (_, Trace) = serde_json::from_reader(std::io::stdin().lock())?;
    p.check(&s).ok_or("invalid release trace")?;
    Ok(())
}
