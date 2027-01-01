fn main() -> discover::Result<()> {
    let degree: u32 = std::env::args().nth(1).ok_or("expected degree")?.parse()?;
    let answer = discover::generalize::sharp::generate(degree);
    serde_json::to_writer(std::io::stdout().lock(), &answer)?;
    Ok(())
}
