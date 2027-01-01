fn main() -> discover::Result<()> {
    let s = serde_json::from_reader(std::io::stdin().lock())?;
    serde_json::to_writer(
        std::io::stdout().lock(),
        &discover::generalize::release::search(&s),
    )?;
    Ok(())
}
