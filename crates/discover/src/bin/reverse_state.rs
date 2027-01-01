fn main() -> discover::Result<()> {
    let (s, t) = serde_json::from_reader(std::io::stdin().lock())?;
    serde_json::to_writer(
        std::io::stdout().lock(),
        &discover::generalize::reverse_state::search(&s, &t),
    )?;
    Ok(())
}
