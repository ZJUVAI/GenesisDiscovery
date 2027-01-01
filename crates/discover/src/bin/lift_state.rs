//! Read one polynomial system. Persist every intermediate specialization.
fn main() -> discover::Result<()> {
    if std::env::args().nth(1).as_deref() == Some("profile") {
        let system = serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(
            std::io::stdout().lock(),
            &discover::generalize::observations::profile(&system),
        )?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("minimum") {
        let (system, law) = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::state_law::minimum(&system, &law);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("ambiguity") {
        let (system, start, length) = serde_json::from_reader(std::io::stdin().lock())?;
        let witness = discover::generalize::state_law::ambiguity(&system, start, length);
        serde_json::to_writer(std::io::stdout().lock(), &witness)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("prefix") {
        let (system, proof) = serde_json::from_reader(std::io::stdin().lock())?;
        let child = discover::generalize::state_law::prefix(&system, &proof)
            .ok_or("invalid parent or derived law")?;
        serde_json::to_writer(std::io::stdout().lock(), &child)?;
        return Ok(());
    }
    let system = serde_json::from_reader(std::io::stdin().lock())?;
    let fit = discover::generalize::state_law::fit(&system).ok_or("invalid system or samples")?;
    serde_json::to_writer(std::io::stdout().lock(), &fit)?;
    Ok(())
}
