fn main() -> discover::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let s = if let [_, dim, degree] = args.as_slice() {
        if dim != "4" {
            return Err("expected dimension 4".into());
        }
        discover::generalize::sharp::four(degree.parse()?).ok_or("failed construction")?
    } else if let [_, degree] = args.as_slice() {
        discover::generalize::window::synthesize(degree.parse()?).ok_or("invalid degree")?
    } else {
        serde_json::from_reader(std::io::stdin().lock())?
    };
    let proof = discover::generalize::window::search(&s);
    serde_json::to_writer(std::io::stdout().lock(), &(s, proof))?;
    Ok(())
}
