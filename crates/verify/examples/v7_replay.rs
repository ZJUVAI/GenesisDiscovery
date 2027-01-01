use std::{env, error::Error, fs};
use verify::pcf::equality::{Batch, Formula, replay};
fn read<T: serde::de::DeserializeOwned>(path: Option<String>) -> Result<T, Box<dyn Error>> {
    let path = path.ok_or("expected claims.json and proof.json")?;
    if fs::metadata(&path)?.len() > 16_777_216 {
        return Err("oversize input".into());
    }
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}
fn main() -> Result<(), Box<dyn Error>> {
    let mut args = env::args().skip(1);
    let claims: Vec<Formula> = read(args.next())?;
    let proof: Batch = read(args.next())?;
    if args.next().is_some()
        || claims.is_empty()
        || claims.len() > 1024
        || claims
            .iter()
            .enumerate()
            .any(|(i, row)| claims[..i].contains(row))
    {
        return Err("expected a nonempty batch of unique claims and exactly two inputs".into());
    }
    let marks = replay(&claims, &proof).ok_or("invalid proof")?;
    if marks.len() != claims.len() || marks.iter().any(|ok| !ok) {
        return Err("unproved claim".into());
    }
    for (id, row) in claims.iter().enumerate() {
        println!(
            "{}",
            serde_json::json!({"id":id,"row":row,"level":"proved"})
        );
    }
    Ok(())
}
