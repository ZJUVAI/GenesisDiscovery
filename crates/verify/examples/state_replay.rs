//! Read the task and its proposed identity from separate files.
use std::{env, fs};
use verify::recurrence::{Identity, Matrix};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    let [_, input, proof] = args.as_slice() else {
        return Err("expected input and proof".into());
    };
    let m: Matrix = serde_json::from_slice(&fs::read(input)?)?;
    let w: Identity = serde_json::from_slice(&fs::read(proof)?)?;
    w.check(&m).ok_or("invalid recurrence")?;
    Ok(())
}
