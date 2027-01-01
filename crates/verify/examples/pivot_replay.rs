use std::{env, fs};
use verify::observation_tree::Tree;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    let [_, goal, proof] = args.as_slice() else {
        return Err("expected system and proof".into());
    };
    let system = serde_json::from_slice(&fs::read(goal)?)?;
    let tree: Tree = serde_json::from_slice(&fs::read(proof)?)?;
    tree.check(&system).ok_or("invalid rank partition")?;
    Ok(())
}
