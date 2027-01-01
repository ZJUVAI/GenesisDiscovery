use verify::wz_path::{Estimate, Parent, Route};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (parent, cases): (Parent, Vec<(Route, Vec<Estimate>)>) =
        serde_json::from_reader(std::io::stdin().lock())?;
    if cases.is_empty() || cases.len() > 64 {
        return Err("invalid batch".into());
    }
    for (route, estimates) in &cases {
        if parent.enclose(route).as_ref() != Some(estimates) {
            return Err("invalid path proof".into());
        }
    }
    println!("{}", cases.len());
    Ok(())
}
