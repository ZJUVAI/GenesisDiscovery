//! Check both conclusions and require rejection of damaged certificates.
use discover::generalize::{correction::Ratio, correction_proof::quadratic};
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let law: Ratio = serde_json::from_str(&line?)?;
        let proofs = quadratic(&law)?;
        for (p, c) in &proofs {
            verify::verify_proof(p, c, expr::PolyLimits::default())?;
            let mut bad = c.clone();
            bad.steps[1] = verify::L0Rule::ConstZero;
            if verify::verify_proof(p, &bad, expr::PolyLimits::default()).is_ok() {
                return Err("lost change equation".into());
            }
        }
        println!("{}", serde_json::to_string(&proofs)?);
    }
    Ok(())
}
