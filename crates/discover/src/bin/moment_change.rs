//! Learn from checked optima and test whether the law admits a square proof.
use discover::generalize::moment_change::{Observation, fit};
use std::io::{self, BufRead, Write};
type Job = (Vec<Observation>, Vec<Vec<[i32; 2]>>);
fn main() -> discover::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let (train, test): Job = serde_json::from_str(&line?)?;
        let law = fit(&train).ok_or("no law")?;
        let predictions: Vec<_> = test.iter().map(|points| law.predict(points)).collect();
        let proofs = law.proof().ok();
        if let Some(items) = &proofs {
            for (p, c) in items {
                verify::verify_proof(p, c, expr::PolyLimits::default())?;
            }
        }
        writeln!(
            out,
            "{}",
            serde_json::to_string(&(law, predictions, proofs))?
        )?;
        out.flush()?;
    }
    Ok(())
}
