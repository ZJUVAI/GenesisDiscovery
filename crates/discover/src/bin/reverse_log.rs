//! Expand a checked pair of antiderivatives at several rational points.
use discover::generalize::binomial_log::{fit, reverse};
use num_rational::BigRational as Q;
fn main() -> discover::Result<()> {
    let mut output = vec![];
    for h in 1..=12 {
        let p = fit(h).ok_or("primitive")?;
        for k in [2 * h + 1, 2 * h + 2, 2 * h + 3] {
            let r = Q::new(1.into(), k.into());
            let goals = reverse(h, &r, &p).ok_or("reverse")?;
            output.push((h, k, goals, p.clone()));
        }
    }
    serde_json::to_writer(std::io::stdout().lock(), &output)?;
    Ok(())
}
