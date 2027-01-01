use discover::generalize::shifted_wz::periodic::{fit, lower, search};
use num_rational::BigRational as Q;
use std::time::Instant;
fn main() -> discover::Result<()> {
    let (r, s, values, reverse): (u8, u8, Vec<[Q; 2]>, bool) =
        serde_json::from_reader(std::io::stdin().lock())?;
    let mut times = [0; 2];
    let mut result = None;
    for fast in [reverse, !reverse] {
        let start = Instant::now();
        let p = if fast {
            fit(r, s, &values)
        } else {
            search(r, s, &values, 0)
        };
        times[usize::from(fast)] = start.elapsed().as_nanos();
        let encoded = serde_json::to_value(p)?;
        if result
            .replace(encoded.clone())
            .is_some_and(|v| v != encoded)
        {
            return Err("different results".into());
        }
    }
    serde_json::to_writer(std::io::stdout().lock(), &(lower(&values), times, result))?;
    Ok(())
}
