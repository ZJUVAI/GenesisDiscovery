use discover::generalize::shifted_wz::periodic::{fast, fit};
use num_rational::BigRational as Q;
fn main() -> discover::Result<()> {
    let (r, s, values): (u8, u8, Vec<[Q; 2]>) = serde_json::from_reader(std::io::stdin().lock())?;
    let solve = if std::env::args().nth(1).as_deref() == Some("rational") {
        fit
    } else {
        fast
    };
    serde_json::to_writer(std::io::stdout().lock(), &solve(r, s, &values))?;
    Ok(())
}
