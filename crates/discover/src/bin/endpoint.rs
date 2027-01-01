use discover::generalize::shifted_wz::endpoint::{choose, learn};
use num_rational::BigRational as Q;
use verify::shifted_wz::endpoint::Parent;
fn main() -> discover::Result<()> {
    let (p, cases): (Parent, Vec<(Q, u32)>) = serde_json::from_reader(std::io::stdin().lock())?;
    let law = learn(&p).ok_or("no monotone score")?;
    let answers: Vec<_> = cases.iter().map(|(x, b)| choose(&law, x, *b)).collect();
    serde_json::to_writer(std::io::stdout().lock(), &(law, answers))?;
    Ok(())
}
