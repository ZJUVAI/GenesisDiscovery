use discover::generalize::shifted_wz::diagonal::crossing;
use num_rational::BigRational as Q;
use num_traits::{One, ToPrimitive};
use verify::shifted_wz::diagonal::Proof;

fn main() -> discover::Result<()> {
    let (p, queries): (Proof, Vec<(Q, u32)>) = serde_json::from_reader(std::io::stdin().lock())?;
    let law = crossing(&p).ok_or("no crossing")?;
    let mut choices = vec![];
    for (x, b) in queries {
        let z = (x + Q::from_integer(b.into())) / (&law.slope + Q::one());
        let n = (z.ceil() - Q::one())
            .min(Q::from_integer(b.into()))
            .to_u32()
            .ok_or("bad index")?;
        choices.push(n);
    }
    serde_json::to_writer(std::io::stdout().lock(), &(law, choices))?;
    Ok(())
}
