//! Compare otherwise identical planner runs. The caller measures process CPU.
use expr::{PolyLimits, parse_relation};
use prover::{
    ProverConfig,
    planner::{Options, prove},
};
use verify::Problem;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let mut opt = Options::default();
    match args.next().as_deref() {
        Some("base") => {
            opt.disabled.insert("sections".into());
        }
        Some("split") => {}
        _ => return Err("arm".into()),
    }
    let goal = args.next().ok_or("missing goal")?;
    let p = Problem {
        variables: vec!["t".into(), "u".into(), "v".into()],
        assumptions: ["t>=0", "1-t>=0", "u>=0", "v>=0"]
            .iter()
            .map(|s| parse_relation(s))
            .collect::<Result<_, _>>()?,
        goal: parse_relation(&goal)?,
    };
    let (proof, stats) = prove(&p, &ProverConfig::default(), &opt);
    let steps = if let Some(c) = proof {
        verify::verify_proof(&p, &c, PolyLimits::default())?;
        Some(c.step_count())
    } else {
        None
    };
    println!("{}", serde_json::to_string(&(steps, stats))?);
    Ok(())
}
