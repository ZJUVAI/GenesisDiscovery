//! Products with distinct rational zeros isolate each necessary weight.
use expr::{PolyLimits, parse_relation};
use prover::SectionHistory;
use verify::Problem;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn case(n: usize, seed: usize, dense: bool) -> Result<Problem> {
    let mut variables: Vec<_> = (0..n).map(|j| format!("u{j}")).collect();
    variables.rotate_left(seed % n);
    let mut weights = vec![];
    for j in 0..n {
        let w = if j + 1 == n {
            variables[j].clone()
        } else {
            format!(
                "{}-{}*{}",
                variables[j],
                2 + (seed + j) % 4,
                variables[j + 1]
            )
        };
        weights.push(w);
    }
    let mut assumptions = vec![parse_relation("t>=0")?, parse_relation("1-t>=0")?];
    for w in &weights {
        assumptions.push(parse_relation(&format!("{w}>=0"))?);
    }
    for j in 0..(10 - n) {
        let terms = if dense {
            weights
                .iter()
                .enumerate()
                .map(|(i, w)| format!("{}*({w})", 1 + ((i + 1) * (j + 2) + seed + i * i) % 11))
                .collect::<Vec<_>>()
        } else {
            vec![
                variables[j % n].clone(),
                format!("{}*{}", j + 1, variables[(j + 1) % n]),
            ]
        };
        assumptions.push(parse_relation(&format!("{}>=0", terms.join("+")))?);
    }
    let d = n + seed + 1;
    let target = weights
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let factor = (0..n)
                .filter(|&j| j != i)
                .map(|j| format!("({d}*t-{})^2", j + 1))
                .collect::<Vec<_>>()
                .join("*");
            format!("({w})*{factor}")
        })
        .collect::<Vec<_>>()
        .join("+");
    variables.push("t".to_owned());
    Ok(Problem {
        variables,
        assumptions,
        goal: parse_relation(&format!("{target}>=0"))?,
    })
}
fn main() -> Result<()> {
    let outer = match std::env::args().nth(1).as_deref() {
        Some("cold") => 0,
        Some("outer") => 1,
        Some("planes") => 2,
        _ => return Err("arm".into()),
    };
    let mut history = SectionHistory::default();
    let mut records = vec![];
    for n in 3..=5 {
        for dense in [false, true] {
            let mut row = vec![];
            for seed in 0..8 {
                let p = case(n, seed, dense)?;
                let result = if outer == 2 {
                    history.support_planes(&p)
                } else if outer == 1 {
                    history.outer_weights(&p)
                } else {
                    history.solve(&p, false)
                };
                let cost = if let Some((proof, n)) = result {
                    verify::verify_proof(&p, &proof, PolyLimits::default())?;
                    n
                } else {
                    17
                };
                row.push(cost);
            }
            records.push(row);
        }
    }
    println!("{}", serde_json::to_string(&records)?);
    Ok(())
}
