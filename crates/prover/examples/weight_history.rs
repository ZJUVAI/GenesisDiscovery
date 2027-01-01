//! Compare ranking hints on fixed synthetic inputs. Test cases never update history.
use expr::{PolyLimits, parse_relation};
use prover::SectionHistory;
use verify::Problem;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn case(i: i32, kind: i32, extra: bool) -> Result<Problem> {
    let (u, v) = if i % 2 == 0 { ("u", "v") } else { ("v", "u") };
    let a = i + 11;
    let x = format!("({u}-{a}*{v})");
    let y = if kind == 2 {
        format!("({u}+{a}*{v})")
    } else {
        v.into()
    };
    let mut assumptions = vec![
        parse_relation("t>=0")?,
        parse_relation("1-t>=0")?,
        parse_relation(&format!("{x}>=0"))?,
        parse_relation(&format!("{y}>=0"))?,
    ];
    if extra {
        for j in 1..=8 {
            let term = match kind {
                0 => format!("{u}+{j}*{v}"),
                1 => format!("{u}-{j}*{v}"),
                _ if j == 1 => u.to_owned(),
                _ => format!("{u}+{}*{v}", if j % 2 == 0 { j } else { -j }),
            };
            assumptions.push(parse_relation(&format!("{term}>=0"))?);
        }
    }
    let b = i + 3;
    let goal = parse_relation(&format!("{x}*({b}*t-1)^2*(t+1)+{y}*({b}*t-2)^2*(2-t)>=0"))?;
    Ok(Problem {
        variables: vec!["u".into(), "v".into(), "t".into()],
        assumptions,
        goal,
    })
}
fn main() -> Result<()> {
    let mut history = SectionHistory::default();
    let mode = std::env::args().nth(1);
    match mode.as_deref() {
        Some("cold" | "outer") => {}
        Some(mode @ ("trained" | "other")) => {
            let p = case(0, if mode == "trained" { 0 } else { 2 }, false)?;
            history.solve(&p, true).ok_or("training failure")?;
        }
        _ => return Err("arm".into()),
    }
    let data = serde_json::to_string(&history)?;
    history = serde_json::from_str(&data)?;
    let mut costs = vec![];
    for kind in 0..3 {
        let mut row = vec![];
        for i in 1..=16 {
            let p = case(i, kind, true)?;
            let result = if mode.as_deref() == Some("outer") {
                history.outer_weights(&p)
            } else {
                history.solve(&p, false)
            };
            let cost = if let Some((c, n)) = result {
                verify::verify_proof(&p, &c, PolyLimits::default())?;
                n
            } else {
                17
            };
            row.push(cost);
        }
        costs.push(row);
    }
    if data != serde_json::to_string(&history)? {
        return Err("test update".into());
    }
    println!("{}", serde_json::to_string(&(history, costs))?);
    Ok(())
}
