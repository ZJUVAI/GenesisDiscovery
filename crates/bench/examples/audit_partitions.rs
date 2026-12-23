//! Audit the univariate decision procedure without reading expected answers.
use expr::parse_relation;
use serde::Deserialize;
use std::{collections::BTreeMap, env, fs};
use verify::{
    Problem,
    partition::{Partition, Verdict},
};

#[derive(Deserialize)]
struct Input {
    id: String,
    task: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut totals = BTreeMap::<_, usize>::new();
    let mut rows = BTreeMap::new();
    for entry in fs::read_dir(env::args_os().nth(1).ok_or("missing input directory")?)? {
        let path = entry?.path();
        if path.extension().is_none_or(|e| e != "jsonl")
            || path.file_stem().is_some_and(|s| s == "suite3_constants")
        {
            continue;
        }
        for line in fs::read_to_string(&path)?
            .lines()
            .filter(|s| !s.trim().is_empty())
        {
            let i: Input = serde_json::from_str(line)?;
            if i.variables.len() != 1 || !matches!(i.task.as_str(), "prove" | "disprove" | "equiv")
            {
                continue;
            }
            let p = Problem {
                variables: i.variables,
                assumptions: i
                    .assumptions
                    .iter()
                    .map(|s| parse_relation(s))
                    .collect::<Result<_, _>>()?,
                goal: parse_relation(&i.goal)?,
            };
            let (outcome, cert) = if let Some((cert, v)) = prover::partition::decide(&p) {
                let c: Partition = serde_json::from_slice(&serde_json::to_vec(&cert)?)?;
                if c.check(&p).as_ref() != Some(&v) {
                    return Err(format!("replay failed for {}", i.id).into());
                }
                let status = match v {
                    Verdict::Valid => "proved",
                    Verdict::Refuted(_) => "disproved",
                    Verdict::Undefined(_) => "undefined",
                };
                (status, Some(c))
            } else {
                ("unsupported_or_budget", None)
            };
            *totals.entry(outcome).or_default() += 1;
            let key = format!("{}/{}", path.display(), i.id);
            if rows
                .insert(
                    key,
                    serde_json::json!({"outcome":outcome,"certificate":cert}),
                )
                .is_some()
            {
                return Err("duplicate id".into());
            }
        }
    }
    println!("{}", serde_json::json!({"totals":totals,"rows":rows}));
    Ok(())
}
