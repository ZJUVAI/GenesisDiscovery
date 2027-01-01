//! Independently replay inputs, fitted law and requested specializations.
use std::{env, fs};
use verify::{
    recurrence::Identity,
    state_law::{Law, Pencil},
};
#[derive(serde::Deserialize)]
struct Record {
    samples: Vec<Identity>,
    attempts: Vec<Option<Law>>,
    proof: Option<Law>,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    let [_, input, cert, points @ ..] = args.as_slice() else {
        return Err("use input proof [points]".into());
    };
    let system: Pencil = serde_json::from_slice(&fs::read(input)?)?;
    if points.first().is_some_and(|s| s == "profile") {
        let w: verify::observations::Profile = serde_json::from_slice(&fs::read(cert)?)?;
        w.check(&system).ok_or("invalid profile")?;
        println!("{}", serde_json::to_string(&(w.count, w.exceptions))?);
        return Ok(());
    }
    if points.first().is_some_and(|s| s == "minimum") {
        let w: verify::state_law::Minimum = serde_json::from_slice(&fs::read(cert)?)?;
        w.check(&system).ok_or("invalid minimum")?;
        println!("{}", w.count);
        return Ok(());
    }
    if let [mode, n, k] = points
        && mode == "ambiguity"
    {
        let w: verify::state_law::Ambiguity = serde_json::from_slice(&fs::read(cert)?)?;
        w.check(&system, n.parse()?, k.parse()?)
            .ok_or("invalid counterexample")?;
        return Ok(());
    }
    if points.first().is_some_and(|s| s == "check") {
        let law: Law = serde_json::from_slice(&fs::read(cert)?)?;
        law.check(&system).ok_or("invalid law")?;
        return Ok(());
    }
    let record: Record = serde_json::from_slice(&fs::read(cert)?)?;
    if !(1..=16).contains(&record.samples.len()) || record.attempts.len() != record.samples.len() {
        return Err("invalid record".into());
    }
    for (i, w) in record.samples.iter().enumerate() {
        let m = system.specialize(i as i64).ok_or("invalid parameter")?;
        w.check(&m).ok_or("invalid sample")?;
        if i + 1 < record.samples.len()
            && record.attempts[i]
                .as_ref()
                .is_some_and(|a| a.check(&system).is_some())
        {
            return Err("invalid failure log".into());
        }
    }
    let law = record.proof.ok_or("missing law")?;
    if record.attempts.last() != Some(&Some(law.clone())) {
        return Err("invalid final attempt".into());
    }
    law.check(&system).ok_or("invalid law")?;
    let mut values = vec![];
    for x in points {
        values.push(law.instance(&system, x.parse()?));
    }
    println!("{}", serde_json::to_string(&values)?);
    Ok(())
}
