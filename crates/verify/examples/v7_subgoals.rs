//! Check the saved PCF runner certificates without the solver or the runner.
use serde::Deserialize;
use std::{collections::BTreeMap, fs};
use verify::{PcfGoal, PcfProofCert};

#[derive(Deserialize)]
struct Record {
    id: String,
    goal: PcfGoal,
    proof: Option<PcfProofCert>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let inputs: Vec<Record> =
        serde_json::from_str(&fs::read_to_string(args.next().ok_or("missing goals")?)?)?;
    let mut goals = BTreeMap::new();
    for x in inputs {
        assert!(goals.insert(x.id, x.goal).is_none());
    }
    assert_eq!(goals.len(), 20);
    for line in fs::read_to_string(args.next().ok_or("missing results")?)?.lines() {
        let row: Record = serde_json::from_str(line)?;
        let goal = goals
            .remove(&row.id)
            .ok_or("unknown or repeated input ID")?;
        assert_eq!(goal, row.goal);
        goal.check_proof(&row.proof.ok_or("missing proof")?)
            .map_err(|_| "invalid proof")?;
        println!("{} proved", row.id);
    }
    let expected: Vec<_> = (0..10)
        .filter(|i| *i != 1)
        .map(|i| format!("{i}-transport"))
        .collect();
    assert_eq!(goals.into_keys().collect::<Vec<_>>(), expected);
    Ok(())
}
