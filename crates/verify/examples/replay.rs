//! Standalone replay. The caller supplies the expected statement separately.
use expr::{
    analysis::Limit,
    logic::{Lower, Statement},
    objects::{Gram, Identity},
};
use std::{env, fs};
use verify::{
    Problem,
    logic::{Certificate, KernelProfile},
    optimum::Optimum,
    partition::{Partition, Verdict},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let mode = args.next().ok_or("missing replay mode")?;
    let goal = fs::read(args.next().ok_or("missing statement")?)?;
    let proof = fs::read(args.next().ok_or("missing certificate")?)?;
    let profile = match mode.as_str() {
        "identity" => {
            let s: Identity = serde_json::from_slice(&goal)?;
            let c: Certificate = serde_json::from_slice(&proof)?;
            let profile = c
                .check_profile(&s.statement().ok_or("invalid source")?)
                .ok_or("invalid identity")?;
            println!("proved");
            profile
        }
        "gram" => {
            let m: Gram = serde_json::from_slice(&goal)?;
            let c: Certificate = serde_json::from_slice(&proof)?;
            let profile = c
                .check_profile(&m.statement().ok_or("invalid source")?)
                .ok_or("invalid matrix proof")?;
            println!("proved");
            profile
        }
        "limit" => {
            let s: Limit = serde_json::from_slice(&goal)?;
            let c: verify::analysis::LimitProof = serde_json::from_slice(&proof)?;
            let profile = c.check_profile(&s).ok_or("invalid limit")?;
            println!("proved");
            profile
        }
        "eliminate" => {
            let s: Statement = serde_json::from_slice(&goal)?;
            let g = verify::logic::Goal::new(&s).ok_or("invalid statement")?;
            let output: expr::logic::Formula = serde_json::from_slice(&proof)?;
            if verify::real::eliminate(&g).as_ref() != Some(&output) {
                return Err("invalid elimination".into());
            }
            println!("checked");
            KernelProfile::RealClosedField
        }
        "real" | "logic" => {
            let s: Statement = serde_json::from_slice(&goal)?;
            let c: Certificate = serde_json::from_slice(&proof)?;
            let profile = c.check_profile(&s).ok_or("invalid derivation")?;
            println!("proved");
            profile
        }
        "optimum" => {
            let p: Problem = serde_json::from_slice(&goal)?;
            let c: Optimum = serde_json::from_slice(&proof)?;
            let (status, profile) = c.check_profile(&p).ok_or("invalid optimum")?;
            println!("{status:?}");
            profile
        }
        "cells" => {
            let p: Problem = serde_json::from_slice(&goal)?;
            let c: Partition = serde_json::from_slice(&proof)?;
            match c.check(&p).ok_or("invalid partition")? {
                Verdict::Valid => println!("proved"),
                Verdict::Refuted(i) => println!("disproved on cell {i}"),
                Verdict::Undefined(i) => println!("undefined on cell {i}"),
            }
            KernelProfile::RealClosedField
        }
        _ => return Err("invalid replay mode".into()),
    };
    eprintln!("{}", serde_json::json!({"kernel_profile":profile}));
    Ok(())
}
