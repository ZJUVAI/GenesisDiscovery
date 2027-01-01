//! Offline search. The caller supplies observations and normalized statements.
use discover::generalize::series::{Observation, infer, search};
use rayon::prelude::*;
use std::{collections::BTreeMap, io::Read};
use verify::series::Series;
fn main() -> discover::Result<()> {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input)?;
    match std::env::args().nth(1).as_deref() {
        Some("fit") => {
            let data: Vec<Observation> = serde_json::from_str(&input)?;
            let f = infer(&data).ok_or("no unique verified fit, check samples or supply more")?;
            println!("{}", serde_json::to_string(&f)?);
        }
        Some("expand") => {
            let (laws, points): (Vec<verify::series::Family>, Vec<num_rational::BigRational>) =
                serde_json::from_str(&input)?;
            let goals: BTreeMap<_, _> = discover::generalize::series::expand(&laws, &points)
                .into_iter()
                .enumerate()
                .map(|(i, s)| (i.to_string(), s))
                .collect();
            println!("{}", serde_json::to_string(&goals)?);
        }
        Some("reuse") => {
            use verify::series::{Combination, Family};
            let (laws, goals): ([Family; 2], BTreeMap<String, Combination>) =
                serde_json::from_str(&input)?;
            let results: BTreeMap<_, _> = goals
                .iter()
                .map(|(k, s)| (k, discover::generalize::series::reuse(s, &laws)))
                .collect();
            println!("{}", serde_json::to_string(&results)?);
        }
        Some("groups") => {
            let goals: BTreeMap<String, Series> = serde_json::from_str(&input)?;
            println!(
                "{}",
                serde_json::to_string(&discover::generalize::series::groups(&goals))?
            );
        }
        Some("search") => {
            let goals: BTreeMap<String, Series> = serde_json::from_str(&input)?;
            let pool = rayon::ThreadPoolBuilder::new().num_threads(8).build()?;
            let results: BTreeMap<_, _> =
                pool.install(|| goals.par_iter().map(|(k, s)| (k, search(s))).collect());
            println!("{}", serde_json::to_string(&results)?);
        }
        _ => return Err("use fit, groups, expand, reuse or search".into()),
    }
    Ok(())
}
