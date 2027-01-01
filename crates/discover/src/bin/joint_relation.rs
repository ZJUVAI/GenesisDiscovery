//! Fit one rational vector to several identities in two variables.
use expr::parse;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
fn fit(tasks: Vec<Vec<String>>) -> Option<Vec<Q>> {
    let n = tasks.first()?.len();
    if !(2..=48).contains(&n) || tasks.len() > 12 {
        return None;
    }
    let mut rows = vec![];
    for task in tasks {
        if task.len() != n {
            return None;
        }
        let terms = task
            .iter()
            .map(|s| parse(s).ok())
            .collect::<Option<Vec<_>>>()?;
        for i in 0..6 {
            for j in 0..6 {
                let at = BTreeMap::from([
                    ("x".into(), Q::from_integer(i.into())),
                    ("y".into(), Q::from_integer(j.into())),
                ]);
                rows.push(
                    terms
                        .iter()
                        .map(|f| f.eval_rational(&at).ok())
                        .collect::<Option<Vec<_>>>()?,
                );
            }
        }
    }
    let kernel = algebra::rational_nullspace_basis(rows, n)?;
    let row = kernel.iter().find(|r| !r[0].is_zero())?;
    Some(row.iter().map(|v| v / &row[0]).collect())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(fit))?
        );
    }
    Ok(())
}
