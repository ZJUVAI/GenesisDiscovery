//! Check a feasible equality point for A >= k B with B strictly positive.
use expr::parse;
use num_rational::BigRational as Q;
use num_traits::Zero;
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    variables: Vec<String>,
    premises: Vec<String>,
    left: String,
    right: String,
    coefficient: u32,
    point: Vec<i64>,
}
fn check(t: Input) -> Option<bool> {
    if t.variables.len() != t.point.len() || t.point.len() > 12 {
        return None;
    }
    let env: BTreeMap<_, _> = t
        .variables
        .iter()
        .cloned()
        .zip(t.point.into_iter().map(|x| Q::from_integer(x.into())))
        .collect();
    if env.len() != t.variables.len() {
        return None;
    }
    let value = |s: &str| parse(s).ok()?.eval_rational(&env).ok();
    for s in t.premises {
        if value(&s)? < Q::zero() {
            return None;
        }
    }
    let b = value(&t.right)?;
    Some(b > Q::zero() && value(&t.left)? == Q::from_integer(t.coefficient.into()) * b)
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::from_str(&line?).ok().and_then(check) == Some(true)
        );
    }
    Ok(())
}
