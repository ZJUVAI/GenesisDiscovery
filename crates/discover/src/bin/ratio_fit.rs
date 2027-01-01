//! Receive normalized adjacent values in the order requested by the learner.
use discover::generalize::{ratio_fit::Fit, sampling::Order};
use num_rational::BigRational as Q;
use std::io::{self, BufRead, Write};

fn main() -> discover::Result<()> {
    let mut input = io::stdin().lock().lines();
    let (order, anchors): (Order, Vec<Q>) = serde_json::from_str(&input.next().ok_or("setup")??)?;
    if !(1..=64).contains(&anchors.len()) {
        return Err("bad batch".into());
    }
    let mut fits = anchors
        .into_iter()
        .map(Fit::new)
        .collect::<Option<Vec<_>>>()
        .ok_or("zero anchor")?;
    let mut out = io::stdout().lock();
    let adaptive = std::env::args().nth(1).as_deref() == Some("adaptive");
    let mut left = vec![order.points(); fits.len()];
    let mut live = vec![true; fits.len()];
    for point in order.points() {
        let mut chosen = vec![point; fits.len()];
        if adaptive {
            for (i, fit) in fits.iter().enumerate() {
                if live[i] {
                    chosen[i] = fit.select(&left[i]).ok_or("no sample")?;
                    left[i].retain(|p| *p != chosen[i]);
                }
            }
            writeln!(out, "{}", serde_json::to_string(&chosen)?)?;
        } else {
            writeln!(out, "{}", serde_json::to_string(&point)?)?;
        }
        out.flush()?;
        let Some(frame) = input.next() else {
            break;
        };
        let values: Vec<Option<[Q; 2]>> = serde_json::from_str(&frame?)?;
        if values.len() != fits.len() {
            return Err("bad length".into());
        }
        let mut result = Vec::new();
        for (i, (fit, v)) in fits.iter_mut().zip(values).enumerate() {
            if !live[i] && v.is_some() {
                return Err("reopened slot".into());
            }
            live[i] = v.is_some();
            result.push(match v {
                Some(x) => Some(fit.observe(chosen[i], x).ok_or("bad observation")?),
                None => None,
            });
        }
        writeln!(out, "{}", serde_json::to_string(&result)?)?;
        out.flush()?;
    }
    Ok(())
}
