//! Express each sparse rational row in terms of earlier independent rows.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
type Row = BTreeMap<usize, Q>;
fn subtract(x: &mut Row, y: &Row, c: &Q) {
    for (j, v) in y {
        let a = x.entry(*j).or_default();
        *a -= c * v;
        if a.is_zero() {
            x.remove(j);
        }
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut pivots = BTreeMap::<usize, (Row, Row)>::new();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let raw: BTreeMap<usize, String> = serde_json::from_str(&line?)?;
        let mut x = raw
            .into_iter()
            .map(|(k, v)| Ok((k, v.parse::<Q>()?)))
            .collect::<Result<Row, Box<dyn std::error::Error>>>()?;
        x.retain(|_, v| !v.is_zero());
        let mut combo = Row::from([(i, Q::one())]);
        while let Some((&col, c)) = x.first_key_value() {
            if let Some((base, recipe)) = pivots.get(&col) {
                let c = c.clone();
                subtract(&mut x, base, &c);
                subtract(&mut combo, recipe, &c);
            } else {
                let c = c.clone();
                for a in x.values_mut().chain(combo.values_mut()) {
                    *a /= &c
                }
                pivots.insert(col, (std::mem::take(&mut x), std::mem::take(&mut combo)));
                break;
            }
        }
        combo.remove(&i);
        let links: BTreeMap<_, _> = combo
            .into_iter()
            .map(|(j, c)| (j, (-c).to_string()))
            .collect();
        println!("{}", serde_json::to_string(&links)?)
    }
    Ok(())
}
