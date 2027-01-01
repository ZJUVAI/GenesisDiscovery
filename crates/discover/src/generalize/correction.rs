//! Learn a correction to a verified parent from anonymous polynomial inputs.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub type Row = [i64; 21];

#[derive(Clone, Deserialize)]
pub struct Example {
    pub inputs: Vec<Row>,
    pub change: Option<Row>,
}

#[derive(Serialize, Deserialize)]
pub struct Law {
    pub terms: Vec<(usize, usize, i64)>,
    pub prediction: Row,
}

fn product(a: &Row, b: &Row) -> Option<Row> {
    let mut c = [0_i64; 21];
    let mut degrees = vec![];
    for d in 0..=5 {
        for x in 0..=d {
            degrees.push((d, x));
        }
    }
    for (i, &u) in a.iter().enumerate() {
        for (j, &v) in b.iter().enumerate() {
            if u != 0 && v != 0 {
                let d = degrees[i].0 + degrees[j].0;
                let k = d * (d + 1) / 2 + degrees[i].1 + degrees[j].1;
                let z = c.get_mut(k)?;
                *z = z.checked_add(u.checked_mul(v)?)?;
            }
        }
    }
    Some(c)
}

fn subtract(a: &Row, b: &Row) -> Option<Row> {
    let mut c = *a;
    for (v, &t) in c.iter_mut().zip(b) {
        *v = v.checked_sub(t)?;
    }
    Some(c)
}

pub fn infer(examples: &[Example]) -> Option<Law> {
    search(examples, &[1, -1, 2, -2, 3, -3, 6, -6])
}

#[derive(Serialize, Deserialize)]
pub struct Ratio {
    pub column: usize,
    pub factor: i64,
    pub numerator: Law,
    pub prediction: Row,
}

/// Search for a denominator that is constant in each polynomial ring.
/// Scale the training values and require exact division on the prediction.
pub fn rational(examples: &[Example]) -> Option<Ratio> {
    let test = examples.last()?;
    let w = test.inputs.len();
    if !(1..=32).contains(&w)
        || !(3..=17).contains(&examples.len())
        || examples.iter().any(|e| e.inputs.len() != w)
    {
        return None;
    }
    let coefficients = [1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8];
    for column in 0..w {
        if examples
            .iter()
            .any(|e| e.inputs[column][0] == 0 || e.inputs[column][1..].iter().any(|&x| x != 0))
        {
            continue;
        }
        for factor in 1_i64..=8 {
            let mut data = examples.to_vec();
            for e in &mut data {
                if let Some(v) = &mut e.change {
                    for x in v {
                        *x = x.checked_mul(e.inputs[column][0])?.checked_mul(factor)?;
                    }
                }
            }
            if let Some(numerator) = search(&data, &coefficients) {
                let divisor = test.inputs[column][0].checked_mul(factor)?;
                let mut prediction = numerator.prediction;
                if prediction.iter().any(|x| x.checked_rem(divisor) != Some(0)) {
                    continue;
                }
                for x in &mut prediction {
                    *x = x.checked_div(divisor)?;
                }
                return Some(Ratio {
                    column,
                    factor,
                    numerator,
                    prediction,
                });
            }
        }
    }
    None
}

fn search(examples: &[Example], multipliers: &[i64]) -> Option<Law> {
    let (test, train) = examples.split_last()?;
    let w = test.inputs.len();
    if !(1..=32).contains(&w)
        || !(2..=16).contains(&train.len())
        || test.change.is_some()
        || examples.iter().any(|e| e.inputs.len() != w)
    {
        return None;
    }
    let target = train.iter().map(|e| e.change).collect::<Option<Vec<_>>>()?;
    let mut seen = BTreeMap::new();
    let mut pair = None;
    for i in 0..w {
        for j in i..w {
            let Some(rows) = examples
                .iter()
                .map(|e| product(&e.inputs[i], &e.inputs[j]))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            for &k in multipliers {
                let mut scaled = rows.clone();
                for x in scaled.iter_mut().flatten() {
                    *x = x.checked_mul(k)?;
                }
                let prediction = scaled.pop()?;
                let term = (i, j, k);
                if scaled == target {
                    return Some(Law {
                        terms: vec![term],
                        prediction,
                    });
                }
                if pair.is_none() {
                    let diff = target
                        .iter()
                        .zip(&scaled)
                        .map(|(a, b)| subtract(a, b))
                        .collect::<Option<Vec<_>>>()?;
                    if let Some(&(prev, other)) = seen.get(&diff) {
                        pair = Some(Law {
                            terms: vec![prev, term],
                            prediction: subtract(&prediction, &subtract(&[0; 21], &other)?)?,
                        });
                    }
                    seen.entry(scaled).or_insert((term, prediction));
                }
            }
        }
    }
    pair
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unseen_cross_term() -> crate::Result<()> {
        let v = |x| {
            let mut row = [0; 21];
            row[0] = x;
            row
        };
        let mut data: Vec<_> = (1..=5)
            .map(|x| Example {
                inputs: vec![v(1), v(x)],
                change: (x < 5).then(|| v(2 * x * x - 3)),
            })
            .collect();
        assert_eq!(infer(&data).ok_or("law")?.prediction, v(47));
        data[4].change = Some(v(47));
        assert!(infer(&data).is_none());
        assert!(product(&v(i64::MAX), &v(2)).is_none());
        Ok(())
    }
}
