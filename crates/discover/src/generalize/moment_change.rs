//! Search for one or two products of power sums over a power sum.
use super::correction_proof::lift;
use expr::{Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Deserialize)]
pub struct Observation {
    pub points: Vec<[i32; 2]>,
    pub value: Q,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Law {
    pub denominator: usize,
    pub terms: Vec<(usize, usize, i8)>,
}

fn features(points: &[[i32; 2]]) -> Option<Vec<Q>> {
    if !(1..=256).contains(&points.len()) {
        return None;
    }
    let mut v = vec![Q::one()];
    for i in 0..=2 {
        for j in 0..=3 {
            v.push(
                points
                    .iter()
                    .map(|&[a, x]| {
                        Q::from_integer(
                            num_bigint::BigInt::from(a).pow(i) * num_bigint::BigInt::from(x).pow(j),
                        )
                    })
                    .sum(),
            );
        }
    }
    Some(v)
}

pub fn fit(data: &[Observation]) -> Option<Law> {
    if !(3..=64).contains(&data.len()) {
        return None;
    }
    let f = data
        .iter()
        .map(|e| features(&e.points))
        .collect::<Option<Vec<_>>>()?;
    let n = f[0].len();
    for denominator in 0..n {
        if f.iter().any(|v| v[denominator].is_zero()) {
            continue;
        }
        let target: Vec<_> = f
            .iter()
            .zip(data)
            .map(|(v, e)| &v[denominator] * &e.value)
            .collect();
        let mut known = BTreeMap::new();
        for i in 0..n {
            for j in i..n {
                for k in [1_i8, -1] {
                    let col: Vec<_> = f
                        .iter()
                        .map(|v| &v[i] * &v[j] * Q::from_integer(k.into()))
                        .collect();
                    let t = (i, j, k);
                    if col == target {
                        return Some(Law {
                            denominator,
                            terms: vec![t],
                        });
                    }
                    let rest: Vec<Q> = target.iter().zip(&col).map(|(a, b)| a - b).collect();
                    if let Some(&u) = known.get(&rest) {
                        return Some(Law {
                            denominator,
                            terms: vec![u, t],
                        });
                    }
                    known.entry(col).or_insert(t);
                }
            }
        }
    }
    None
}

impl Law {
    pub fn predict(&self, points: &[[i32; 2]]) -> Option<Q> {
        let v = features(points)?;
        let d = v.get(self.denominator)?;
        if d.is_zero() {
            return None;
        }
        let mut p = Q::zero();
        for &(i, j, k) in &self.terms {
            p += v.get(i)? * v.get(j)? * Q::from_integer(k.into());
        }
        Some(p / d)
    }

    pub fn proof(&self) -> crate::Result<Vec<(verify::Problem, verify::ProofCert)>> {
        let cap = PolyLimits::default();
        let mut variables = vec!["t".to_string()];
        let mut v = vec![Poly::one()];
        for i in 0..=2 {
            for j in 0..=3 {
                let name = format!("m{i}{j}");
                v.push(Poly::var(&name));
                variables.push(name);
            }
        }
        let mut p = Poly::zero();
        for &(i, j, k) in &self.terms {
            let term = v
                .get(i)
                .ok_or("index")?
                .mul(v.get(j).ok_or("index")?, cap)?;
            p = p.add(&term.scale(&Q::from_integer(k.into())), cap)?;
        }
        let objective = Poly::from_expr(&parse("2*m11*t-m10*t^2-m12")?, cap)?;
        lift(
            &p,
            v.get(self.denominator).ok_or("denominator")?,
            &objective,
            &variables.iter().map(String::as_str).collect::<Vec<_>>(),
        )
    }
}
