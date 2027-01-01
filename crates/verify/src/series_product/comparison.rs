//! Compare two tails after grouping and adding a rational difference.
//! See PRODUCT_GROUPS.md for the pole and degree bounds.
use super::{
    Q,
    grouping::{Pair, order, orders},
    small,
};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub strides: [u8; 2],
    pub witness: Witness,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Witness {
    Link(Vec<Q>),
    Exclude(Vec<Q>),
}

pub struct Space<'a> {
    pair: &'a Pair,
    strides: [i64; 2],
    factors: [Vec<(i64, i16)>; 2],
    size: usize,
    bound: usize,
}

impl<'a> Space<'a> {
    pub fn new(pair: &'a Pair, steps: [u8; 2]) -> Option<Self> {
        if steps.iter().any(|s| !(1..=16).contains(s)) {
            return None;
        }
        let strides = steps.map(i64::from);
        let mut factors = [Vec::new(), Vec::new()];
        let mut profiles = [BTreeMap::new(), BTreeMap::new()];
        let mut extra = 0;
        let mut denom = 0;
        let mut bound = 0;
        for i in 0..2 {
            let p = &pair[i];
            let v = orders(p)?;
            let d = strides[i];
            let [a, b] = &p.weight;
            if (-12..12).map(|r| order(b, r)).sum::<usize>() != b.degree() {
                return None;
            }
            extra = extra.max(a.degree().saturating_sub(b.degree()));
            denom += b.degree();
            let mut degree = 0;
            for (k, e) in v.into_iter().enumerate() {
                if e == 0 {
                    continue;
                }
                let r = if k == 0 { 12 } else { k as i64 };
                factors[i].push((r, e));
                if e > 0 {
                    degree += e as usize;
                }
                for t in 0..d {
                    profiles[i].insert(Q::new((12 * t + r).into(), (12 * d).into()), e);
                }
            }
            bound += d as usize * (degree + b.degree());
        }
        bound += 2 * denom + extra;
        if profiles[0] != profiles[1]
            || pair[0].rate.pow(steps[0].into()) != pair[1].rate.pow(steps[1].into())
            || bound > 128
        {
            return None;
        }
        Some(Self {
            pair,
            strides,
            factors,
            size: 3 + denom + extra,
            bound,
        })
    }
    pub fn width(&self) -> usize {
        self.size
    }
    pub fn samples(&self) -> usize {
        self.bound + 1
    }

    // Columns are the two normalized block sums and h B(n+1)-B(n)
    // for B=n^k/D(n), where D is the product of the two initial denominators.
    pub fn row(&self, n: usize) -> Option<Vec<Q>> {
        if !(1..=160).contains(&n) {
            return None;
        }
        let n = n as i64;
        let mut row = Vec::new();
        let mut h = Q::one();
        for i in 0..2 {
            let p = &self.pair[i];
            let d = self.strides[i];
            let mut sum = Q::zero();
            h = Q::one();
            for k in d * n..d * (n + 1) {
                sum += &h * p.weight[0].eval_i64(k) / p.weight[1].eval_i64(k);
                h *= &p.rate;
                for &(r, e) in &self.factors[i] {
                    h *= Q::from_integer((12 * k + r).into()).pow(i32::from(e));
                }
            }
            row.push(sum);
        }
        let den = |t| {
            (0..2)
                .map(|i| self.pair[i].weight[1].eval_i64(t * self.strides[i]))
                .product::<Q>()
        };
        let mut x = den(n).recip();
        let mut y = h / den(n + 1);
        for _ in 2..self.size {
            row.push(&y - &x);
            x *= Q::from_integer(n.into());
            y *= Q::from_integer((n + 1).into());
        }
        Some(row)
    }
}

impl Proof {
    pub fn check(&self, g: &Pair) -> Option<()> {
        let s = Space::new(g, self.strides)?;
        match &self.witness {
            Witness::Link(c) => {
                if c.len() != s.width() || !c.iter().all(small) || c[0].is_zero() || c[1].is_zero()
                {
                    return None;
                }
                for j in 1..=s.samples() {
                    if !s
                        .row(j)?
                        .iter()
                        .zip(c)
                        .map(|(a, b)| a * b)
                        .sum::<Q>()
                        .is_zero()
                    {
                        return None;
                    }
                }
                Some(())
            }
            Witness::Exclude(v) => {
                if v.len() > 160 || !v.iter().all(small) {
                    return None;
                }
                let mut z = vec![Q::zero(); s.width()];
                for (i, c) in v.iter().enumerate() {
                    for (x, y) in z.iter_mut().zip(s.row(i + 1)?) {
                        *x += c * y;
                    }
                }
                (z[0].is_zero() != z[1].is_zero() && z[2..].iter().all(Zero::is_zero)).then_some(())
            }
        }
    }
}
