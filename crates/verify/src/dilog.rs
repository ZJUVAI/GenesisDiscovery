//! Replay cancellations of real dilogarithms at signed powers of a
//! quadratic number. See tools/v9/DILOG.md for the analytic identities.
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn small(v: &Q) -> bool {
    v.denom().is_positive() && v.numer().bits().max(v.denom().bits()) <= 128
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub scale: Q,
    pub weights: [Q; 2],
    pub multiple: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Rule {
    Reflection(u8, u8),
    Landen(u8, u8),
    Duplicate(u8),
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub log_power: u8,
    pub steps: Vec<(Rule, Q)>,
}

impl Proof {
    pub fn check(&self, g: &Goal) -> Option<()> {
        let s = &g.scale;
        let c = self.log_power;
        if !g.weights.iter().chain([s, &g.multiple]).all(small)
            || !s.is_positive()
            || s >= &q(2)
            || g.weights[1].is_zero()
            || g.multiple.is_zero()
            || !(1..=12).contains(&c)
            || self.steps.len() > 48
        {
            return None;
        }
        // Represent x^i by a+b*x modulo x²+s*x−1.
        let mut powers = vec![(q(1), q(0))];
        for i in 0..=12 {
            let (a, b) = &powers[i];
            powers.push((b.clone(), a - b * s));
        }
        let sum = |i: u8, j: u8| {
            let (a, b) = &powers[usize::from(i)];
            let (d, e) = &powers[usize::from(j)];
            (a + d, b + e)
        };
        if sum(c, c + 1) != (q(1), -q(1)) {
            return None;
        }
        let [a, b] = &g.weights;
        let scale = s * b;
        let mut pi = -&scale / q(4) - &g.multiple;
        let mut log = &scale * q(c.into()) - q(2) * a;
        let mut terms = BTreeMap::from([(1i16, scale.clone()), (-1, -scale)]);
        for (rule, v) in &self.steps {
            if !small(v) || v.is_zero() {
                return None;
            }
            let mut add = |i: i16, r: Q| *terms.entry(i).or_default() += v * r;
            match *rule {
                Rule::Duplicate(i) if (1..=6).contains(&i) => {
                    let n = i16::from(i);
                    add(n, q(1));
                    add(-n, q(1));
                    add(2 * n, -q(1) / q(2));
                }
                Rule::Reflection(i, j) | Rule::Landen(i, j)
                    if (1..=12).contains(&i) && (1..=12).contains(&j) =>
                {
                    if sum(i, j) != (q(1), q(0)) {
                        return None;
                    }
                    add(i.into(), q(1));
                    if matches!(rule, Rule::Reflection(..)) {
                        add(j.into(), q(1));
                        pi -= v / q(6);
                        log += v * q(i64::from(i) * i64::from(j));
                    } else {
                        if i <= j {
                            return None;
                        }
                        add(-i16::from(i - j), q(1));
                        log += v * q(i64::from(j).pow(2)) / q(2);
                    }
                }
                _ => return None,
            }
        }
        (pi.is_zero() && log.is_zero() && terms.values().all(Zero::is_zero)).then_some(())
    }
}
