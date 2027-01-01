//! Check a square of a primitive and a real dilogarithm evaluation.
//! Analytic identities and boundary conditions are in tools/v9/HARMONIC.md.
use super::{Q, Sum, q, small};
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unit {
    /// The positive root of x² + m x = 1 lies in (0,1).
    pub m: u8,
    pub power: u8,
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
    pub unit: Unit,
    pub scale: Q,
    pub value: Q,
    pub steps: Vec<(Rule, Q)>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Pi,
    Log,
    Dilog(bool, u8),
}
pub type Row = BTreeMap<Term, Q>;

impl Unit {
    // Represent a+b*x by (a,b). Bounds give |a|,|b| <= 5^16.
    fn pow(&self, k: u8, inverse: bool) -> Option<(i64, i64)> {
        if !(1..=4).contains(&self.m) || !(1..=16).contains(&k) {
            return None;
        }
        let m = i64::from(self.m);
        let (mut a, mut b) = (1, 0);
        for _ in 0..k {
            (a, b) = if inverse {
                (m * a + b, a)
            } else {
                (b, a - m * b)
            };
        }
        Some((a, b))
    }

    pub fn argument(&self) -> Option<Q> {
        let (a, b) = self.pow(self.power, false)?;
        let (c, d) = self.pow(self.power, true)?;
        let z = q(2 - a - c) / q(4);
        (b + d == 0 && z > q(-1) && z < q(0)).then_some(z)
    }

    /// F = t²/2 + t log(1-exp(-2t)) + pi²/12 - Li₂(exp(-2t))/2.
    pub fn primitive(&self) -> Option<Row> {
        let (a, b) = self.pow(self.power, false)?;
        let j = (1..=16).find(|&i| self.pow(i, false) == Some((1 - a, -b)))?;
        let k = i64::from(self.power);
        Some(Row::from([
            (Term::Pi, q(1) / q(12)),
            (Term::Log, q(k * k - 4 * k * i64::from(j)) / q(8)),
            (Term::Dilog(false, self.power), -q(1) / q(2)),
        ]))
    }

    pub fn terms(&self, rule: &Rule) -> Option<Row> {
        let mut row = Row::new();
        match *rule {
            Rule::Duplicate(i) => {
                self.pow(i, false)?;
                row.insert(Term::Dilog(false, i), q(1));
                row.insert(Term::Dilog(true, i), q(1));
                row.insert(Term::Dilog(false, 2 * i), -q(1) / q(2));
            }
            Rule::Reflection(i, j) | Rule::Landen(i, j) => {
                let (a, b) = self.pow(i, false)?;
                let (c, d) = self.pow(j, false)?;
                if (a + c, b + d) != (1, 0) {
                    return None;
                }
                row.insert(Term::Dilog(false, i), q(1));
                if matches!(rule, Rule::Reflection(..)) {
                    *row.entry(Term::Dilog(false, j)).or_default() += q(1);
                    row.insert(Term::Pi, -q(1) / q(6));
                    row.insert(Term::Log, q(i64::from(i) * i64::from(j)));
                } else {
                    row.insert(Term::Dilog(true, i.checked_sub(j)?), q(1));
                    row.insert(Term::Log, q(i64::from(j).pow(2)) / q(2));
                }
            }
        }
        Some(row)
    }
}

/// Coefficients of r F, r G and t² in D² of the series.
pub fn derivative([v, h, j]: &[Q; 3]) -> [Q; 3] {
    let a = j / q(2);
    let b = h + &a;
    [-q(4) * &a, q(4) * (&a + &b), -q(2) * (v + b)]
}

impl Proof {
    pub fn check(&self, s: &Sum) -> Option<()> {
        if !s.inverse
            || s.inverse_square
            || s.power != 3
            || s.target != "pi4"
            || !s.weights[3].is_zero()
            || self.steps.len() > 48
            || !s
                .weights
                .iter()
                .chain([&s.z, &s.multiple, &self.value, &self.scale])
                .all(small)
            || self.unit.argument()? != s.z
            || s.multiple.is_zero()
            || &self.scale * self.value.pow(2) != s.multiple
        {
            return None;
        }
        let half = &self.scale / q(2);
        if derivative(&std::array::from_fn(|i| s.weights[i].clone())) != [half.clone(), q(0), half]
        {
            return None;
        }
        let mut row = self.unit.primitive()?;
        *row.entry(Term::Pi).or_default() -= &self.value;
        for (rule, c) in &self.steps {
            if !small(c) || c.is_zero() {
                return None;
            }
            for (key, v) in self.unit.terms(rule)? {
                *row.entry(key).or_default() -= c * v;
            }
        }
        row.values().all(Zero::is_zero).then_some(())
    }
}
