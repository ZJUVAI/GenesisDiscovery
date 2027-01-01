//! Weight-three reductions on the negative real interval. See HARMONIC.md.
use super::{
    Q, Sum,
    hyperbolic::{self, argument, logs},
    q, small,
};
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Zeta,
    Trilog(Q),
    DilogLog(Q, u32),
    PiLog(u32),
    Logs([u32; 3]),
}
pub type Row = BTreeMap<Term, Q>;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Rule {
    Alternating,
    Three(Q),
    Duplicate(Q),
    Lift(hyperbolic::Rule, Q),
}

fn add(row: &mut Row, key: Term, c: Q) {
    *row.entry(key).or_default() += c;
}

fn triple(row: &mut Row, x: &Q, y: &Q, c: Q) -> Option<()> {
    let ys = logs(y.clone())?;
    for (p, i) in logs(x.clone())? {
        for &(r, j) in &ys {
            for &(t, k) in &ys {
                let mut primes = [p, r, t];
                primes.sort();
                add(row, Term::Logs(primes), q(i * j * k) * &c);
            }
        }
    }
    Some(())
}

impl Rule {
    pub fn terms(&self) -> Option<Row> {
        let mut row = Row::new();
        match self {
            Self::Alternating => {
                add(&mut row, Term::Trilog(q(-1)), q(1));
                add(&mut row, Term::Zeta, q(3) / q(4));
            }
            Self::Duplicate(x) if argument(x) => {
                add(&mut row, Term::Trilog(x.clone()), q(1));
                add(&mut row, Term::Trilog(-x), q(1));
                add(&mut row, Term::Trilog(x * x), -q(1) / q(4));
            }
            Self::Three(x) if argument(x) && x * q(2) <= q(1) => {
                let y = q(1) - x;
                for v in [x.clone(), y.clone(), -x / &y] {
                    add(&mut row, Term::Trilog(v), q(1));
                }
                add(&mut row, Term::Zeta, -q(1));
                for (p, i) in logs(y.clone())? {
                    add(&mut row, Term::PiLog(p), -q(i) / q(6));
                }
                triple(&mut row, x, &y, q(1) / q(2))?;
                triple(&mut row, &y, &y, -q(1) / q(6))?;
            }
            Self::Lift(rule, x) if argument(x) => {
                let base = rule.terms()?;
                for (p, i) in logs(x.clone())? {
                    for (term, v) in &base {
                        let key = match term {
                            hyperbolic::Term::Dilog(t) => Term::DilogLog(t.clone(), p),
                            hyperbolic::Term::LogProduct(a, b) => {
                                let mut primes = [*a, *b, p];
                                primes.sort();
                                Term::Logs(primes)
                            }
                            hyperbolic::Term::PiSquared => Term::PiLog(p),
                        };
                        add(&mut row, key, q(i) * v);
                    }
                }
            }
            _ => return None,
        }
        Some(row)
    }
}

pub fn terms(s: &Sum, u: &Q) -> Option<Row> {
    let [a, h, j, b] = &s.weights;
    if !argument(u)
        || !s.inverse
        || !s.inverse_square
        || s.power != 1
        || s.target != "zeta3"
        || !h.is_zero()
        || !j.is_zero()
        || s.z <= -q(1)
        || q(4) * u * &s.z != -(q(1) - u).pow(2)
    {
        return None;
    }
    let mut row = Row::new();
    let r = (q(1) - u) / (q(1) + u);
    let c = a + b;
    add(&mut row, Term::Zeta, -q(2) * &c - &s.multiple);
    add(&mut row, Term::Trilog(u.clone()), q(2) * &c);
    triple(&mut row, u, u, (&c - r * b) / q(6))?;
    triple(&mut row, &(q(1) - u), u, -&c)?;
    for (p, i) in logs(u.clone())? {
        add(&mut row, Term::DilogLog(u.clone(), p), -q(2 * i) * &c);
    }
    Some(row)
}

pub(super) fn check(s: &Sum, u: &Q, steps: &[(Rule, Q)]) -> Option<()> {
    if steps.len() > 48 {
        return None;
    }
    let mut row = terms(s, u)?;
    for (rule, c) in steps {
        if !small(c) || c.is_zero() {
            return None;
        }
        for (key, v) in rule.terms()? {
            add(&mut row, key, -v * c);
        }
    }
    row.values().all(Zero::is_zero).then_some(())
}
