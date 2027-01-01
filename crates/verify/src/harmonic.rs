//! Exact harmonic series transformations. Analytic derivations and domains
//! are in tools/v9/HARMONIC.md. No row IDs or search data are used.
pub mod cubic;
pub mod generator;
pub mod hyperbolic;
pub mod parameter;
pub mod path;
pub mod square;
pub mod tangent;
pub mod trilog;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn small(v: &Q) -> bool {
    v.numer().bits() <= 256 && v.denom().bits() <= 256 && v.denom() > &0.into()
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Sum {
    pub inverse: bool,
    pub z: Q,
    pub power: u8,
    /// Select 1/n² in the first slot. Other rules require 1/n.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub inverse_square: bool,
    /// 1/n or 1/n², H(n), H(2n), H_2(n)
    pub weights: [Q; 4],
    pub target: String,
    pub multiple: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Distribution {
    pub factor: u8,
    pub values: Vec<Q>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Proof {
    Cubic(cubic::Witness),
    Telescoping(Box<tangent::Witness>),
    Trilog {
        u: Q,
        steps: Vec<(trilog::Rule, Q)>,
    },
    Hyperbolic {
        u: Q,
        steps: Vec<(hyperbolic::Rule, Q)>,
    },
    Parity {
        relations: [Q; 4],
    },
    Angle {
        divisor: u8,
        split: [Q; 3],
        sine: Vec<Distribution>,
        cosine: Vec<Distribution>,
    },
}

// For periodic f, sum (f(m) - h^p [h divides m] f(m/h))/m^p = 0.
fn cancel(mut row: Vec<Q>, p: i32, proof: &[Distribution]) -> Option<()> {
    if proof.len() > 12 {
        return None;
    }
    for part in proof {
        let h = usize::from(part.factor);
        let k = part.values.len();
        if h < 2
            || k == 0
            || k > 12
            || !row.len().is_multiple_of(h * k)
            || !part.values.iter().all(small)
        {
            return None;
        }
        let scale = q(h as i64).pow(p);
        for (i, v) in row.iter_mut().enumerate() {
            let m = i + 1;
            *v -= &part.values[m % k];
            if m % h == 0 {
                *v += &scale * &part.values[(m / h) % k];
            }
        }
    }
    row.iter().all(Zero::is_zero).then_some(())
}

impl Proof {
    pub fn check(&self, s: &Sum) -> Option<()> {
        if !s.weights.iter().chain([&s.z, &s.multiple]).all(small) || s.multiple.is_zero() {
            return None;
        }
        if s.inverse_square != matches!(self, Self::Trilog { .. }) {
            return None;
        }
        let [r, h, j, t] = &s.weights;
        match self {
            Self::Cubic(w) => w.check(s),
            Self::Telescoping(w) => w.check(s),
            Self::Trilog { u, steps } => trilog::check(s, u, steps),
            Self::Hyperbolic { u, steps } => hyperbolic::check(s, u, steps),
            Self::Parity { relations } => {
                if s.inverse
                    || s.power != 1
                    || s.z != q(1) / q(2)
                    || !r.is_zero()
                    || !j.is_zero()
                    || !relations.iter().all(small)
                {
                    return None;
                }
                // Basis zeta(2), pi², Z, A, B, C, zeta(3).
                let mut row = [h / q(2), q(0), q(0), -t, q(0), q(0), t * q(3) / q(4)];
                row[match s.target.as_str() {
                    "pi2" => 1,
                    "zeta3" => 6,
                    _ => return None,
                }] -= &s.multiple;
                // Basel, unweighted convolution, alternating convolution,
                // and restriction of both indices to even integers.
                for (k, rel) in relations.iter().zip([
                    [6, -1, 0, 0, 0, 0, 0],
                    [0, 0, 1, 0, 0, 0, -1],
                    [0, 0, 0, -4, 4, 4, 3],
                    [0, 0, 1, 2, 2, 2, 0],
                ]) {
                    for (v, a) in row.iter_mut().zip(rel) {
                        *v -= k * q(a);
                    }
                }
                row.iter().all(Zero::is_zero).then_some(())
            }
            Self::Angle {
                divisor,
                split,
                sine,
                cosine,
            } => {
                let k = i64::from(*divisor);
                if !s.inverse || !t.is_zero() || !matches!(k, 3 | 4 | 6) || !split.iter().all(small)
                {
                    return None;
                }
                crate::series::principal_angle(&s.z, k)?;
                let [a, b, c] = split;
                // a(2H_2n-H_n)+b H_(n-1)+c/n
                if a * q(2) != *j || b - a != *h || c - b != *r {
                    return None;
                }
                if s.power < 2 {
                    if k != 4 || !sine.is_empty() || !cosine.is_empty() {
                        return None;
                    }
                    let p = q(2) * a + b;
                    let mut row = [-b / q(2), q(2) * &p, q(0), q(0)];
                    if s.power == 0 {
                        row[2] = (p + c) / q(2);
                    } else {
                        row[3] = c / q(8);
                    }
                    row[match s.target.as_str() {
                        "pi_ln2" => 0,
                        "G" => 1,
                        "pi" => 2,
                        "pi2" => 3,
                        _ => return None,
                    }] -= &s.multiple;
                    return row.iter().all(Zero::is_zero).then_some(());
                }
                if s.power != 2 || s.target != "zeta3" || (!c.is_zero() && k != 6) {
                    return None;
                }
                let cos = q(1) - q(2) * &s.z;
                let (mut x, mut y) = (Q::one(), Q::zero());
                let mut even = vec![];
                let mut odd = vec![];
                for m in 1..=12 {
                    // x = cos(2m theta), y = sin(2m theta)/sin(2 theta).
                    (x, y) = (&cos * &x - (q(1) - &cos * &cos) * &y, &x + &cos * &y);
                    let u = if m % 2 == 0 { -b } else { q(2) * a + b };
                    odd.push((c - &u) * &y);
                    even.push(q(2) * (q(2) * u - c) * (q(1) - &x) - &s.multiple);
                }
                if !x.is_one() || !y.is_zero() {
                    return None;
                }
                cancel(odd, 2, sine)?;
                cancel(even, 3, cosine)
            }
        }
    }
}
