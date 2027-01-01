//! Exact replay of two hypergeometric kernel templates. The boundary
//! estimates and coefficient conventions are in tools/v9/WZ.md.
pub mod transfer;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

fn q(v: i64) -> Q {
    Q::from_integer(v.into())
}
fn small(x: &Q) -> bool {
    x.denom().is_positive() && x.numer().bits().max(x.denom().bits()) <= 256
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub order: u8,
    pub alternating: bool,
    pub weights: [Q; 2],
    pub multiple: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum Kernel {
    Factorial { n: i8, k: i8, linear: bool },
    Product { scale: u8 },
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pair {
    pub kernel: Kernel,
    pub coefficients: Vec<Q>,
    pub multiplier: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub pairs: Vec<Pair>,
}

impl Pair {
    // Check G(n,k+1)-G(n,k) = F(n+1,k)-F(n,k) after clearing
    // denominators. Degrees in m=n+1, k, t are at most 5, 5, 2.
    pub(crate) fn identity(&self) -> Option<()> {
        if !self.coefficients.iter().all(small) {
            return None;
        }
        for m in 1..=6i64 {
            for k in 0..=5i64 {
                for t in [-2i64, -1, 0] {
                    let v = m + k;
                    let next = (v + 1).pow(2) - t;
                    let (left, right) = match self.kernel {
                        Kernel::Factorial { n, k: sign, linear } => {
                            let [a, b, c, d] = self.coefficients.as_slice() else {
                                return None;
                            };
                            if !matches!(n, -1 | 1) || !matches!(sign, -1 | 1) {
                                return None;
                            }
                            let p = |j: i64| a * q(m * m) + b * q(m * j) + c * q(j * j) + d * q(t);
                            let u = 2 * m + k;
                            let l = v * v - t;
                            let r = if linear { 2 } else { 2 * m };
                            let j = linear as u32;
                            (
                                q(r * (i64::from(n) * (m * m - t) * l * (v + 1).pow(j)
                                    - v.pow(j) * u * (u + 1) * next)),
                                q(i64::from(sign) * (k + 1) * l) * p(k + 1)
                                    - q((u + 1) * next) * p(k),
                            )
                        }
                        Kernel::Product { scale } => {
                            let [a, b] = self.coefficients.as_slice() else {
                                return None;
                            };
                            if !(1..=8).contains(&scale) {
                                return None;
                            }
                            let p = |j: i64| a * q(m) + b * q(j);
                            (
                                q(m * (m * m - i64::from(scale) * t) - 2 * (2 * m - 1) * next),
                                q((k + 1).pow(2) - t) * p(k + 1) - q(next) * p(k),
                            )
                        }
                    };
                    if left != right {
                        return None;
                    }
                }
            }
        }
        Some(())
    }
    fn boundary(&self, s: &Goal) -> Option<[Q; 3]> {
        self.identity()?;
        let first = s.order >= 4;
        let (a, b, h, mut rhs) = match self.kernel {
            Kernel::Factorial { n, k, linear } => {
                if (n < 0) != s.alternating || linear != (s.order.is_multiple_of(2)) {
                    return None;
                }
                let scale = q(i64::from(n)) / q(2);
                let a = &self.coefficients[0] * &scale;
                let b = &self.coefficients[3] * scale;
                let eta = if k < 0 {
                    q(1) - q(1) / q(2).pow(i32::from(s.order) - 1)
                } else {
                    q(1)
                };
                (a.clone(), b, -a, eta)
            }
            Kernel::Product { scale } => {
                if s.alternating || !s.order.is_multiple_of(2) {
                    return None;
                }
                let a = self.coefficients[0].clone();
                (a.clone(), q(0), a * q(1 - i64::from(scale)), q(1))
            }
        };
        rhs /= q(match s.order {
            2 => 6,
            4 => 90,
            _ => 1,
        });
        Some(if first {
            [a + b - &h, h, rhs]
        } else {
            [a, q(0), rhs]
        })
    }
}
impl Proof {
    pub fn check(&self, s: &Goal) -> Option<()> {
        if !(2..=5).contains(&s.order)
            || !(1..=3).contains(&self.pairs.len())
            || !s.weights.iter().chain([&s.multiple]).all(small)
            || s.multiple.is_zero()
        {
            return None;
        }
        let mut total = [q(0), q(0), q(0)];
        for (i, p) in self.pairs.iter().enumerate() {
            if !small(&p.multiplier)
                || p.multiplier.is_zero()
                || self.pairs[..i].iter().any(|r| r.kernel == p.kernel)
            {
                return None;
            }
            for (v, x) in total.iter_mut().zip(p.boundary(s)?) {
                *v += &p.multiplier * x;
            }
        }
        (total
            == [
                s.weights[0].clone(),
                s.weights[1].clone(),
                s.multiple.clone(),
            ])
        .then_some(())
    }
}
