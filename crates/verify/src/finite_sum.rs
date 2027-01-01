//! Polynomial certificates for recurrences of finite binomial sums.
//! Coefficients use the basis binom(n-r,i) and binom(k-1,j).
pub mod moments;
pub mod transform;
pub mod weighted;
use num_bigint::BigInt as Z;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

/// Sum z^k C(n,k)^a C(n+k,k)^b C(2k,k)^c for 0 <= k <= n.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub z: i32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Law {
    /// Column s multiplies the sum at n-s.
    pub coefficients: Vec<Vec<Z>>,
    pub initial: Vec<Z>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    /// One polynomial in n per k coordinate.
    pub boundary: Vec<Vec<Z>>,
}

fn choose(n: usize, k: usize) -> Z {
    (0..k).fold(Z::one(), |v, i| v * (n - i) / (i + 1))
}
fn eval(row: &[Z], x: usize) -> Z {
    row.iter()
        .take(x + 1)
        .enumerate()
        .map(|(j, a)| a * choose(x, j))
        .sum()
}
fn falling(x: i64, n: usize) -> Z {
    (0..n).fold(Z::one(), |p, i| p * (x - i as i64))
}

impl Goal {
    pub fn valid(&self) -> bool {
        (1..=5).contains(&self.a)
            && self.b <= self.a
            && self.c <= 3
            && self.z != 0
            && self.z.unsigned_abs() <= 64
    }
    fn value(&self, n: usize) -> Z {
        (0..=n)
            .map(|k| {
                Z::from(self.z).pow(k as u32)
                    * choose(n, k).pow(self.a)
                    * choose(n + k, k).pow(self.b)
                    * choose(2 * k, k).pow(self.c)
            })
            .sum()
    }

    pub fn check(&self, law: &Law, proof: &Proof) -> Option<()> {
        let cols = &law.coefficients;
        let r = cols.len().checked_sub(1)?;
        let p = &proof.boundary;
        if !self.valid()
            || !(1..=4).contains(&r)
            || law.initial.len() != r
            || p.is_empty()
            || p.len() > 24
            || cols
                .iter()
                .chain(p)
                .any(|v| v.is_empty() || v.len() > 32 || v.iter().any(|q| q.bits() > 1024))
        {
            return None;
        }
        if cols[0][0] <= Z::zero()
            || cols[0].iter().any(Signed::is_negative)
            || cols[r].iter().all(Zero::is_zero)
            || law
                .initial
                .iter()
                .enumerate()
                .any(|(n, x)| *x != self.value(n))
        {
            return None;
        }
        let (a, b, c) = (self.a, self.b, self.c);
        let d = (a + b + c) as usize;
        let deg = |v: &[Vec<Z>]| v.iter().map(Vec::len).max().unwrap_or(1) - 1;
        let dn = (r * a as usize + deg(cols)).max((a + b) as usize + deg(p));
        let dk = (r * a as usize).max(d + p.len() - 1);
        // Independent interpolation on a rectangle. Outside the sum we
        // evaluate the cleared polynomials, never a factorial at a pole.
        for t in 0..=dn {
            let n = (t + r) as i64;
            let h: Vec<_> = p.iter().map(|v| eval(v, t)).collect();
            let coeff: Vec<_> = cols
                .iter()
                .enumerate()
                .map(|(s, v)| eval(v, t) * falling(n - s as i64, r - s).pow(a - b))
                .collect();
            for k in 0..=dk {
                let i = k as i64;
                let left: Z = coeff
                    .iter()
                    .enumerate()
                    .map(|(s, v)| {
                        v * falling(n - i, s).pow(a) * falling(n + i - s as i64, r - s).pow(b)
                    })
                    .sum();
                let mut right = Z::from(self.z)
                    * Z::from(n - i).pow(a)
                    * Z::from(n + i + 1 - r as i64).pow(b)
                    * Z::from(4 * i + 2).pow(c)
                    * eval(&h, k);
                if k != 0 {
                    right -= Z::from(k).pow(d as u32) * eval(&h, k - 1);
                }
                if left != right {
                    return None;
                }
            }
        }
        Some(())
    }
}

/// Interpolate the recurrence, initial values and boundary at z=2,3,...
/// A constant leading column makes the recurrence valid for all real z.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Family {
    pub nodes: Vec<(Law, Proof)>,
}

impl Family {
    pub fn check(&self, [a, b, c]: [u32; 3]) -> Option<()> {
        let n = self.nodes.len();
        if !(2..=12).contains(&n) {
            return None;
        }
        let (law, p) = self.nodes.first()?;
        let r = law.initial.len();
        if r > n {
            return None;
        }
        let shape = |v: &[Vec<Z>]| v.iter().map(Vec::len).collect::<Vec<_>>();
        for (i, (l, w)) in self.nodes.iter().enumerate() {
            Goal {
                a,
                b,
                c,
                z: i as i32 + 2,
            }
            .check(l, w)?;
            if shape(&l.coefficients) != shape(&law.coefficients)
                || shape(&w.boundary) != shape(&p.boundary)
                || l.coefficients[0] != law.coefficients[0]
            {
                return None;
            }
        }
        // B is linear in z. One fewer degree is needed for P than for C.
        // The highest difference of each boundary coordinate must vanish.
        for (j, row) in p.boundary.iter().enumerate() {
            for k in 0..row.len() {
                let v: Z = self
                    .nodes
                    .iter()
                    .enumerate()
                    .map(|(i, (_, w))| {
                        let x = choose(n - 1, i) * &w.boundary[j][k];
                        if i % 2 == 0 { x } else { -x }
                    })
                    .sum();
                if !v.is_zero() {
                    return None;
                }
            }
        }
        Some(())
    }
}
