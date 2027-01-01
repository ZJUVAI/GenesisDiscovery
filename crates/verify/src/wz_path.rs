//! Replay monotone paths of a verified WZ pair. See tools/v9/PATHS.md.
use crate::wz::{Goal, Kernel, Pair, Proof};
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parent {
    pub goal: Goal,
    pub proof: Proof,
    pub index: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Route {
    pub word: String,
    pub repeats: usize,
    pub depth: usize,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Estimate {
    pub order: usize,
    pub center: Q,
    pub radius: Q,
}

fn int(n: usize) -> Q {
    Q::from_integer(n.into())
}
fn fact(n: usize) -> Z {
    (1..=n).fold(Z::one(), |p, i| p * i)
}
// Ascending coefficients of the truncated product of i² + slope*t.
fn product(range: std::ops::RangeInclusive<usize>, slope: i64, d: usize) -> Vec<Z> {
    let mut p = vec![Z::zero(); d + 1];
    p[0] = Z::one();
    for i in range {
        for j in (1..=d).rev() {
            p[j] = &p[j] * (i * i) + &p[j - 1] * slope;
        }
        p[0] *= i * i;
    }
    p
}

fn edge(pair: &Pair, n: usize, k: usize, d: usize, horizontal: bool, absolute: bool) -> Vec<Q> {
    let m = n + 1;
    let v = m + k;
    let p = &pair.coefficients;
    let (top, bottom, mut scalar, constant, linear) = match pair.kernel {
        Kernel::Factorial {
            n: e,
            k: f,
            linear: j,
        } => {
            let u = 2 * m + k;
            let mut factor = Q::new(fact(k), fact(u - 1));
            if !absolute && ((e < 0 && n % 2 == 1) ^ (f < 0 && k % 2 == 1)) {
                factor = -factor;
            }
            let (a, b) = if horizontal {
                factor /= int(2 * u * if j { 1 } else { m });
                (
                    &p[0] * int(m * m) + &p[1] * int(m * k) + &p[2] * int(k * k),
                    p[3].clone(),
                )
            } else {
                (int(if j { v } else { 1 }), Q::zero())
            };
            (
                product(1..=n, if absolute { 1 } else { -1 }, d),
                product(v..=v, -1, d),
                factor,
                a,
                b,
            )
        }
        Kernel::Product { scale } => {
            let mut factor = Q::new(fact(n).pow(2), fact(2 * n));
            let a = if horizontal {
                factor /= int(2 * (2 * m - 1));
                &p[0] * int(m) + &p[1] * int(k)
            } else {
                Q::one()
            };
            let slope = i64::from(scale);
            (
                product(1..=n, if absolute { slope } else { -slope }, d),
                product(k + 1..=v, -1, d),
                factor,
                a,
                Q::zero(),
            )
        }
    };
    let mut coeff = vec![Q::zero(); d + 1];
    for i in 0..=d {
        let mut t = &constant * &top[i];
        if i > 0 {
            t += &linear * &top[i - 1];
        }
        for j in 1..=i {
            t -= &coeff[i - j] * &bottom[j];
        }
        coeff[i] = t / &bottom[0];
    }
    if absolute {
        // Sum the factorial majorant over the remaining vertical ray.
        scalar *= match pair.kernel {
            Kernel::Factorial { .. } => int(2 * n + k + 1) / int(2 * n),
            Kernel::Product { .. } => int(n + k + 1) / int(n),
        };
    }
    coeff.into_iter().map(|t| t * &scalar).collect()
}

impl Parent {
    pub fn pair(&self) -> Option<&Pair> {
        self.proof.check(&self.goal)?;
        self.proof.pairs.get(self.index)
    }
    /// Replay the parent once. Return bounds for any valid finite endpoint.
    pub fn tails(&self, depth: usize) -> Option<impl Fn(usize, usize) -> Option<Vec<Q>> + '_> {
        let pair = self.pair()?;
        if depth > 6 {
            return None;
        }
        Some(move |n: usize, k: usize| {
            if n == 0 || n.checked_add(k)? > 128 {
                return None;
            }
            let mut row = edge(pair, n, k, depth, false, true);
            if let Kernel::Factorial { k: -1, linear, .. } = pair.kernel {
                for (i, x) in row.iter_mut().enumerate() {
                    let exponent = 2 * i + if linear { 1 } else { 2 };
                    *x /= Q::one() - Q::new(Z::one(), Z::one() << exponent);
                }
            }
            Some(row)
        })
    }

    pub fn enclose(&self, r: &Route) -> Option<Vec<Estimate>> {
        let pair = self.pair()?;
        if !(1..=32).contains(&r.word.len())
            || !r.word.contains('H')
            || !(1..=128).contains(&r.repeats)
            || r.word.len() * r.repeats > 128
            || r.depth > 6
        {
            return None;
        }
        let (mut n, mut k) = (0, 0);
        let mut sum = vec![Q::zero(); r.depth + 1];
        for _ in 0..r.repeats {
            for ch in r.word.bytes() {
                if !matches!(ch, b'H' | b'V') {
                    return None;
                }
                let h = ch == b'H';
                let row = edge(pair, n, k, r.depth, h, false);
                for (v, x) in sum.iter_mut().zip(row) {
                    *v += x;
                }
                if h {
                    n += 1;
                } else {
                    k += 1;
                }
            }
        }
        let radius = edge(pair, n, k, r.depth, false, true);
        let (base, alt) = match pair.kernel {
            Kernel::Factorial { k, linear, .. } => (if linear { 2 } else { 3 }, k < 0),
            Kernel::Product { .. } => (2, false),
        };
        Some(
            sum.into_iter()
                .zip(radius)
                .enumerate()
                .map(|(i, (center, radius))| {
                    let order = base + 2 * i;
                    let scale = if alt {
                        Q::one() - Q::new(Z::one(), Z::one() << (order - 1))
                    } else {
                        Q::one()
                    };
                    Estimate {
                        order,
                        center: center / &scale,
                        radius: radius / scale,
                    }
                })
                .collect(),
        )
    }
}

/// Coefficients in increasing total degree, then increasing power of k.
/// The ratio is bound(n+1,k-1) / bound(n,k) at coefficient zero.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Ratio {
    pub numerator: [i64; 10],
    pub denominator: [i64; 10],
}

fn polynomial(c: &[i64; 10], n: i128, k: i128) -> i128 {
    let [a, b, d, e, f, g, h, i, j, l] = c.map(i128::from);
    a + n * (b + n * (e + n * h)) + k * (d + n * (f + n * i) + k * (g + n * j + k * l))
}

// Nonnegative forward differences at the origin give nonnegative
// coefficients in the binomial basis on all nonnegative integers.
fn positive(f: impl Fn(i128, i128) -> i128) -> bool {
    let mut table = [[0i128; 7]; 7];
    for (i, row) in table.iter_mut().enumerate() {
        for (j, v) in row.iter_mut().enumerate() {
            *v = f(i as i128, j as i128);
        }
        for start in 1..7 {
            for j in (start..7).rev() {
                row[j] -= row[j - 1];
            }
        }
    }
    for start in 1..7 {
        for i in (start..7).rev() {
            for j in 0..7 {
                table[i][j] -= table[i - 1][j];
            }
        }
    }
    table[0][0] > 0 && table.iter().flatten().all(|v| *v >= 0)
}

impl Ratio {
    pub fn check(&self, parent: &Parent) -> Option<()> {
        let pair = parent.pair()?;
        // With these caps input values are below 10^9 on the grid.
        // The cross product and all differences fit in signed i128.
        if self
            .numerator
            .iter()
            .chain(&self.denominator)
            .any(|x| x.unsigned_abs() > 10_000)
        {
            return None;
        }
        let a = |n, k| polynomial(&self.numerator, n, k);
        let b = |n, k| polynomial(&self.denominator, n, k);
        if !positive(|i, j| a(i + 1, j + 1))
            || !positive(|i, j| b(i + 1, j + 1))
            || !positive(|i, j| {
                a(i + 2, j + 1) * b(i + 1, j + 2) - a(i + 1, j + 2) * b(i + 2, j + 1)
            })
        {
            return None;
        }
        // After cancelling consecutive factorials the true quotient
        // has degrees at most three on both sides. Cross multiplication
        // with the proposed cubics gives degree <=6 in either variable.
        for n in 1..=7 {
            for k in 1..=7 {
                let x = edge(pair, n, k, 0, false, true);
                let y = edge(pair, n + 1, k - 1, 0, false, true);
                if &x[0] * Z::from(a(n as i128, k as i128))
                    != &y[0] * Z::from(b(n as i128, k as i128))
                {
                    return None;
                }
            }
        }
        Some(())
    }
}
