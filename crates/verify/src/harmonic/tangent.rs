//! An additive deformation of a checked two-index pair. See tools/v9/WZ.md.
use super::{Q, Sum, q, small};
use crate::wz::{Kernel, Pair};
use num_traits::Zero;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Witness {
    pub parent: [Q; 4],
    pub direction: [Q; 8],
}

impl Witness {
    pub(super) fn check(&self, s: &Sum) -> Option<()> {
        if !s.inverse
            || s.power != 3
            || s.z != -q(1) / q(4)
            || s.target != "pi4"
            || !s.weights[3].is_zero()
            || !self.direction.iter().all(small)
        {
            return None;
        }
        Pair {
            kernel: Kernel::Factorial {
                n: -1,
                k: 1,
                linear: false,
            },
            coefficients: self.parent.to_vec(),
            multiplier: q(1),
        }
        .identity()?;
        let [x, y, z, _] = &self.parent;
        let [a, b, c, d, e, f, g, h] = &self.direction;
        let half = q(1) / q(2);
        let lead = -x * &half;
        let first = &lead * (-a - c * &half + d + g + h * &half) - e * &half;
        if s.weights[0] != first
            || s.weights[1] != &lead * a
            || s.weights[2] != &lead * c
            || s.multiple != ((b + c) / q(4) + c + d) / q(90)
        {
            return None;
        }
        // Multiply the normalized difference by 2m²u²(u+1)²(v+1)³.
        // Each resulting term has total degree at most eight.
        for m in 1..=9i64 {
            for k in 0..=8i64 {
                let u = 2 * m + k;
                let v = m + k;
                let p = |j: i64| x * q(m * m) + y * q(m * j) + z * q(j * j);
                let corr = |j: i64| {
                    let w = 2 * m + j;
                    (e * q(m) + f * q(j)) * q(m * w) + p(j) * (g * q(w) + h * q(m))
                };
                let down = -q(2 * m.pow(3) * v)
                    * (a * q(u * (u + 1) * v * (v + 1)) + c * q(m * (2 * u + 1) * v * (v + 1))
                        - d * q(m * u * (u + 1)));
                let across = q(m * v * (u + 1))
                    * p(k + 1)
                    * (b * q(u * v * (v + 1)) + c * q((k + 1) * v * (v + 1)) - d * q((k + 1) * u));
                let now = corr(k) * q((u + 1).pow(2) * (v + 1).pow(3));
                let next = corr(k + 1) * q((k + 1) * v * v * u * (v + 1));
                if down + now != across + next {
                    return None;
                }
            }
        }
        Some(())
    }
}
