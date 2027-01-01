//! Replay the parameter identity for a factorial pair with two finite products.
//! The path identity and coefficientwise convergence are proved in WZ.md.
use serde::{Deserialize, Serialize};

/// Boundary P_{m-1}(a t) (constant + linear*t/m)/(1-t/m).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Family {
    pub slope: i32,
    pub constant: i32,
    pub linear: i32,
}

/// P_n(a t) P_k(b t), Y=(A v+B t)/(v-c t), Q=D t v/[2u(v-c t)].
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Generator {
    pub slopes: [i32; 3],
    pub numerator: [i32; 2],
    pub correction: i32,
}

impl Generator {
    pub fn check(&self, goal: &Family) -> Option<()> {
        let [a, b, c] = self.slopes.map(i128::from);
        let [x, y] = self.numerator.map(i128::from);
        let d = i128::from(self.correction);
        if [a, b, c, x, y, d].iter().any(|v| v.abs() > 1024) {
            return None;
        }
        // At n=0, all coefficients are the split path for zeta(order+2).
        if b != -1 || c != 1 || x != 2 || c * x + y != 1 {
            return None;
        }
        // At k=0 the factor 2R is 3/2. Check the whole numerator.
        if goal.slope != self.slopes[0]
            || 2 * i128::from(goal.constant) != 3 * x
            || 2 * i128::from(goal.linear) != 3 * y + d
        {
            return None;
        }
        // Clear 2u(u+1)(v+1)(v-ct)(v+1-ct). Total degree <= 5.
        // No division occurs, even on the zeros of the common factor.
        for m in 1..=6i128 {
            for k in 0..6i128 {
                let v = m + k;
                let u = m + v;
                for t in -2..=3i128 {
                    let z = |j: i128| (u + j + m) * (x * (v + j) + y * t) + d * t * (v + j);
                    let down = 2 * m * (m + a * t) * v * (x * (v + 1) + y * t) * (v - c * t);
                    let across = -(k + 1 + b * t) * v * z(1) * (v - c * t);
                    let here =
                        (u + 1) * (v + 1) * (v + 1 - c * t) * (z(0) - 2 * u * (x * v + y * t));
                    if down + here != across {
                        return None;
                    }
                }
            }
        }
        Some(())
    }
}
