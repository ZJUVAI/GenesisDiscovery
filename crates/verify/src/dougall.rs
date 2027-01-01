//! Two rational differences with a common alternating series.
//! See tools/v9/DOUGALL.md for the convergence and boundary arguments.
pub mod walk;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub quadratic: bool,
    pub weights: [Q; 2],
    pub multiple: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub quadratic: bool,
    pub slow: [Q; 4],
    pub slow_step: [Q; 10],
    pub fast: [Q; 10],
    pub fast_step: [Q; 2],
}

fn small(x: &Q) -> bool {
    x.denom().is_positive() && x.numer().bits().max(x.denom().bits()) <= 128
}
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn cubic(p: &[Q; 10], x: i64, y: i64) -> Q {
    let mut value = q(0);
    let mut i = 0;
    for d in 0..=3 {
        for j in 0..=d {
            value += &p[i] * q(x.pow(d - j) * y.pow(j));
            i += 1;
        }
    }
    value
}

impl Proof {
    /// Check both identities for all real shifts z >= 0.
    pub fn identity(&self) -> Option<()> {
        if !self
            .slow
            .iter()
            .chain(&self.slow_step)
            .chain(&self.fast)
            .chain(&self.fast_step)
            .all(small)
        {
            return None;
        }
        slow_identity(&self.slow, &self.slow_step)?;
        // The slow identity holds for independent a,c since the map
        // (z,m) -> (a,c) is invertible. Reuse it at new initial values.
        if self.quadratic {
            if self.fast[6..].iter().any(|v| !v.is_zero()) {
                return None;
            }
            // Degree <= 5 after multiplication by the denominators.
            for z in 0..=5 {
                let a = q(4 * z + 3) / q(2);
                let b = q(z + 2);
                let u = (&self.fast_step[0] + q(z) * &self.fast_step[1]) * q(z + 1);
                if u != q((z + 1).pow(2)) {
                    return None;
                }
                for k in 0..=5 {
                    let t = q(2 * z + 2 * k + 1) / q(2);
                    let d = (&a + q(k + 1)) * (&b + q(k)).pow(2);
                    let left = &d * cubic(&self.fast, z, k)
                        + q(k + 1) * t.pow(2) * cubic(&self.fast, z, k + 1);
                    let right =
                        d * (&a + q(k)) * (&a + q(2 * k)) - &u * t.pow(2) * (&a + q(2 * k + 2));
                    if left != right {
                        return None;
                    }
                }
            }
            return Some(());
        }
        // Total degree <= 6 in z,k. At z=0 the paths start together.
        for z in 0..=6 {
            let a = q(3 * z) + q(3) / q(2);
            let b = q(z) + q(3) / q(2);
            let u = &self.fast_step[0] + q(z) * &self.fast_step[1];
            if u != q(2 * z + 1) / q(2) {
                return None;
            }
            for k in 0..=6 {
                let t = k + 2 * z + 1;
                let d = (&a + q(k + 2)) * (&b + q(k)).pow(2);
                let left =
                    &d * cubic(&self.fast, z, k) + q((k + 1) * t * t) * cubic(&self.fast, z, k + 1);
                let right = d * (&a + q(k)) * (&a + q(k + 1)) * (&a + q(2 * k))
                    - &u * q(t * t * (t + 1) * (t + 1)) * (&a + q(2 * k + 3));
                if left != right {
                    return None;
                }
            }
        }
        Some(())
    }

    pub fn check(&self, goal: &Goal) -> Option<()> {
        if self.quadratic != goal.quadratic
            || goal.multiple.is_zero()
            || !small(&goal.multiple)
            || !goal.weights.iter().all(small)
        {
            return None;
        }
        self.identity()?;
        // Clear the half-integer factors of the first path and the
        // factorial quotient of the second. Degree <= 4 in n.
        let [u, v] = &goal.weights;
        for n in 0..=4 {
            if self.quadratic {
                if &goal.multiple * cubic(&self.fast, n, 0) != q(n + 1) * (q(2 * n + 1) * u + v) {
                    return None;
                }
                continue;
            }
            let a = q(6 * n + 3) / q(2);
            if q(3 * (6 * n + 5)) * &goal.multiple * cubic(&self.fast, n, 0)
                != q(64 * (2 * n + 1)) * &a * (&a + q(1)) * (q(2 * n + 1) * u + v)
            {
                return None;
            }
        }
        Some(())
    }
}

fn slow_identity(slow: &[Q; 4], step: &[Q; 10]) -> Option<()> {
    if !slow.iter().chain(step).all(small) {
        return None;
    }
    // Total degree <= 4 in z,m,k. The normalization also fixes
    // the bound on the remaining sum as m tends to infinity.
    for z in 0..=4 {
        let c = q(2 * z + 1);
        for m in 0..=4 {
            let a = q(3 * z + m) + q(3) / q(2);
            let b = &a + q(1) - &c;
            let u = cubic(step, z, m);
            let p = |k| &slow[0] + &slow[1] * q(z) + &slow[2] * q(m) + &slow[3] * q(k);
            if u != (q(2) * &c - &a - q(1)) * (&a - &c).pow(2) || p(0) != q(2) * (&a - &c) {
                return None;
            }
            for k in 0..=4 {
                let d = (&a + q(k)) * (&b + q(k)).pow(2);
                let left = &d * p(k) + q(k + 1) * (&c + q(k)).pow(2) * p(k + 1);
                let right = d * (&a + q(2 * k)) - &u * (&a + q(2 * k + 1));
                if left != right {
                    return None;
                }
            }
        }
    }
    Some(())
}
