//! Check a two-index identity with a limit or periodicity.
//! See tools/v9/INVERSE_PI.md for the kernels and convergence bounds.
pub mod origin;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kernel {
    Third,
    Quarter,
    AlternatingCube,
    PositiveCube,
    ShiftedThird,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub kernel: Kernel,
    /// Coefficients of 1 and n. The kernel fixes the radical in the target.
    pub weights: [Q; 2],
    pub multiple: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub shift: Q,
    pub flux: Vec<Q>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra: Vec<Q>,
}
fn q(i: i64) -> Q {
    Q::from_integer(i.into())
}
impl Proof {
    pub fn check(&self, goal: &Goal) -> Option<()> {
        let [a, b] = &goal.weights;
        let c = &self.shift;
        if self.flux.len() > 10
            || self.extra.len() > 2
            || (goal.kernel != Kernel::ShiftedThird && !self.extra.is_empty())
            || [a, b, c, &goal.multiple]
                .into_iter()
                .chain(&self.flux)
                .chain(&self.extra)
                .any(|x| !x.denom().is_positive() || x.numer().bits().max(x.denom().bits()) > 128)
            || goal.multiple.is_zero()
        {
            return None;
        }
        let divisor = match goal.kernel {
            Kernel::ShiftedThird => return self.shifted_third(goal),
            Kernel::Third => 2,
            Kernel::Quarter => 3,
            Kernel::PositiveCube => return self.periodic(goal, 4, 16, 1),
            Kernel::AlternatingCube => return self.periodic(goal, -8, 32, 2),
        };
        let [d, e, f] = self.flux.as_slice() else {
            return None;
        };
        if c != &(&goal.multiple * q(divisor)) {
            return None;
        }
        // Clear both step denominators and both flux denominators.
        // Total degree is at most 3+3+1+1+2=10. None vanish on the grid.
        for n in 0..=10i64 {
            for k in 0..=10i64 {
                let (u, v, x, y, h, j) = match goal.kernel {
                    Kernel::Third => (
                        (2 * n + 2 * k + 1) * (3 * n + 1) * (3 * n + 2),
                        36 * (n + k + 1) * (n + 2 * k + 1) * (n + 1),
                        2 * (3 * k + 1) * (3 * k + 2) * (2 * n + 2 * k + 1),
                        9 * (n + k + 1) * (n + 2 * k + 1) * (n + 2 * k + 2),
                        n + 2 * k + 1,
                        n + 2 * k + 2,
                    ),
                    Kernel::Quarter => (
                        (2 * n + 1) * (4 * n + 6 * k + 1) * (4 * n + 6 * k + 3),
                        288 * (n + k + 1).pow(2) * (n + 1),
                        (4 * n + 6 * k + 1) * (4 * n + 6 * k + 3) * (4 * n + 6 * k + 5),
                        108 * (2 * k + 1) * (n + k + 1).pow(2),
                        2 * k + 1,
                        2 * k + 1,
                    ),
                    _ => return None,
                };
                let r = a + b * q(n) + c * q(k);
                let s = |m| (d + e * q(m) + f * q(k)) * q(m);
                if ((&r + c) * q(x) - r * q(y)) * q(v * h * j)
                    != (s(n + 1) * q(u * h) - s(n) * q(v * j)) * q(y)
                {
                    return None;
                }
            }
        }
        Some(())
    }
}

impl Proof {
    // The weighted sum is periodic in k. At k=1/2 only n=0 remains.
    // The proof note gives the analytic bound and the removable poles.
    fn periodic(&self, goal: &Goal, rate_den: i64, scale_den: i64, factor: i64) -> Option<()> {
        let [a, b] = &goal.weights;
        let c = &self.shift;
        let [d, e, f, g, h, i] = self.flux.as_slice() else {
            return None;
        };
        if a * q(2) + c != &goal.multiple * q(2 * factor) {
            return None;
        }
        // Clear two ratio denominators (degrees 3 and 4) and two
        // quadratic denominators. A cubic numerator gives degree <=14.
        for n in 0..=14i64 {
            for k in 0..=14i64 {
                let t = 2 * n + 6 * k + 1;
                let p = 2 * n + 2 * k + 1;
                let u = (2 * n + 1 - 2 * k) * p * t;
                let v = 8 * rate_den * (n + k + 1) * (n + 2 * k + 1) * (n + 1);
                let x = p * t * (t + 2) * (t + 4);
                let y = 2
                    * scale_den
                    * (2 * k + 1 - 2 * n)
                    * (n + k + 1)
                    * (n + 2 * k + 1)
                    * (n + 2 * k + 2);
                let den = |m: i64| (2 * k + 1 - 2 * m) * (m + 2 * k + 1);
                let num = |m: i64| {
                    (d + e * q(m) + f * q(k) + g * q(m * m) + h * q(m * k) + i * q(k * k)) * q(m)
                };
                let r = a + b * q(n) + c * q(k);
                if ((&r + c) * q(x) - r * q(y)) * q(v * den(n) * den(n + 1))
                    != (num(n + 1) * q(u * den(n)) - num(n) * q(v * den(n + 1))) * q(y)
                {
                    return None;
                }
            }
        }
        Some(())
    }
    // Same periodicity rule with a rational weight. The two extra
    // shift coefficients multiply nk and k^2 in the numerator.
    fn shifted_third(&self, goal: &Goal) -> Option<()> {
        let [a, b] = &goal.weights;
        let [d, e] = self.extra.as_slice() else {
            return None;
        };
        if self.flux.len() != 10 || q(4) * a + q(2) * &self.shift + e != q(18) * &goal.multiple {
            return None;
        }
        // Degrees: ratio denominators 4 and 5, two flux denominators
        // of degree 3, and the weight numerator of degree 2.
        for n in 0..=17i64 {
            for k in 0..=17i64 {
                let t = 2 * n + 6 * k + 1;
                let p = 3 * n + 3 * k + 1;
                let u = -(2 * n + 1 - 2 * k) * t * p * (p + 1);
                let v = 32 * (2 * n + 1) * (n + 1) * (n + 1 + k) * (n + 1 + 3 * k);
                let x = t * (t + 2) * (t + 4) * p * (p + 1);
                let y = 144
                    * (2 * k + 1 - 2 * n)
                    * (n + k + 1)
                    * (n + 3 * k + 1)
                    * (n + 3 * k + 2)
                    * (n + 3 * k + 3);
                let den = |m| (2 * k + 1 - 2 * m) * (m + 3 * k + 1) * (m + 3 * k + 2);
                let num = |m: i64| {
                    let mut value = q(0);
                    let mut index = 0;
                    for degree in 0..=3 {
                        for j in 0..=degree {
                            value += &self.flux[index] * q(m.pow(degree - j) * k.pow(j));
                            index += 1;
                        }
                    }
                    value * q(m)
                };
                let r =
                    |j| (a + b * q(n)) * q(2 * n + 1) + q(j) * (&self.shift + d * q(n) + e * q(j));
                if (r(k + 1) * q(x) - r(k) * q(y)) * q(v) * q(den(n)) * q(den(n + 1))
                    != (num(n + 1) * q(u) * q(den(n)) - num(n) * q(v) * q(den(n + 1)))
                        * q(y)
                        * q(2 * n + 1)
                {
                    return None;
                }
            }
        }
        Some(())
    }
}
