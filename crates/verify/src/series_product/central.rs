//! Sum a central binomial series by two elementary logarithms.
//! Goal = (positive argument of log, first term, ratio at j >= 1).
use super::{P, Q, small, valid};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

pub type Goal = (Q, Q, [P; 2]);
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub t: Q,
    pub powers: [i16; 2],
    pub degree: u8,
}

fn q(x: i64) -> Q {
    Q::from_integer(x.into())
}

impl Proof {
    pub fn check(&self, (target, initial, [u, v]): &Goal) -> Option<()> {
        let t = &self.t;
        let [i, k] = self.powers;
        if !(1..=64).contains(&self.degree)
            || i.unsigned_abs() > 64
            || k.unsigned_abs() > 64
            || ![target, initial, t].into_iter().all(small)
            || !target.is_positive()
            || initial.is_zero()
            || !t.is_positive()
            || t >= &Q::one()
            || !valid(u)
            || !valid(v)
            || !v.is_nonzero_from(1)
        {
            return None;
        }
        let d = q(self.degree.into());
        let a = -q(i.into()) / (q(2) * &d);
        let b = -q(k.into()) / (t * &d);
        let z = -t.pow(2);
        if &z * (&a + q(2) * &b) != q(2) * initial {
            return None;
        }
        // Weight = a/j + 2 b j/(2j-1)^2 = N(j)/D(j).
        let num = |j: i64| &a * q((2 * j - 1).pow(2)) + &b * q(2 * j * j);
        let den = |j: i64| q(j * (2 * j - 1).pow(2));
        // Degree <= 16 + 1 + 2 + 3. No division by N is needed.
        for j in 1..=23 {
            if v.eval_i64(j) * &z * q(2 * j + 1) * num(j + 1) * den(j)
                != u.eval_i64(j) * q(2 * j + 2) * num(j) * den(j + 1)
            {
                return None;
            }
        }
        // With s²=1+t², U=(1+s)/2 and V=t+s are positive.
        // Require U^i V^k = target^degree.
        let rad = q(1) - z;
        let mut a = q(1);
        let mut b = q(0);
        for (x, y, power) in [(q(1) / q(2), q(1) / q(2), i), (t.clone(), q(1), k)] {
            let (x, y) = if power < 0 {
                let norm = x.pow(2) - &rad * y.pow(2);
                if norm.is_zero() {
                    return None;
                }
                (x / &norm, -y / norm)
            } else {
                (x, y)
            };
            for _ in 0..power.unsigned_abs() {
                (a, b) = (&a * &x + &b * &y * &rad, &a * &y + &b * &x);
            }
        }
        let diff = target.pow(self.degree.into()) - a;
        (diff.signum() == b.signum() && diff.pow(2) == rad * b.pow(2)).then_some(())
    }
}
