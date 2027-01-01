//! Check shifted binomial sums using partial fractions in t.
//! See tools/v9/ODD.md for the regular term at the omitted index.
use super::{Q, q};
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sum {
    pub j: u8,
    pub shift: i8,
    pub t: Q,
    pub rational: Q,
    pub log: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Correction {
    pub coefficients: [i32; 4],
}

fn bin(n: i32, k: i32) -> Q {
    (1..=k.min(n - k)).fold(q(1), |v, i| v * q(i64::from(n - i + 1)) / q(i.into()))
}

impl Correction {
    /// Compare with the logarithmic derivative of binom(N,m) at fixed N.
    /// Its value at m=0 is zero. Its increment is 1/(N-m+1).
    fn identity(&self) -> Option<()> {
        if self.coefficients.iter().any(|v| v.unsigned_abs() > 128) {
            return None;
        }
        let [c, a, b, d] = self.coefficients;
        // At m=0, c+(b+d)H_N must vanish for every N.
        if c != 0 || b + d != 0 {
            return None;
        }
        // After clearing m(N-m+1), the increment is affine in N,m.
        for n in [4, 5] {
            for m in [1, 2] {
                if a * (n - m + 1) - b * m != m {
                    return None;
                }
            }
        }
        Some(())
    }

    pub fn check(&self, g: &Sum) -> Option<()> {
        self.identity()?;
        let j = i32::from(g.j);
        let s = i32::from(g.shift);
        let t = &g.t;
        if !(2..=25).contains(&j)
            || s.abs() > 24
            || j * s.abs() > 144
            || !t.is_positive()
            || !t.denom().is_positive()
            || t.numer().bits().max(t.denom().bits()) > 16
            || q(j.into()) * t >= q(1)
            || [&g.rational, &g.log]
                .iter()
                .any(|v| !v.denom().is_positive() || v.numer().bits().max(v.denom().bits()) > 8192)
        {
            return None;
        }
        let u = q(1) - t;
        let z = t * u.pow(j - 1);
        if s > 0 {
            let b = (j - 1) * s - 1;
            let val: Q = (0..=b)
                .map(|i| bin(b, i) * (-t).pow(i) / q(i64::from(s + i)))
                .sum();
            return (g.log.is_zero() && g.rational == val / u.pow(b + 1) - q(1) / q(s.into()))
                .then_some(());
        }
        let m = -s;
        let n = (j - 1) * m;
        let c = bin(j * m, m);
        let mut v = q(0);
        // Integrate t^(-m-1) (1-t)^(-n-1) and subtract the
        // constant in z from each rational power separately.
        for i in 1..=m {
            v -= bin(m + n - i, m - i) * (t.pow(-i) + q(i64::from(j - 1))) / q(i.into());
        }
        for i in 1..=n {
            v += bin(m + n - i, n - i) * (u.pow(-i) - q(1)) / q(i.into());
        }
        // Recover the required correction independently from the coefficient
        // of v^m in (1+v)^(jm) log(1+v).
        let delta: Q = (1..=m)
            .map(|i| bin(j * m, m - i) * q((-1i64).pow((i - 1) as u32)) / q(i.into()))
            .sum();
        let h = |k: i32| -> Q { (1..=k).map(|i| q(1) / q(i.into())).sum() };
        let predicted: Q = self
            .coefficients
            .iter()
            .zip([q(1), h(m), h(n), h(j * m)])
            .map(|(&a, b)| q(a.into()) * b)
            .sum();
        let offset = if m == 0 { q(0) } else { q(1) / q(m.into()) };
        (predicted * &c == delta
            && g.log == q(j.into()) * c * z.pow(m)
            && g.rational == v * z.pow(m) + offset)
            .then_some(())
    }
}
