//! A differential reduction for odd shifts. See tools/v9/ODD.md for
//! the branch, series identity, integration constants and domains.
use super::{Q, q};
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

/// F(a,b)'=r^a (1-r²)^b. The linear forms multiply F(a,b+1) and F(a,b).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub powers: [i32; 2],
    pub left: [i32; 3],
    pub right: [i32; 3],
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub h: u8,
    pub shift: i8,
    pub r: Q,
    pub rational: Q,
    pub log: Q,
}

impl Rule {
    pub fn identity(&self) -> Option<()> {
        let [p, s] = self.powers;
        if !matches!(p, -1 | 1 | 3)
            || !(0..=2).contains(&s)
            || self
                .left
                .iter()
                .chain(&self.right)
                .any(|x| x.unsigned_abs() > 256)
        {
            return None;
        }
        // Divide by r^a u^b. Multiply by t*u where t=r² and u=1-t.
        // Degrees at most (1,1,5) in (a,b,t). Use integer arithmetic only.
        for a in [0, 1] {
            for b in [0, 1] {
                let eval = |[c, x, y]: [i32; 3]| c + x * a + y * b;
                for t in 2..=7i32 {
                    let u = 1 - t;
                    if t * u * (eval(self.left) * u + eval(self.right))
                        != t.pow(((p + 1) / 2) as u32)
                            * u.pow(s as u32)
                            * ((a + p) * u - 2 * (b + s) * t)
                    {
                        return None;
                    }
                }
            }
        }
        Some(())
    }

    pub fn check(&self, g: &Goal) -> Option<()> {
        self.identity()?;
        let h = i32::from(g.h);
        let d = i32::from(g.shift);
        if !(1..=12).contains(&h)
            || d % 2 == 0
            || d.abs() > 15
            || h * d.abs() > 72
            || !g.r.is_positive()
            || g.r.numer().bits().max(g.r.denom().bits()) > 16
            || [&g.rational, &g.log]
                .iter()
                .any(|v| !v.denom().is_positive() || v.numer().bits().max(v.denom().bits()) > 8192)
        {
            return None;
        }
        let r = &g.r;
        let t = r * r;
        if q(i64::from(2 * h + 1)) * &t >= q(1) {
            return None;
        }
        let u = q(1) - t;
        let x = r * u.pow(h);
        let mut rational = q(0);
        let mut log = q(0);
        if d > 0 {
            // Integrate each monomial of the binomial expansion.
            let b = h * d - 1;
            for i in 0..=b {
                rational += choose(b, i) * r.pow(d + 2 * i) * q((-1i64).pow(i as u32))
                    / q(i64::from(d + 2 * i));
            }
        } else {
            // Partial fractions of t^(-m) (1-t)^(-n) at zero and one.
            let m = (1 - d) / 2;
            let n = 1 - h * d;
            for j in 1..=m {
                rational +=
                    choose(m + n - j - 1, m - j) * r.pow(1 - 2 * j) / q(i64::from(1 - 2 * j));
            }
            // K_j is the odd primitive of (1-r²)^(-j).
            let mut k = q(0);
            let mut c = q(1) / q(2);
            for j in 1..=n {
                if j > 1 {
                    let denom = q(i64::from(2 * j - 2));
                    let scale = q(i64::from(2 * j - 3)) / &denom;
                    k = k * &scale + r / (denom * u.pow(j - 1));
                    c *= &scale;
                }
                let weight = choose(m + n - j - 1, n - j);
                rational += &weight * &k;
                log += weight * &c;
            }
        }
        let scale = x.pow(d);
        (g.rational == rational / &scale - q(1) / q(i64::from(d))
            && g.log == log / scale
            && (d < 0 || g.log.is_zero()))
        .then_some(())
    }
}

fn choose(n: i32, k: i32) -> Q {
    (1..=k.min(n - k)).fold(q(1), |a, j| a * q(i64::from(n + 1 - j)) / q(j.into()))
}
