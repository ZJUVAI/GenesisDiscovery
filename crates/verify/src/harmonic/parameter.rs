//! Check a differential equation for every coefficient and parameter.
use super::{Q, q, small};
use num_traits::Signed;
use serde::{Deserialize, Serialize};

/// Y = 1 + L sum (n!/(b)_n) z^n / n^s product_{j<n}(1+L/j^e).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Family {
    pub b: Q,
    pub s: u8,
    pub e: u8,
}

/// (A z+B z²) Y'' + (C+D z) Y' = L Y.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Equation {
    pub coefficients: [Q; 4],
}
impl Family {
    pub fn valid(&self) -> bool {
        small(&self.b)
            && self.b.is_positive()
            && (1..=4).contains(&self.s)
            && (1..=6).contains(&self.e)
    }
}
impl Equation {
    pub fn check(&self, g: &Family) -> Option<()> {
        if !g.valid() || !self.coefficients.iter().all(small) {
            return None;
        }
        let [a, b, c, d] = &self.coefficients;
        // At n=0, Y_1=L/g.b and Y_0=1.
        if c != &g.b {
            return None;
        }
        // After clearing denominators the degree in n is at most
        // s+e+3. The expression is affine in L.
        for i in 1..=i64::from(g.s + g.e) + 4 {
            let n = q(i);
            let next = q(i + 1);
            let k = n.pow(g.e.into());
            for l in [q(0), q(1)] {
                let left = (a * &n + c) * next.pow(2) * n.pow(g.s.into()) * (&k + &l);
                let right =
                    (l - b * &n * q(i - 1) - d * &n) * (&n + &g.b) * next.pow(g.s.into()) * &k;
                if left != right {
                    return None;
                }
            }
        }
        Some(())
    }

    /// Substitute z=sin²(t) or z=−sinh²(t). The first derivative
    /// disappears exactly when 2(C+Dz) is the derivative of Az+Bz².
    pub fn angle(&self, g: &Family) -> Option<()> {
        self.check(g)?;
        let [a, b, c, d] = &self.coefficients;
        (a == &q(1) && b == &q(-1) && c * q(2) == *a && d == b).then_some(())
    }
}

/// Coefficients are intercept + b * slope for every positive shift b.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShiftLaw {
    pub intercept: [Q; 4],
    pub slope: [Q; 4],
}

impl ShiftLaw {
    pub fn at(&self, b: &Q) -> Equation {
        Equation {
            coefficients: std::array::from_fn(|i| &self.intercept[i] + b * &self.slope[i]),
        }
    }

    pub fn check(&self, &[s, e]: &[u8; 2]) -> Option<()> {
        if !self.intercept.iter().chain(&self.slope).all(small) {
            return None;
        }
        // After substitution the cleared identity has degree at most
        // two in b. The initial condition has degree at most one.
        for b in [q(1), q(2), q(3)] {
            self.at(&b).check(&Family { b, s, e })?;
        }
        Some(())
    }
}
