//! Move the lower limit to a second zero of the boundary term.
//! The limit for the half step is derived in tools/v9/HALF_ORIGIN.md.
use super::{Kernel, Q, q};
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    /// Coefficients of 1 and 1/(4n-1), with an overall factor 1/n.
    pub weights: [Q; 2],
    /// Coefficient of pi/sqrt(3).
    pub multiple: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub base: super::Goal,
    pub proof: super::Proof,
    pub start: Q,
}

impl Proof {
    pub fn check(&self, goal: &Goal) -> Option<()> {
        let [u, v] = &goal.weights;
        let m = &goal.multiple;
        if self.base.kernel != Kernel::Quarter
            || m.is_zero()
            || [u, v, m, &self.start]
                .iter()
                .any(|x| !x.denom().is_positive() || x.numer().bits().max(x.denom().bits()) > 128)
            || &self.start * q(2) != q(1)
        {
            return None;
        }
        // The parent proves a polynomial identity on the entire translated grid.
        self.proof.check(&self.base)?;
        let [d, e, f] = self.proof.flux.as_slice() else {
            return None;
        };
        if e.is_zero() || !f.is_zero() || !(d + e * &self.start).is_zero() {
            return None;
        }
        let [a, b] = &self.base.weights;
        let c = &self.proof.shift;
        // The first unweighted term is 1/18. The translated sum is c*pi/(2*sqrt(3)).
        (q(4) * u * c == q(36) * m * b && (q(3) * u + v) * c == q(36) * m * (a + b * &self.start))
            .then_some(())
    }
}
