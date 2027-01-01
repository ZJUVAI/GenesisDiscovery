//! Equality of remainder sums at a fixed positive rational shift.
//! See tools/v9/SHIFTED_WZ.md for the two endpoint limits.
use super::{Goal, Kernel, Proof};
use serde::{Deserialize, Serialize};

/// Coefficients are indexed first by x power, then by n power.
/// The change adds (numerator/denominator - 1) times the base.
/// For Square the base is F. For Triple it is A, as defined in SHIFTED_WZ.md.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Change {
    pub parent: Goal,
    pub start: [u16; 2],
    pub numerator: [[i64; 9]; 6],
    pub denominator: [i64; 9],
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cancellation {
    pub parent: Proof,
    /// The actual polynomial is correction / scale.
    pub scale: u8,
    pub correction: [[i64; 6]; 4],
}

fn eval<const N: usize>(p: &[i64; N], n: i128) -> i128 {
    p.iter().rev().fold(0, |v, &a| v * n + i128::from(a))
}

impl Cancellation {
    pub fn check(&self, g: &Change) -> Option<()> {
        let [a, b] = g.start.map(i128::from);
        if !matches!(self.scale, 1 | 2 | 4)
            || a == 0
            || b == 0
            || g.denominator.iter().any(|&v| v < 0)
            || g.denominator.iter().all(|&v| v == 0)
        {
            return None;
        }
        self.parent.check(&g.parent)?;
        // For the step of two, H decays as x^(deg_x R - 2n).
        // At n=1 the quadratic and cubic rows must vanish.
        if g.parent.kernel == Kernel::Triple
            && self.correction[2..].iter().any(|row| eval(row, 1) != 0)
        {
            return None;
        }
        // The cleared boundary has n degree <= 5. Test coefficients
        // directly. The largest product has fewer than 113 bits.
        for (i, _) in self.correction[0].iter().enumerate() {
            if (0..=3)
                .map(|j| i128::from(self.correction[j][i]) * a.pow(j as u32) * b.pow(3 - j as u32))
                .sum::<i128>()
                != 0
            {
                return None;
            }
        }
        // Degree <= 8 in n and <= 5 in x (the x^6 terms cancel).
        // On this grid all intermediates are below 2^112 for i64 inputs.
        for n in 1..=9i128 {
            let den = eval(&g.denominator, n);
            let r = |x: i128| {
                self.correction
                    .iter()
                    .rev()
                    .fold(0, |v, p| v * x + eval(p, n))
            };
            for x in 1..=6i128 {
                let numerator = g.numerator.iter().rev().fold(0, |v, p| v * x + eval(p, n));
                let delta = match g.parent.kernel {
                    Kernel::HalfOrdinary | Kernel::HalfAlternating => return None,
                    Kernel::Square => (x + n) * (x * x * r(x + 1) - (x + 2 * n).pow(2) * r(x)),
                    Kernel::Triple => {
                        let w = x + n;
                        let z = x + 3 * n;
                        w * (w + 1) * r(x + 2) - z * (z + 1) * r(x)
                    }
                };
                if i128::from(self.scale) * (numerator - den) != delta {
                    return None;
                }
            }
        }
        Some(())
    }
}
