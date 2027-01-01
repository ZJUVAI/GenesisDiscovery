//! Verify exact linear dependencies between series statements.
//!
//! Each weight applies to `(sum / target_multiple) - target`.
//! No numerical constants or floating-point approximations enter the check.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Compact tuple representation of a hypergeometric or harmonic series row.
///
/// Field layout:
/// - `0`: four normalized factorial-ratio exponents (each with magnitude at most 7)
/// - `1`, `2`: geometric rate numerator `a` and positive denominator `b` with `|a| < b`
/// - `3`: common inverse-index power `s <= 4`
/// - `4`, `5`: first two atom identifiers
/// - `6`, `7`: integer weights for the first two atoms
/// - `8`: true when the sum starts at `n = 0`
/// - `9`: non-empty target constant label
/// - `10`, `11`: non-zero numerator `p` and positive denominator `q` of the target multiple
/// - `12`, `13`: optional third atom identifier and integer weight
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct SeriesRow(
    pub [i8; 4],
    pub i32,
    pub i32,
    pub u8,
    pub u8,
    pub u8,
    pub i32,
    pub i32,
    pub bool,
    pub String,
    pub i32,
    pub i32,
    #[serde(default)] pub u8,
    #[serde(default)] pub i32,
);

/// Linear denominator factors `(m, d)` representing `m * n + d` for shifted-pole atoms.
pub const SHIFT: [(i32, i32); 12] = [
    (1, 1),
    (2, -1),
    (2, 1),
    (3, -2),
    (3, -1),
    (3, 1),
    (3, 2),
    (4, -3),
    (4, -1),
    (4, 1),
    (6, -5),
    (6, -1),
];

fn q(n: i32) -> BigRational {
    BigRational::from_integer(n.into())
}

#[derive(Default)]
struct Block {
    terms: Vec<(BigRational, u8, u8)>,
    poles: [u8; 12],
    power: u8,
}

impl Block {
    fn is_identically_zero(&self) -> bool {
        // A common denominator is n^power times the product of all shifted pole factors.
        // At most one extra factor of n occurs in a numerator (atom 0).
        let degree: i32 =
            i32::from(self.power) + 1 + self.poles.iter().map(|&p| i32::from(p)).sum::<i32>();
        (1..=degree + 1).all(|i| {
            let n = q(i);
            self.terms
                .iter()
                .map(|(c, s, a)| {
                    let factor = match *a {
                        0..=6 => n.pow(1 - i32::from(*a)),
                        7..=18 => BigRational::one(),
                        k => {
                            let (m, d) = SHIFT[usize::from((k - 19) % 12)];
                            q(m * i + d).pow(if k < 31 { -1 } else { -2 })
                        }
                    };
                    c * factor / n.pow(i32::from(*s))
                })
                .sum::<BigRational>()
                .is_zero()
        })
    }
}

/// Check that a weighted combination of series rows vanishes identically.
///
/// Returns `Some(())` when all of the following hold:
/// - `rows` has between 2 and 156 entries, `rows[0].1 == 1`, and every weight is non-zero.
/// - Every row obeys the rate, exponent, power, multiple, atom, and `n = 0` bounds.
/// - The combined `n = 0` constant term is zero.
/// - Every target label cancels to zero across the weighted rows.
/// - Each `(exponents, rate, harmonic_atom)` block vanishes at `1..=degree + 1`, where
///   every denominator is non-zero, proving the rational summand is identically zero.
pub fn check_linear_dependency(rows: &[(SeriesRow, BigRational)]) -> Option<()> {
    if !(2..=156).contains(&rows.len()) || rows[0].1 != BigRational::one() {
        return None;
    }
    let mut blocks = BTreeMap::<([i8; 4], BigRational, u8), Block>::new();
    let mut targets = BTreeMap::<&str, BigRational>::new();
    let mut constant = BigRational::zero();

    for (r, w) in rows {
        if !w.denom().is_positive()
            || w.is_zero()
            || r.1 == 0
            || r.2 <= 0
            || r.1.unsigned_abs() >= r.2 as u32
            || r.10 == 0
            || r.11 <= 0
            || r.3 > 4
            || r.9.is_empty()
            || r.0.iter().any(|a| a.unsigned_abs() > 7)
            || (r.6 == 0 && r.7 == 0 && r.13 == 0)
        {
            return None;
        }
        *targets.entry(r.9.as_str()).or_default() += w;
        let scale = w * q(r.11) / q(r.10);
        for (a, c) in [(r.4, r.6), (r.5, r.7), (r.12, r.13)] {
            if c == 0 {
                continue;
            }
            if a > 42 {
                return None;
            }
            if r.8 {
                if r.3 != 0 || a > 1 {
                    return None;
                }
                if a == 1 {
                    constant += &scale * q(c);
                }
            }
            let harmonic = if (7..=18).contains(&a) { a } else { 0 };
            let block = blocks.entry((r.0, q(r.1) / q(r.2), harmonic)).or_default();
            block.power = block.power.max(r.3 + a.min(6).saturating_sub(1));
            if a >= 19 {
                let k = usize::from((a - 19) % 12);
                block.poles[k] = block.poles[k].max(if a >= 31 { 2 } else { 1 });
            }
            block.terms.push((&scale * q(c), r.3, a));
        }
    }

    (constant.is_zero()
        && targets.values().all(Zero::is_zero)
        && blocks.values().all(Block::is_identically_zero))
    .then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    fn base_row(s: u8, a1: u8, c1: i32, a2: u8, c2: i32, target: &str) -> SeriesRow {
        SeriesRow(
            [0, 0, 0, 0],
            1,
            2,
            s,
            a1,
            a2,
            c1,
            c2,
            false,
            target.to_string(),
            1,
            1,
            0,
            0,
        )
    }

    #[test]
    fn accepts_valid_partial_fraction_dependency() {
        // 1/(n*(n+1)) = 1/n - 1/(n+1).
        // Row 0: sum of 1/(n*(n+1)) = T (s=1, atom 19 = 1/(n+1))
        // Row 1: sum of 1/n - 1/(n+1) = T (s=0, atom 2 = 1/n, atom 19 = 1/(n+1))
        let r0 = base_row(1, 19, 1, 0, 0, "t");
        let r1 = base_row(0, 2, 1, 19, -1, "t");
        let rows = vec![(r0, rat(1, 1)), (r1, rat(-1, 1))];
        assert_eq!(check_linear_dependency(&rows), Some(()));
    }

    #[test]
    fn rejects_mutated_weight() {
        let r0 = base_row(1, 19, 1, 0, 0, "t");
        let r1 = base_row(0, 2, 1, 19, -1, "t");
        let rows = vec![(r0, rat(1, 1)), (r1, rat(-2, 1))];
        assert_eq!(check_linear_dependency(&rows), None);
    }

    #[test]
    fn rejects_invalid_rate_ge_one() {
        let mut r0 = base_row(0, 2, 1, 0, 0, "t");
        let mut r1 = base_row(0, 2, 1, 0, 0, "t");
        r0.1 = 2;
        r0.2 = 2;
        r1.1 = 2;
        r1.2 = 2;
        assert_eq!(
            check_linear_dependency(&[(r0.clone(), rat(1, 1)), (r1.clone(), rat(-1, 1))]),
            None
        );
        r0.1 = -3;
        r1.1 = -3;
        assert_eq!(
            check_linear_dependency(&[(r0, rat(1, 1)), (r1, rat(-1, 1))]),
            None
        );
    }

    #[test]
    fn rejects_mismatched_target() {
        let r0 = base_row(0, 2, 1, 0, 0, "ln2");
        let r1 = base_row(0, 2, 1, 0, 0, "ln3");
        assert_eq!(
            check_linear_dependency(&[(r0, rat(1, 1)), (r1, rat(-1, 1))]),
            None
        );
    }

    #[test]
    fn rejects_invalid_n0_constant_term() {
        // Row with n=0 enabled and non-zero constant mismatch.
        let mut r0 = base_row(0, 1, 1, 0, 0, "t");
        r0.8 = true;
        let r1 = base_row(0, 1, 1, 0, 0, "t");
        assert_eq!(
            check_linear_dependency(&[(r0.clone(), rat(1, 1)), (r1, rat(-1, 1))]),
            None
        );

        // Row with n=0 enabled and disallowed atom > 1.
        let mut bad_atom = base_row(0, 2, 1, 0, 0, "t");
        bad_atom.8 = true;
        assert_eq!(
            check_linear_dependency(&[(bad_atom.clone(), rat(1, 1)), (bad_atom, rat(-1, 1))]),
            None
        );

        // Row with n=0 enabled and disallowed power s > 0.
        let mut bad_power = base_row(1, 1, 1, 0, 0, "t");
        bad_power.8 = true;
        assert_eq!(
            check_linear_dependency(&[(bad_power.clone(), rat(1, 1)), (bad_power, rat(-1, 1))]),
            None
        );
    }

    #[test]
    fn rejects_fewer_than_two_rows() {
        let r0 = base_row(0, 2, 1, 0, 0, "t");
        assert_eq!(check_linear_dependency(&[]), None);
        assert_eq!(check_linear_dependency(&[(r0, rat(1, 1))]), None);
    }

    #[test]
    fn rejects_zero_rate_and_empty_summands() {
        let mut zero_rate = base_row(0, 2, 1, 0, 0, "t");
        zero_rate.1 = 0;
        assert_eq!(
            check_linear_dependency(&[(zero_rate.clone(), rat(1, 1)), (zero_rate, rat(-1, 1))]),
            None
        );

        let empty = base_row(0, 2, 0, 0, 0, "t");
        assert_eq!(
            check_linear_dependency(&[(empty.clone(), rat(1, 1)), (empty, rat(-1, 1))]),
            None
        );
    }
}
