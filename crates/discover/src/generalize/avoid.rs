//! Find a rational solution of linear equations off a finite list of hyperplanes.
//! Last column is the constant. The returned vector ends in one.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};

pub fn solve(
    equations: Vec<Vec<Q>>,
    cols: usize,
    avoid: &[Vec<Q>],
    compact: bool,
) -> Option<(Vec<Q>, usize)> {
    if cols == 0 || avoid.iter().any(|v| v.len() != cols) {
        return None;
    }
    let mut basis = algebra::rational_nullspace_basis(equations, cols)?;
    let index = basis.iter().position(|b| b[cols - 1].is_one())?;
    let base = basis.remove(index);
    let (base, basis) = if compact {
        super::compact::compact(&base, &basis)?
    } else {
        (base, basis)
    };
    // Along base + t v1 + ... + t^k vk, a nonzero linear form has
    // at most k roots. An identically zero form makes the problem infeasible.
    let dot = |a: &[Q], b: &[Q]| a.iter().zip(b).map(|(x, y)| x * y).sum::<Q>();
    let forms: Vec<Vec<Q>> = avoid
        .iter()
        .map(|row| {
            std::iter::once(&base)
                .chain(&basis)
                .map(|b| dot(row, b))
                .collect()
        })
        .collect();
    if forms.iter().any(|f| f.iter().all(Zero::is_zero)) {
        return None;
    }
    for t in 0..=basis.len().checked_mul(avoid.len())? {
        let z = Q::from_integer(t.into());
        if forms.iter().any(|row| {
            row.iter()
                .rev()
                .fold(Q::zero(), |p, q| p * &z + q)
                .is_zero()
        }) {
            continue;
        }
        let mut result = base;
        let mut power = z.clone();
        for b in &basis {
            for (a, c) in result.iter_mut().zip(b) {
                *a += &power * c;
            }
            power *= &z;
        }
        return Some((result, t));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(a: [i64; 3]) -> Vec<Q> {
        a.into_iter().map(|x| Q::from_integer(x.into())).collect()
    }
    #[test]
    fn reject_forced_zeros_and_escape_multiple_exceptions() {
        let a = vec![row([1, 1, -3])];
        assert!(solve(a.clone(), 3, &a, false).is_none());
        let bad = [row([0, 1, 0]), row([0, 1, -1]), row([1, 0, -1])];
        assert_eq!(solve(a, 3, &bad, false), Some((row([0, 3, 1]), 3)));
    }
}
