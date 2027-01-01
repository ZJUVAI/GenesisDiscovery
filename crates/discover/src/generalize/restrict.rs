//! Restrict a space of relations by forcing selected coordinates to zero.
use algebra::rational_nullspace_basis;
use num_rational::BigRational as Q;
use num_traits::Zero;

/// Return the unique relation up to scale. Normalize its last nonzero entry.
pub fn line(basis: &[Vec<Q>], absent: &[usize]) -> Option<Vec<Q>> {
    let width = basis.first()?.len();
    if basis.iter().any(|v| v.len() != width) || absent.iter().any(|&j| j >= width) {
        return None;
    }
    let matrix = absent
        .iter()
        .map(|&j| basis.iter().map(|v| v[j].clone()).collect())
        .collect();
    let weights = rational_nullspace_basis(matrix, basis.len())?;
    let [w] = weights.as_slice() else { return None };
    let mut v = vec![Q::zero(); width];
    for (x, row) in w.iter().zip(basis) {
        if !x.is_zero() {
            for (out, y) in v.iter_mut().zip(row) {
                *out += x * y;
            }
        }
    }
    let pivot = v.iter().rev().find(|x| !x.is_zero())?.clone();
    for x in &mut v {
        *x /= &pivot;
    }
    Some(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn restrict_a_plane() {
        let q = |x: i64| Q::from_integer(x.into());
        let b = [vec![q(1), q(1), q(0)], vec![q(1), q(0), q(1)]];
        assert_eq!(line(&b, &[0]), Some(vec![q(0), q(-1), q(1)]));
        for absent in [&[][..], &[0, 1], &[3]] {
            assert!(line(&b, absent).is_none());
        }
        assert!(line(&[vec![q(0)]], &[]).is_none());
    }
}
