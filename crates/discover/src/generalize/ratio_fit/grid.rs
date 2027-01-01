//! Find independent probes by increasing total coordinate and fit a dimension law.
use super::{Q, basis};
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::{One, Zero};
use verify::relative::{Point, grid::Basis};

pub(super) fn add(rows: &mut [Option<Vec<Z>>], mut v: Vec<Z>) -> bool {
    for (j, slot) in rows.iter_mut().enumerate() {
        if v[j].is_zero() {
            continue;
        }
        let Some(w) = slot else {
            *slot = Some(v);
            return true;
        };
        let g = v[j].gcd(&w[j]);
        let a = &v[j] / &g;
        let b = &w[j] / &g;
        for i in j..v.len() {
            v[i] = &b * &v[i] - &a * &w[i];
        }
        let c = v[j + 1..].iter().fold(Z::zero(), |a, b| a.gcd(b));
        if c > Z::one() {
            for t in &mut v[j + 1..] {
                *t /= &c;
            }
        }
    }
    false
}

pub fn discover(d: u8) -> Option<Basis> {
    if !(1..=5).contains(&d) {
        return None;
    }
    let n = usize::from((d + 1) * (d + 2) / 2);
    let mut rows = vec![None; n * (n - 1) / 2];
    let mut points = Vec::<Point>::new();
    for s in [1, 0] {
        for total in 2..=4 * d {
            for x in 1..=2 * d {
                if total <= x || total - x > 2 * d {
                    continue;
                }
                let y = total - x;
                let a = basis(x, y);
                let b = basis(x + 1, y + s);
                let mut v = Vec::new();
                for j in 1..n {
                    for i in 0..j {
                        v.push(a[i].numer() * b[j].numer() - b[i].numer() * a[j].numer());
                    }
                }
                if add(&mut rows, v) {
                    points.push([x, y, s]);
                }
            }
        }
    }
    let proof = Basis { points };
    proof.check(&d)?;
    Some(proof)
}

pub fn fit(samples: &[(u8, Basis)]) -> Option<Vec<Q>> {
    for (d, w) in samples {
        w.check(d)?;
    }
    for degree in 0..samples.len() {
        let rows = samples
            .iter()
            .map(|(d, w)| {
                let x = Q::from_integer((*d).into());
                (0..=degree)
                    .map(|k| x.pow(k as i32))
                    .chain([Q::from_integer(-Z::from(w.points.len()))])
                    .collect()
            })
            .collect();
        if let Some(v) = crate::generalize::series::unique(rows, degree + 2, degree + 1) {
            return Some(v[..=degree].to_vec());
        }
    }
    None
}

/// Visit both children of each reached point. Keep the first incoming edge.
/// A constant response certifies that the tree fixes all coefficients.
/// Keep the other rows for paths blocked by zeros.
pub fn connected(d: u8, basis: &Basis) -> Option<Vec<Point>> {
    use std::collections::{BTreeSet, VecDeque};
    use verify::relative::{Goal, unique};
    basis.check(&d)?;
    let n = usize::from((d + 1) * (d + 2) / 2);
    let mut starts = VecDeque::from([(1, 1)]);
    let mut seen = BTreeSet::from([(1, 1)]);
    let mut points = Vec::new();
    while seen.len() < n {
        let (x, y) = starts.pop_front()?;
        for &[i, j, s] in &basis.points {
            if (i, j) == (x, y) && seen.insert((x + 1, y + s)) {
                points.push([x, y, s]);
                starts.push_back((x + 1, y + s));
                if seen.len() == n {
                    break;
                }
            }
        }
    }
    let mut constant = vec![Q::zero(); n];
    constant[0] = Q::one();
    let goal = Goal {
        degree: d,
        anchor: Q::one(),
        samples: points.iter().map(|&p| (p, [Q::one(), Q::one()])).collect(),
    };
    unique(&constant, &goal)?;
    let tree: BTreeSet<_> = points.iter().copied().collect();
    points.extend(basis.points.iter().copied().filter(|p| !tree.contains(p)));
    Some(points)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn completeness() -> crate::Result<()> {
        let mut w = discover(2).ok_or("missing grid")?;
        assert_eq!(w.points.len(), 15);
        w.points.pop();
        assert!(w.check(&2).is_none());
        w.points.push(w.points[0]);
        assert!(w.check(&2).is_none());
        Ok(())
    }
}
