//! Fit a telescope from the factorial ratios, then recover the boundary.
use super::{basis, q};
use num_rational::BigRational as Q;
use verify::shifted_wz::diagonal::{Goal, Proof};

pub fn fit() -> Option<Proof> {
    let mut samples = vec![];
    for n in 1..=4 {
        for y in 2..=5 {
            let ratio = q(y) * q(2 * (y + n) - 1) / q(2 * y + 1) / q(y + 2 * n + 1);
            let diff = (q((y + 2 * n - 1) * (y + 2 * n)) - q(2 * n * (2 * y + 2 * n - 1))) / q(y);
            let mut row: Vec<_> = basis(n, y)
                .into_iter()
                .zip(basis(n, y + 1))
                .take(6)
                .map(|(a, b)| q(a) - &ratio * q(b))
                .collect();
            row.extend([-&diff, -diff * q(n)]);
            samples.push(row);
        }
    }
    let space = algebra::rational_nullspace_basis(samples, 8)?;
    let [v] = space.as_slice() else { return None };
    Some(Proof {
        numerator: std::array::from_fn(|i| v[i].clone()),
        denominator: [v[6].clone(), v[7].clone()],
    })
}

pub fn reverse(p: &Proof) -> Option<Goal> {
    p.identity()?;
    let value = |n| {
        let top: Q = basis(n, n)
            .into_iter()
            .zip(&p.numerator)
            .map(|(a, b)| q(a) * b)
            .sum();
        q(6) * (q(4 * n - 1) + top / (q(2) * (&p.denominator[0] + q(n) * &p.denominator[1])))
    };
    let u = value(2) - q(2) * value(1);
    let v = value(1) - q(3) * &u;
    let g = Goal {
        weights: [u, v],
        multiple: q(1),
    };
    p.check(&g)?;
    Some(g)
}

pub fn search(g: &Goal) -> Option<Proof> {
    let p = fit()?;
    let predicted = reverse(&p)?;
    if predicted.weights.map(|v| v * &g.multiple) != g.weights {
        return None;
    }
    p.check(g)?;
    Some(p)
}

/// Look for a line of equal steps. Fit the remaining factor on a small grid.
pub fn crossing(p: &Proof) -> Option<verify::shifted_wz::diagonal::Crossing> {
    use verify::shifted_wz::diagonal::Crossing;
    p.identity()?;
    let score = |n: i64, y: i64| {
        let top: Q = basis(n, y)
            .into_iter()
            .zip(&p.numerator)
            .map(|(a, b)| q(a) * b)
            .sum();
        top * q(y)
            - (&p.denominator[0] + q(n) * &p.denominator[1]) * q((y + 2 * n - 1) * (y + 2 * n))
    };
    for slope in 1..=12 {
        if score(1, slope) != q(0) {
            continue;
        }
        let mut rows = vec![];
        for n in 1..=3 {
            for y in 1..=4 {
                let mut row: Vec<_> = basis(n - 1, y)
                    .into_iter()
                    .take(6)
                    .map(|a| q(a * (y - slope * n)))
                    .collect();
                row.push(-score(n, y));
                rows.push(row);
            }
        }
        let space = algebra::rational_nullspace_basis(rows, 7)?;
        let [v] = space.as_slice() else { continue };
        if v[6] == q(0) {
            continue;
        }
        let law = Crossing {
            slope: q(slope),
            cofactor: std::array::from_fn(|i| &v[i] / &v[6]),
        };
        if law.check(p).is_some() {
            return Some(law);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recover_then_damage() -> Result<(), &'static str> {
        let p = fit().ok_or("fit failed")?;
        let mut g = reverse(&p).ok_or("no boundary")?;
        assert_eq!(g.weights, [q(21) / q(2), q(-9)]);
        for i in 0..8 {
            let mut bad = p.clone();
            if i < 6 {
                bad.numerator[i] += q(1);
            } else {
                bad.denominator[i - 6] += q(1);
            }
            assert!(bad.check(&g).is_none());
        }
        g.weights[0] += q(1);
        assert!(p.check(&g).is_none());
        g.multiple = q(0);
        g.weights = [q(0), q(0)];
        assert!(p.check(&g).is_none());
        Ok(())
    }
}
