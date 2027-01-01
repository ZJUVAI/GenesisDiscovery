//! Learn a rational WZ multiplier. The fit sees no catalog weights.
pub mod cancellation;
pub mod centered;
pub mod diagonal;
pub mod endpoint;
pub mod periodic;
pub mod tail;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::shifted_wz::{Goal, Kernel, Proof};
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn basis(n: i64, x: i64) -> [i64; 10] {
    [
        1,
        n,
        x,
        n * n,
        n * x,
        x * x,
        n * n * n,
        n * n * x,
        n * x * x,
        x * x * x,
    ]
}
pub(super) fn sample(kernel: Kernel, n: i64, x: i64) -> Vec<Q> {
    let (step, across, here, down) = match kernel {
        Kernel::HalfOrdinary | Kernel::HalfAlternating => {
            let sign = kernel.half_sign().unwrap_or_default();
            let a = x + 2 * n - 1;
            let c = x + n - 1;
            (
                1,
                -q(sign * x * c) / q(a * (a + 1) * (c + 1)),
                q(1) / q(a),
                q(sign * n * n * c) / q(a * (a + 1) * (c + 1)),
            )
        }
        Kernel::Square => {
            let a = x + 2 * n - 1;
            let c = x + n - 1;
            let r = q(x * x * c) / q(a * a * (c + 1));
            (
                1,
                r / q((a + 1).pow(2)),
                q(1) / q(a * a),
                q(n.pow(4) * c) / q(a * a * (a + 1).pow(2) * (c + 1)),
            )
        }
        Kernel::Triple => {
            let u = 2 * n + x - 2;
            let v = 3 * n + x - 1;
            let w = n + x - 1;
            let across = q(w * (w + 1)) / q(v * (v + 1));
            let down = -q(n * (n + 1) * w) / q(v * (v + 1) * (v + 2));
            let base = q(2 * u + 1) / q(u * (u + 1));
            let next = q(2 * u + 5) / q((u + 2) * (u + 3));
            (
                2,
                across / q((u + 2) * (u + 3) * (v + 2)) / &base,
                q(1) / q(u * (u + 1) * v) / &base,
                down * next / base,
            )
        }
    };
    let mut row = basis(n, x + step)
        .into_iter()
        .zip(basis(n, x))
        .map(|(p, b)| &across * q(p) - &here * q(b))
        .collect::<Vec<_>>();
    row.push(Q::one() - &down);
    row.push(q(n) * (Q::one() - down));
    row
}
pub fn infer(kernel: Kernel) -> Option<Proof> {
    let mut rows = vec![];
    for n in 1..=5i64 {
        for x in 1..=5i64 {
            rows.push(sample(kernel, n, x));
        }
    }
    if kernel.half_sign().is_some() {
        // Try constant denominators before linear ones. A nonminimal
        // denominator can give a space of equivalent multiples.
        for count in 1..=2 {
            let grid = rows
                .iter()
                .map(|r| {
                    let mut row = r[..6].to_vec();
                    row.extend_from_slice(&r[10..10 + count]);
                    row
                })
                .collect();
            let space = algebra::rational_nullspace_basis(grid, 6 + count)?;
            if let [v] = space.as_slice() {
                let p = Proof {
                    kernel,
                    numerator: std::array::from_fn(|i| if i < 6 { v[i].clone() } else { q(0) }),
                    denominator: [v[6].clone(), v.get(7).cloned().unwrap_or_else(Q::zero)],
                };
                if p.identity().is_some() {
                    return Some(p);
                }
            }
        }
        return None;
    }
    let space = algebra::rational_nullspace_basis(rows, 12)?;
    let [v] = space.as_slice() else {
        return None;
    };
    let p = Proof {
        kernel,
        numerator: std::array::from_fn(|i| v[i].clone()),
        denominator: [v[10].clone(), v[11].clone()],
    };
    p.identity()?;
    Some(p)
}

/// Fit the two boundary weights with the zeta coefficient fixed to one.
pub fn reverse(p: &Proof) -> Option<Goal> {
    p.identity()?;
    let value = |n: i64| {
        let top: Q = basis(n, 1)
            .into_iter()
            .zip(&p.numerator)
            .map(|(a, b)| q(a) * b)
            .sum();
        let den = &p.denominator[0] + q(n) * &p.denominator[1];
        match p.kernel {
            Kernel::HalfOrdinary | Kernel::HalfAlternating => {
                let half: Q = basis(n, 1)
                    .into_iter()
                    .zip([1, 1, 2, 1, 2, 4])
                    .zip(&p.numerator)
                    .map(|((a, b), c)| q(a) * c / q(b))
                    .sum();
                if p.kernel == Kernel::HalfAlternating {
                    half / (q(2) * den)
                } else {
                    -q(4) * half / den
                }
            }
            Kernel::Square => top * q(2 * n - 1) / (q(n * n) * den),
            Kernel::Triple => -q(6) * top / (q(n) * den),
        }
    };
    // W(n) = (2n-1)u + n v. Evaluate the half-shift basis
    // only for automatically fitted polynomials of degree <= 2.
    let u = value(2) - q(2) * value(1);
    let v = value(1) - &u;
    let g = Goal {
        kernel: p.kernel,
        weights: [u, v],
        multiple: Q::one(),
    };
    p.check(&g)?;
    Some(g)
}
pub fn search(g: &Goal) -> Option<Proof> {
    let p = infer(g.kernel)?;
    let fit = reverse(&p)?;
    if g.multiple.is_zero() || fit.weights.map(|x| x * &g.multiple) != g.weights {
        return None;
    }
    p.check(g)?;
    Some(p)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn both_half_shifts() -> crate::Result<()> {
        for (kernel, weights) in [
            (Kernel::HalfAlternating, [q(1) / q(8), q(1) / q(2)]),
            (Kernel::HalfOrdinary, [q(-2), q(-6)]),
        ] {
            let mut p = infer(kernel).ok_or("half shift fit")?;
            let mut g = reverse(&p).ok_or("half boundary")?;
            assert_eq!(g.weights, weights);
            assert!(search(&g).is_some());
            g.weights.swap(0, 1);
            assert!(p.check(&g).is_none());
            p.numerator[9] = q(1);
            assert!(p.identity().is_none());
        }
        Ok(())
    }
    #[test]
    fn second_kernel_and_wrong_domain() -> crate::Result<()> {
        let mut p = infer(Kernel::Triple).ok_or("fit")?;
        let g = reverse(&p).ok_or("boundary")?;
        assert_eq!(g.weights, [q(-24), q(-36)]);
        assert!(p.enclose(&q(1), 1, 1).is_none());
        p.kernel = Kernel::Square;
        assert!(p.check(&g).is_none());
        Ok(())
    }
    #[test]
    fn reverse_and_reject_mutations() -> crate::Result<()> {
        let p = infer(Kernel::Square).ok_or("fit failed")?;
        let g = reverse(&p).ok_or("no boundary")?;
        assert_eq!(g.weights, [q(11) / q(4), q(2)]);
        assert!(search(&g).is_some());
        for i in 0..10 {
            let mut bad = p.clone();
            bad.numerator[i] += q(1);
            assert!(bad.check(&g).is_none());
        }
        let mut bad = p.clone();
        bad.denominator = [q(0), q(0)];
        bad.numerator = std::array::from_fn(|_| q(0));
        assert!(bad.identity().is_none());
        let mut bad = g.clone();
        bad.weights.swap(0, 1);
        assert!(p.check(&bad).is_none());
        Ok(())
    }
}
