//! Fit the numerator of a telescoping pair. All samples are rational.
//! Verification uses a separate degree argument and boundary calculation.
pub mod transfer;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::wz::{Goal, Kernel, Pair, Proof};
fn q(v: i64) -> Q {
    Q::from_integer(v.into())
}
fn relation(rows: Vec<Vec<Q>>, n: usize) -> Option<Vec<Q>> {
    let mut v = algebra::rational_nullspace_basis(rows, n + 1)?
        .into_iter()
        .find(|v| v[n].is_one())?;
    v.pop();
    Some(v)
}

pub(super) fn fit(kernel: Kernel) -> Option<Pair> {
    let mut rows = vec![];
    let len = match kernel {
        Kernel::Factorial { .. } => 4,
        Kernel::Product { .. } => 2,
    };
    for (m, k, t) in [
        (1i64, 0i64, 0i64),
        (2, 1, 0),
        (1, 2, -1),
        (3, 2, 0),
        (4, 1, -3),
        (2, 3, -2),
        (5, 4, -1),
        (3, 7, -3),
    ] {
        let u = 2 * m + k;
        let v = m + k;
        let den = q((v + 1).pow(2) - t);
        let row = match kernel {
            Kernel::Factorial { n, k: sign, linear } => {
                let ratio = q(v * v - t) / &den;
                let down = q(i64::from(n) * (m * m - t)) * &ratio / q(u * (u + 1));
                let across = q(i64::from(sign) * (k + 1)) * ratio / q(u);
                let r = if linear { 2 } else { 2 * m };
                let basis = |j: i64| [m * m, m * j, j * j, t];
                let mut row = basis(k)
                    .into_iter()
                    .zip(basis(k + 1))
                    .map(|(a, b)| &across * q(b) / q(r * (u + 1)) - q(a) / q(r * u))
                    .collect::<Vec<_>>();
                row.push(q(v.pow(linear as u32)) - down * q((v + 1).pow(linear as u32)));
                row
            }
            Kernel::Product { scale } => {
                let across = q((k + 1).pow(2) - t) / &den;
                let down = q(m * (m * m - i64::from(scale) * t)) / q(2 * (2 * m - 1)) / den;
                vec![
                    (&across - q(1)) * q(m),
                    across * q(k + 1) - q(k),
                    (q(1) - down) * q(2 * (2 * m - 1)),
                ]
            }
        };
        rows.push(row);
    }
    Some(Pair {
        kernel,
        coefficients: relation(rows, len)?,
        multiplier: q(1),
    })
}
fn column(p: &Pair, s: &Goal) -> [Q; 3] {
    let mut target = q(1);
    let (constant, local, prefix) = match p.kernel {
        Kernel::Factorial { n, k, .. } => {
            if k < 0 {
                target -= q(2).pow(1 - i32::from(s.order));
            }
            let c = q(i64::from(n)) / q(2);
            let f = &c * &p.coefficients[0];
            (f.clone(), &f + c * &p.coefficients[3], -f)
        }
        Kernel::Product { scale } => {
            let f = p.coefficients[0].clone();
            (f.clone(), f.clone(), f * q(1 - i64::from(scale)))
        }
    };
    target /= q(match s.order {
        2 => 6,
        4 => 90,
        _ => 1,
    });
    if s.order < 4 {
        [constant, q(0), target]
    } else {
        [local - &prefix, prefix, target]
    }
}
pub fn search(s: &Goal) -> Option<Proof> {
    if !(2..=5).contains(&s.order) {
        return None;
    }
    let mut kernels = vec![];
    for k in [1, -1] {
        kernels.push(Kernel::Factorial {
            n: if s.alternating { -1 } else { 1 },
            k,
            linear: s.order.is_multiple_of(2),
        });
    }
    if !s.alternating && s.order.is_multiple_of(2) {
        kernels.extend((1..=8).map(|scale| Kernel::Product { scale }));
    }
    let target = [
        s.weights[0].clone(),
        s.weights[1].clone(),
        s.multiple.clone(),
    ];
    let mut pairs = vec![];
    let mut columns = vec![];
    for p in kernels.into_iter().filter_map(fit) {
        columns.push(column(&p, s));
        pairs.push(p);
        let rows = (0..3)
            .map(|i| {
                columns
                    .iter()
                    .map(|v| v[i].clone())
                    .chain([-&target[i]])
                    .collect()
            })
            .collect();
        if let Some(coeff) = relation(rows, pairs.len()) {
            let w = Proof {
                pairs: pairs
                    .iter()
                    .zip(coeff)
                    .filter(|(_, v)| !v.is_zero())
                    .map(|(p, m)| Pair {
                        multiplier: m,
                        ..p.clone()
                    })
                    .collect(),
            };
            if w.check(s).is_some() {
                return Some(w);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn derivatives_need_the_correct_pair_and_order() -> crate::Result<()> {
        let mut g = Goal {
            order: 5,
            alternating: true,
            weights: [q(9), q(-5)],
            multiple: q(-2),
        };
        let mut w = search(&g).ok_or("no derivative proof")?;
        g.order = 3;
        assert!(w.check(&g).is_none());
        g.order = 5;
        w.pairs[0].coefficients[1] += q(1);
        assert!(w.check(&g).is_none());
        Ok(())
    }
    #[test]
    fn both_kernels_are_needed_for_the_combined_weight() -> crate::Result<()> {
        let g = Goal {
            order: 4,
            alternating: false,
            weights: [q(2), q(3)],
            multiple: q(1) / q(36),
        };
        let mut w = search(&g).ok_or("no combined proof")?;
        assert_eq!(w.pairs.len(), 2);
        w.pairs.pop();
        assert!(w.check(&g).is_none());
        Ok(())
    }
}
