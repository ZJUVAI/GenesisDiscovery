//! Infer a differential reduction from checked antiderivatives.
use super::{Proof, Q, q};
use num_traits::{ToPrimitive, Zero};
use verify::binomial_log::odd::{Goal, Rule};

fn derivative(w: &Proof, r: &Q, negative: bool) -> Q {
    let u = q(1) - r * r;
    if negative {
        let mut d = q(1) / (r * r) + &w.log / &u;
        for (i, c) in w.poles.iter().enumerate() {
            d += c * (q(1) + q(2 * i as i64 + 1) * r * r) / u.pow(i as i32 + 2);
        }
        d
    } else {
        w.polynomial
            .iter()
            .enumerate()
            .map(|(i, c)| c * q(2 * i as i64 + 1) * r.pow(2 * i as i32))
            .sum()
    }
}

pub fn learn(parents: &[Proof]) -> Option<Rule> {
    if !(2..=6).contains(&parents.len()) {
        return None;
    }
    for (i, w) in parents.iter().enumerate() {
        w.primitives(i as u8 + 1)?;
    }
    let mut samples = vec![];
    for (i, pair) in parents.windows(2).enumerate() {
        for negative in [false, true] {
            let (a, b, up, down) = if negative {
                (-2, -3 - i as i32, 0, 1)
            } else {
                (0, i as i32, 1, 0)
            };
            for den in 2..=5 {
                let r = q(1) / q(den);
                let mut row = vec![];
                for index in [up, down] {
                    let v = derivative(&pair[index], &r, negative);
                    row.extend([v.clone(), &v * q(a.into()), &v * q(b.into())]);
                }
                samples.push((a, b, r, row));
            }
        }
    }
    for p in [-1, 1, 3] {
        for s in 0..=2 {
            let rows = samples
                .iter()
                .map(|(a, b, r, row)| {
                    let u = q(1) - r * r;
                    let mut values = row.clone();
                    values.push(
                        -r.pow(a + p - 1)
                            * u.pow(b + s - 1)
                            * (q((a + p).into()) * u - q((2 * (b + s)).into()) * r * r),
                    );
                    values
                })
                .collect();
            let basis = algebra::rational_nullspace_basis(rows, 7)?;
            let [v] = basis.as_slice() else {
                continue;
            };
            if v[6].is_zero() {
                continue;
            }
            let coeff = |i: usize| {
                let x = &v[i] / &v[6];
                x.is_integer().then(|| x.to_integer().to_i32()).flatten()
            };
            let Some(c) = (0..6).map(coeff).collect::<Option<Vec<_>>>() else {
                continue;
            };
            let w = Rule {
                powers: [p, s],
                left: [c[0], c[1], c[2]],
                right: [c[3], c[4], c[5]],
            };
            if w.identity().is_some() {
                return Some(w);
            }
        }
    }
    None
}

pub fn predict(w: &Rule, h: u8, shift: i8, r: Q) -> Option<Goal> {
    w.identity()?;
    let d = i32::from(shift);
    let j = i32::from(h);
    if !(1..=12).contains(&h)
        || d % 2 == 0
        || d.abs() > 15
        || j * d.abs() > 72
        || r <= q(0)
        || r.numer().bits().max(r.denom().bits()) > 16
        || q(i64::from(2 * j + 1)) * &r * &r >= q(1)
    {
        return None;
    }
    let u = q(1) - &r * &r;
    let a = d - 1;
    let mut b = if d > 0 { 0 } else { -1 };
    let mut v = q(0);
    let mut c = q(0);
    if d > 0 {
        v = r.pow(d) / q(d.into());
    } else {
        c = q(1) / q(2);
        for i in (d..0).step_by(2) {
            v += r.pow(i) / q(i.into());
        }
    }
    let end = j * d - 1;
    while b != end {
        let lo = if d > 0 { b } else { b - 1 };
        let eval = |[k, x, y]: [i32; 3]| q(i64::from(k + x * a + y * lo));
        let rhs = r.pow(a + w.powers[0]) * u.pow(lo + w.powers[1]);
        let (l, m) = if d > 0 {
            (eval(w.left), eval(w.right))
        } else {
            (eval(w.right), eval(w.left))
        };
        if l.is_zero() {
            return None;
        }
        v = (rhs - &m * v) / &l;
        c = -m * c / l;
        b += d.signum();
    }
    let scale = (&r * u.pow(j)).pow(d);
    let g = Goal {
        h,
        shift,
        r,
        rational: v / &scale - q(1) / q(d.into()),
        log: c / scale,
    };
    w.check(&g)?;
    Some(g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::binomial_log::fit;
    #[test]
    fn identify_and_perturb() -> crate::Result<()> {
        let mut parents = (1..=3)
            .map(fit)
            .collect::<Option<Vec<_>>>()
            .ok_or("source")?;
        assert!(learn(&parents[..2]).is_none());
        let law = learn(&parents).ok_or("missing law")?;
        parents[0].log += q(1);
        assert!(learn(&parents).is_none());
        for d in [-15, -3, -1, 1, 3, 15] {
            let g = predict(&law, 3, d, q(2) / q(9)).ok_or("prediction")?;
            let mut bad = g.clone();
            bad.rational += q(1);
            assert!(law.check(&bad).is_none());
            bad = g.clone();
            bad.log += q(1);
            assert!(law.check(&bad).is_none());
            bad = g.clone();
            bad.shift = i8::MIN;
            assert!(law.check(&bad).is_none());
            bad = g.clone();
            bad.r = q(1);
            assert!(law.check(&bad).is_none());
            for i in 0..3 {
                let mut altered = law.clone();
                altered.left[i] += 1;
                assert!(altered.check(&g).is_none());
                let mut altered = law.clone();
                altered.right[i] -= 1;
                assert!(altered.check(&g).is_none());
            }
            for powers in [[1, 0], [3, 1], [-1, 1], [i32::MIN, 1]] {
                let mut altered = law.clone();
                altered.powers = powers;
                assert!(altered.check(&g).is_none());
            }
        }
        assert!(predict(&law, 4, 3, q(1) / q(3)).is_none());
        assert!(predict(&law, 1, 2, q(1) / q(3)).is_none());
        Ok(())
    }
}
