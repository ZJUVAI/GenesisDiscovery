//! Infer the constant at a missing index from short Laurent expansions.
use super::{Q, q};
use num_traits::{ToPrimitive, Zero};
use verify::binomial_log::integer::{Correction, Sum};

fn row(n: i32) -> Vec<Q> {
    let mut v = vec![q(1)];
    for i in 1..=n {
        v.push(&v[i as usize - 1] * q(i64::from(n + 1 - i)) / q(i.into()));
    }
    v
}

fn features(j: i32, m: i32) -> [Q; 4] {
    let h = |k: i32| -> Q { (1..=k).map(|i| q(1) / q(i.into())).sum() };
    [q(1), h(m), h((j - 1) * m), h(j * m)]
}

pub(crate) fn sample(j: u8, m: u8) -> Option<Vec<Q>> {
    let (j, m) = (i32::from(j), i32::from(m));
    if !(2..=25).contains(&j) || !(1..=24).contains(&m) || j * m > 144 {
        return None;
    }
    let c = |i: i32| row(j * i)[i as usize].clone();
    // z=v/(1+v)^j. Read the constant from the terms before the hole.
    let missing: Q = (0..m).map(|i| c(i) * c(m - i) / q(i64::from(m - i))).sum();
    let mut eq = features(j, m).to_vec();
    eq.push(-missing / (q(j.into()) * c(m)));
    Some(eq)
}

pub fn learn(cases: &[(u8, u8)]) -> Option<Correction> {
    if !(4..=32).contains(&cases.len()) {
        return None;
    }
    let mut rows = vec![];
    for &(j, m) in cases {
        rows.push(sample(j, m)?);
    }
    let basis = algebra::rational_nullspace_basis(rows, 5)?;
    let [v] = basis.as_slice() else {
        return None;
    };
    if v[4].is_zero() {
        return None;
    }
    let coefficients = v[..4]
        .iter()
        .map(|x| {
            let z = x / &v[4];
            if z.is_integer() {
                z.to_integer().to_i32()
            } else {
                None
            }
        })
        .collect::<Option<Vec<_>>>()?
        .try_into()
        .ok()?;
    Some(Correction { coefficients })
}

pub fn predict(w: &Correction, j: u8, shift: i8, t: Q) -> Option<Sum> {
    let (k, d) = (i32::from(j), i32::from(shift));
    if !(2..=25).contains(&j)
        || d.abs() > 24
        || k * d.abs() > 144
        || t <= q(0)
        || t.numer().bits().max(t.denom().bits()) > 16
        || q(k.into()) * &t >= q(1)
    {
        return None;
    }
    let u = q(1) - &t;
    let z = &t * u.pow(k - 1);
    let v = &t / &u;
    let (rational, log) = if d > 0 {
        // Substitute y=1-t and expand the shorter polynomial.
        let a: Q = row(d - 1)
            .into_iter()
            .enumerate()
            .map(|(i, c)| {
                let n = (k - 1) * d + i as i32;
                c * q((-1i64).pow(i as u32)) * (q(1) - u.pow(n)) / q(n.into())
            })
            .sum();
        (a / z.pow(d) - q(1) / q(d.into()), q(0))
    } else {
        let m = -d;
        let mut val = q(0);
        let mut log = q(0);
        for (i, c) in row(k * m).into_iter().enumerate() {
            let e = i as i32 - m;
            if e == 0 {
                log = c * q(k.into());
            } else {
                val += c * v.pow(e) / q(e.into());
            }
        }
        let delta: Q = w
            .coefficients
            .iter()
            .zip(features(k, m))
            .map(|(&a, x)| q(a.into()) * x)
            .sum();
        let off = if m == 0 { q(0) } else { q(1) / q(m.into()) };
        ((val - &log * delta) * z.pow(m) + off, log * z.pow(m))
    };
    let goal = Sum {
        j,
        shift,
        t,
        rational,
        log,
    };
    w.check(&goal)?;
    Some(goal)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_term_needs_a_constant() -> crate::Result<()> {
        let rows = [(2, 1), (2, 2), (3, 1), (4, 3)];
        let w = learn(&rows).ok_or("learning")?;
        assert!(learn(&[(2, 1); 4]).is_none());
        for s in [-9, -1, 0, 1, 9] {
            let mut g = predict(&w, 6, s, q(1) / q(10)).ok_or("prediction")?;
            for i in 0..4 {
                let mut bad = w.clone();
                bad.coefficients[i] += 1;
                assert!(bad.check(&g).is_none());
            }
            let bad = Correction {
                coefficients: [0; 4],
            };
            assert!(bad.check(&g).is_none());
            g.rational += q(1);
            assert!(w.check(&g).is_none());
            g.rational -= q(1);
            g.log += q(1);
            assert!(w.check(&g).is_none());
        }
        assert!(predict(&w, 6, 0, q(1) / q(6)).is_none());
        assert!(predict(&w, 6, i8::MIN, q(1) / q(10)).is_none());
        Ok(())
    }
}
