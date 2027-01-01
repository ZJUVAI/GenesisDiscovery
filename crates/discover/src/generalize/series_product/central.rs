//! Use the limiting rate and two terms to infer logarithmic powers.
use super::Q;
use num_traits::{One, Signed, ToPrimitive, Zero};
use verify::series_product::central::{Goal, Proof};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

pub fn infer(goal: &Goal) -> Option<Proof> {
    let (_, first, [u, v]) = goal;
    if u.degree() != v.degree() || u.degree() > 16 || v.coeffs.last()?.is_zero() {
        return None;
    }
    let r = -u.coeffs.last()? / v.coeffs.last()?;
    if !r.is_positive() || r >= Q::one() || v.eval_i64(1).is_zero() {
        return None;
    }
    let t = Q::new(r.numer().sqrt(), r.denom().sqrt());
    if t.pow(2) != r {
        return None;
    }
    // Remove the binomial coefficient and the power of z at j=1,2.
    let x = -q(2) * first / &r;
    let y = q(8) * first * u.eval_i64(1) / (q(3) * r.pow(2) * v.eval_i64(1));
    let b = (x.clone() / q(2) - y) * q(9) / q(5);
    let a = x - q(2) * &b;
    let powers = [-q(2) * a, -&t * b];
    for degree in 1..=64u8 {
        let p = powers.each_ref().map(|x| x * q(degree.into()));
        if p.iter().all(Q::is_integer) {
            let proof = Proof {
                t,
                powers: [p[0].to_i16()?, p[1].to_i16()?],
                degree,
            };
            proof.check(goal)?;
            return Some(proof);
        }
    }
    None
}

/// Search for rational V^k / U^m by matching the two components in
/// Q[s]/(s² - 1 - t²). Return only the least positive relation.
pub fn relation(t: &Q, limit: i16) -> Option<(i16, i16, Q)> {
    if !t.is_positive() || t >= &q(1) || !(1..=32).contains(&limit) || t.denom().bits() > 32 {
        return None;
    }
    let rad = q(1) + t.pow(2);
    let root = Q::new(rad.numer().sqrt(), rad.denom().sqrt());
    if root.pow(2) == rad {
        return Some((0, 1, t + root));
    }
    let mut values = std::collections::BTreeMap::new();
    let (mut a, mut b) = (q(1), q(0));
    for m in 1..=limit {
        (a, b) = ((&a + &rad * &b) / q(2), (&a + &b) / q(2));
        values.insert(&b / &a, (m, a.clone()));
    }
    (a, b) = (q(1), q(0));
    for k in 1..=limit {
        (a, b) = (&a * t + &rad * &b, &a + &b * t);
        if let Some((m, c)) = values.get(&(&b / &a)) {
            return Some((*m, k, a / c));
        }
    }
    None
}

/// For irrational s, a common power requires the two reduced trace
/// denominators to have the same prime support. They are coprime here.
pub fn screen(t: &Q) -> bool {
    if !t.is_positive() || t >= &q(1) || t.denom().bits() > 32 {
        return false;
    }
    let r = q(1) + t.pow(2);
    let h = Q::new(r.numer().sqrt(), r.denom().sqrt());
    h.pow(2) == r || ((q(2) * t).is_integer() && (q(2) / t).is_integer())
}

pub fn reverse(t: &Q, limit: i16) -> Option<(Goal, Proof)> {
    use super::P;
    let (m, k, target) = relation(t, limit)?;
    let a = q(m.into()) / q(2);
    let b = -q(k.into()) / t;
    let z = -t.pow(2);
    let n = P::from_coeffs(vec![a.clone(), -q(4) * &a, q(4) * &a + q(2) * &b]);
    let d = P::from_i64(&[0, 1, -4, 4]);
    let u = P::from_i64(&[1, 2])
        .scale(&z)
        .mul(&n.shift(1).ok()?)
        .ok()?
        .mul(&d)
        .ok()?;
    let v = P::from_i64(&[2, 2])
        .mul(&n)
        .ok()?
        .mul(&d.shift(1).ok()?)
        .ok()?;
    let goal = (target, z * (a + q(2) * b) / q(2), [u, v]);
    let proof = infer(&goal)?;
    Some((goal, proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use verify::UniPoly as P;
    #[test]
    fn compare_screen_with_exact_powers() {
        for b in 2..=14 {
            for a in 1..b {
                let t = q(a) / q(b);
                assert_eq!(screen(&t), relation(&t, 4).is_some());
            }
        }
        assert!(!screen(&q(0)));
        assert!(!screen(&q(1)));
        assert!(!screen(&(-q(1) / q(2))));
    }

    #[test]
    fn rational_target_search() -> crate::Result<()> {
        let half = q(1) / q(2);
        assert!(relation(&half, 2).is_none());
        assert_eq!(relation(&half, 3), Some((1, 3, q(4))));
        assert!(relation(&(q(1) / q(3)), 8).is_none());
        for (t, y) in [
            (half, q(4)),
            (q(3) / q(4), q(2)),
            (q(5) / q(12), q(3) / q(2)),
        ] {
            let (g, w) = reverse(&t, 8).ok_or("missing reverse proof")?;
            assert_eq!(g.0, y);
            w.check(&g).ok_or("bad proof")?;
        }
        Ok(())
    }
    #[test]
    fn two_square_root_cases() -> crate::Result<()> {
        let goal = (
            q(2),
            q(3) / q(4),
            [P::from_i64(&[-9, 36, -36]), P::from_i64(&[0, 32, 64])],
        );
        let w = infer(&goal).ok_or("missing rational endpoint")?;
        assert_eq!(w.powers, [0, 1]);
        assert_eq!(w.t, q(3) / q(4));
        let mut bad = goal.clone();
        // The conjugate has the wrong sign.
        bad.0 = q(1) / q(2);
        assert!(w.check(&bad).is_none());
        let goal = (
            q(2),
            q(23) / q(32),
            [
                P::from_i64(&[0, -1])
                    .mul(&P::from_i64(&[1, -4, 4]))
                    .and_then(|p| p.mul(&P::from_i64(&[23, 44, 20])))
                    .map_err(|_| "bad numerator")?,
                P::from_i64(&[8, 16, 8])
                    .mul(&P::from_i64(&[1, 2]))
                    .and_then(|p| p.mul(&P::from_i64(&[-1, 4, 20])))
                    .map_err(|_| "bad denominator")?,
            ],
        );
        let w = infer(&goal).ok_or("missing irrational endpoint")?;
        assert_eq!(w.powers, [-1, 3]);
        assert_eq!(w.degree, 2);
        let mut bad = goal.clone();
        bad.2[0] = bad.2[0].add(&P::from_i64(&[-1, 1]));
        assert!(infer(&bad).is_none());
        assert!(w.check(&bad).is_none());
        Ok(())
    }
}
