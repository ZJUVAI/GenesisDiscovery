//! Reduce inverse powers of 1-r² by integration by parts.
pub mod integer;
pub mod odd;
use num_rational::BigRational as Q;
use verify::binomial_log::{Goal, Proof};
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

pub fn fit(h: u8) -> Option<Proof> {
    if !(1..=12).contains(&h) {
        return None;
    }
    let mut poles = vec![q(0); h.into()];
    let mut c = q(1);
    for j in (1..=i64::from(h)).rev() {
        let a = &c / q(2 * j);
        c = q(1) + q(2 * j - 1) * &a;
        poles[j as usize - 1] = a;
    }
    let mut binomial = q(1);
    let polynomial = (0..i64::from(h))
        .map(|i| {
            let a = &binomial / q(2 * i + 1);
            binomial *= q(i + 1 - i64::from(h)) / q(i + 1);
            a
        })
        .collect();
    let proof = Proof {
        poles,
        log: c,
        polynomial,
    };
    proof.primitives(h)?;
    Some(proof)
}
pub fn search(g: &Goal) -> Option<Proof> {
    let proof = fit(g.h)?;
    proof.check(g)?;
    Some(proof)
}
/// Cancel the rational term in two ways. Use the first nonzero weight
/// as the positive leading coefficient of a primitive integer vector.
pub fn reverse(h: u8, r: &Q, proof: &Proof) -> Option<[Goal; 2]> {
    use num_integer::Integer;
    proof.primitives(h)?;
    if r <= &q(0) || r.numer().bits().max(r.denom().bits()) > 32 {
        return None;
    }
    let t = r * r;
    let v = q(1) - &t;
    let gap = q(1) - q(2 * i64::from(h) + 1) * &t;
    if gap <= q(0) {
        return None;
    }
    let scale = v.pow(h.into());
    let mut minus = q(1) - &scale;
    let mut plus = -&scale;
    for (i, (a, b)) in proof.poles.iter().zip(&proof.polynomial).enumerate() {
        minus += a * &t * v.pow(i32::from(h) - 1 - i as i32);
        plus += b * t.pow(i as i32);
    }
    let x = r * &scale;
    let build = |i: usize, ratio: Q| {
        if ratio == q(0) {
            return None;
        }
        let mut weights = [q(0), q(0), q(0)];
        let lcm = ratio.denom().lcm(minus.denom());
        weights[i] = &minus * Q::from_integer(lcm.clone());
        weights[1] = -ratio * Q::from_integer(lcm);
        let mut gcd = weights[i].numer().gcd(weights[1].numer());
        if weights[i.min(1)] < q(0) {
            gcd = -gcd;
        }
        for w in &mut weights {
            *w /= Q::from_integer(gcd.clone());
        }
        let mut goal = Goal {
            h,
            z: &x * &x,
            offset: q(0),
            multiple: &weights[1] * &x * &proof.log / q(2),
            argument: (q(1) + r) / (q(1) - r),
            weights,
        };
        // A primitive integer vector can exceed the certificate limit.
        // Move factors of r and 1-r² into denominators without changing
        // the ratio of the weights or the normalized series.
        if proof.check(&goal).is_none() {
            let divisor = Q::from_integer(r.denom() * v.numer());
            for w in &mut goal.weights {
                *w /= &divisor;
            }
            goal.multiple /= divisor;
            proof.check(&goal)?;
        }
        Some(goal)
    };
    Some([build(0, q(1) / gap - q(1))?, build(2, plus / scale)?])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reverse_weights() -> crate::Result<()> {
        let p = fit(1).ok_or("fit")?;
        let [a, b] = reverse(1, &(q(1) / q(3)), &p).ok_or("reverse")?;
        assert_eq!(a.weights, [q(1), q(-3), q(0)]);
        assert_eq!(b.weights, [q(0), q(3), q(-4)]);
        assert!(reverse(1, &q(0), &p).is_none());
        let large = fit(12).ok_or("large")?;
        let [_, mut balanced] = reverse(12, &(q(1) / q(26)), &large).ok_or("balance")?;
        for w in &mut balanced.weights {
            *w *= q(26 * 675);
        }
        balanced.multiple *= q(26 * 675);
        assert!(large.check(&balanced).is_none());
        let edge = fit(4).ok_or("fit")?;
        assert!(reverse(4, &(q(1) / q(3)), &edge).is_none());
        assert!(reverse(4, &(q(1) / q(2)), &edge).is_none());
        Ok(())
    }
    #[test]
    fn full_range() -> crate::Result<()> {
        for h in 1..=12 {
            let mut p = fit(h).ok_or("fit")?;
            p.log += q(1);
            assert!(p.primitives(h).is_none());
            p.log -= q(1);
            p.polynomial[0] += q(1);
            assert!(p.primitives(h).is_none());
        }
        assert!(fit(0).is_none() && fit(13).is_none());
        Ok(())
    }
}
