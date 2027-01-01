//! Fit an ODE from two short series. Replay covers arbitrary L and n.
use super::{q, solve};
use verify::harmonic::parameter::{Equation, Family, ShiftLaw};

pub fn fit(g: &Family) -> Option<Equation> {
    if !g.valid() {
        return None;
    }
    let mut cols = [vec![], vec![], vec![], vec![]];
    let mut target = vec![];
    for l in [q(1), q(2)] {
        let mut weight = q(1);
        let mut product = q(1);
        let mut prev = q(1);
        for n in 0..=4 {
            let k = q(n + 1);
            weight *= &k / (q(n) + &g.b);
            let next = &l * &weight * &product / k.pow(g.s.into());
            cols[0].push(q(n * (n + 1)) * &next);
            cols[1].push(q(n * (n - 1)) * &prev);
            cols[2].push(&k * &next);
            cols[3].push(q(n) * &prev);
            target.push(&l * &prev);
            prev = next;
            product *= q(1) + &l / k.pow(g.e.into());
        }
    }
    let eq = Equation {
        coefficients: solve(&cols, &target)?.try_into().ok()?,
    };
    eq.check(g)?;
    Some(eq)
}

/// Interpolate two checked equations. Keep the exponents fixed.
pub fn infer(parents: &[(Family, Equation); 2]) -> Option<ShiftLaw> {
    let [(a, left), (b, right)] = parents;
    left.check(a)?;
    right.check(b)?;
    if a.b == b.b || (a.s, a.e) != (b.s, b.e) {
        return None;
    }
    let slope: [_; 4] =
        std::array::from_fn(|i| (&right.coefficients[i] - &left.coefficients[i]) / (&b.b - &a.b));
    let intercept = std::array::from_fn(|i| &left.coefficients[i] - &a.b * &slope[i]);
    let law = ShiftLaw { intercept, slope };
    law.check(&[a.s, a.e])?;
    Some(law)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shift_transfer_checks_the_domain_and_parents() -> crate::Result<()> {
        let g = Family {
            b: q(1),
            s: 2,
            e: 2,
        };
        let h = Family {
            b: q(2),
            ..g.clone()
        };
        let a = (g.clone(), fit(&g).ok_or("first")?);
        let b = (h.clone(), fit(&h).ok_or("second")?);
        assert!(infer(&[a.clone(), a.clone()]).is_none());
        let law = infer(&[a.clone(), b.clone()]).ok_or("transfer")?;
        for s in 1..=4 {
            for e in 1..=6 {
                assert_eq!(law.check(&[s, e]).is_some(), (s, e) == (2, 2));
            }
        }
        for i in 0..4 {
            let mut bad = law.clone();
            bad.slope[i] += q(1);
            bad.intercept[i] -= q(1);
            bad.at(&g.b).check(&g).ok_or("first still matches")?;
            assert!(bad.check(&[2, 2]).is_none());
        }
        let mut broken = b;
        broken.1.coefficients[0] += q(1);
        assert!(infer(&[a, broken]).is_none());
        Ok(())
    }

    #[test]
    fn angle_checks_are_stronger_than_equation_checks() -> crate::Result<()> {
        let mut g = Family {
            b: q(1) / q(2),
            s: 2,
            e: 2,
        };
        let eq = fit(&g).ok_or("fit")?;
        eq.angle(&g).ok_or("substitution")?;
        for i in 0..4 {
            let mut bad = eq.clone();
            bad.coefficients[i] += q(1);
            assert!(bad.check(&g).is_none());
        }
        g.b = q(1) / q(3);
        let other = fit(&g).ok_or("shifted equation")?;
        assert!(other.angle(&g).is_none());
        g.e = 3;
        assert!(other.check(&g).is_none());
        g.b = q(0);
        assert!(fit(&g).is_none());
        Ok(())
    }
}
