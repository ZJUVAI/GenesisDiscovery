//! Guess product powers from fractional offsets. Fit the remaining rational weight.
mod cancel;
pub mod central;
pub mod comparison;
pub mod grouping;
pub mod odd;
pub mod residual;
pub mod trace;
use super::{ranking::multiplicity, series::fit_bounded};
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::{UniPoly as P, series_product::Decomposition};

#[derive(Copy, Clone, serde::Deserialize)]
pub enum Method {
    Pilot,
    Shift,
    Median,
    Cancel,
}

// At radius r the rational weight contributes only the orders at the
// two endpoints -r and r+1 of this offset class. Each root can corrupt
// one radius. Degrees (6,6) allow 12 roots and (16,16) allow 32.
fn exponent(u: &P, v: &P, d: i64, method: Method) -> i32 {
    let delta = |j: i64| {
        let x = Q::new((j * d - 1).into(), d.into());
        multiplicity(u, &x) - multiplicity(v, &x)
    };
    let mut net = delta(0);
    let mut counts = vec![
        net;
        if matches!(method, Method::Cancel) {
            65
        } else {
            25
        }
    ];
    for (i, total) in counts.iter_mut().enumerate().skip(1) {
        net += delta(i as i64) + delta(-(i as i64));
        *total = net;
        if i == 8 && matches!(method, Method::Pilot | Method::Shift) {
            return net;
        }
    }
    counts.sort_unstable();
    counts[counts.len() / 2]
}

pub fn infer(step: &[P; 2], method: Method) -> Option<Decomposition> {
    let [u, v] = step;
    if u.degree() != v.degree()
        || step.iter().any(|p| {
            p.degree() > 16
                || p.coeffs.last().is_none_or(Zero::is_zero)
                || p.coeffs
                    .iter()
                    .any(|q| q.numer().bits() > 512 || q.denom().bits() > 512)
        })
    {
        return None;
    }
    let rate = u.coeffs.last()? / v.coeffs.last()?;
    let mut powers = [0i8; 4];
    for (e, d) in powers.iter_mut().zip([2, 3, 4, 6]) {
        let net = exponent(u, v, d, method);
        if net.abs() > 8 {
            return None;
        }
        *e = net as i8;
    }
    if matches!(method, Method::Cancel) {
        let weight = cancel::recover(step, powers)?;
        let w = Decomposition {
            powers,
            rate,
            weight,
        };
        w.check(step)?;
        return Some(w);
    }
    let mut samples = Vec::new();
    let mut value = Q::one();
    let mut origin = 0;
    for n in 0..=44i64 {
        let mut r = u.eval_i64(n);
        let base = v.eval_i64(n);
        if r.is_zero() || base.is_zero() {
            samples.clear();
            value = Q::one();
            continue;
        }
        if samples.is_empty() && !matches!(method, Method::Pilot) {
            origin = n;
        }
        samples.push((Q::from_integer((n - origin).into()), value.clone()));
        if samples.len() == 13 {
            break;
        }
        r /= base * &rate;
        for (&e, d) in powers.iter().zip([2, 3, 4, 6]) {
            if e == 0 {
                continue;
            }
            let factor = |j: i64| Q::new((d * (n + 1)).into(), (d * n + j).into());
            r *= factor(1).pow(e.into());
            if d > 2 {
                r *= factor(d - 1).pow(e.into());
            }
        }
        value *= r;
    }
    // The interpolator fixes the denominator constant at one. Center
    // at the first regular sample, then undo the translation.
    let [a, b] = fit_bounded(&samples, 6)?;
    let weight = [a.shift(-origin).ok()?, b.shift(-origin).ok()?];
    let w = Decomposition {
        powers,
        rate,
        weight,
    };
    w.check(step)?;
    Some(w)
}

/// Search for a geometric majorant and a decimal interval.
pub fn enclose(goal: &verify::series_product::TailGoal) -> Option<verify::series_product::Tail> {
    use num_traits::Signed;
    use verify::series_product::Tail;
    let ([u, v], initial, digits) = goal;
    if !(1..=256).contains(digits) || u.degree() != v.degree() || v.degree() > 16 || v.is_zero() {
        return None;
    }
    let rate = (u.coeffs.last()? / v.coeffs.last()?).abs();
    let bound = (Q::one() + rate) / Q::from_integer(2.into());
    if bound >= Q::one() {
        return None;
    }
    let scale = Q::from_integer(num_bigint::BigInt::from(10).pow(*digits));
    let mut term = initial * scale;
    let mut sum = Q::zero();
    for omitted in 1..=2048 {
        if term.abs() < Q::one() {
            let margin = term.abs() / (Q::one() - &bound);
            let lower = sum.floor();
            if sum.clone() - &margin > lower && &sum + margin < &lower + Q::one() {
                let w = Tail {
                    lower: lower.to_integer(),
                    omitted,
                    bound: bound.clone(),
                };
                if w.check(goal).is_some() {
                    return Some(w);
                }
            }
        }
        let d = v.eval_i64(omitted);
        if d.is_zero() {
            return None;
        }
        sum += &term;
        term *= u.eval_i64(omitted) / d;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shift_irreducible_factors() -> crate::Result<()> {
        let h = P::from_i64(&[1, 0, 1]);
        let shifted = h.shift(7)?;
        for (i, row) in [[shifted.clone(), h.clone()], [h.clone(), shifted]]
            .iter()
            .enumerate()
        {
            let w = infer(row, Method::Cancel).ok_or("no cancellation")?;
            assert_eq!(w.powers, [0; 4]);
            assert_eq!(w.weight[i].degree(), 14);
            assert_eq!(w.weight[1 - i], P::one());
            w.check(row).ok_or("invalid shifted product")?;
        }
        assert!(infer(&[h.shift(9)?, h], Method::Cancel).is_none());
        Ok(())
    }

    #[test]
    fn shifted_pole_and_boundary() -> crate::Result<()> {
        let pole = [P::from_i64(&[0, 1]), P::from_i64(&[1, 1])];
        assert!(infer(&pole, Method::Pilot).is_none());
        let w = infer(&pole, Method::Shift).ok_or("shift failed")?;
        w.check(&pole).ok_or("identity")?;
        let near = [P::from_i64(&[19, 2]), P::from_i64(&[17, 2])];
        assert!(infer(&near, Method::Shift).is_none());
        let mut w = infer(&near, Method::Median).ok_or("median failed")?;
        assert_eq!(w.powers, [0; 4]);
        w.powers[0] = 1;
        assert!(w.check(&near).is_none());
        Ok(())
    }

    #[test]
    fn geometric_tail() -> crate::Result<()> {
        let mut goal = ([P::one(), P::from_i64(&[-2])], Q::one(), 20);
        let mut w = enclose(&goal).ok_or("missing alternating bound")?;
        assert_eq!(w.lower.to_string(), "66666666666666666666");
        w.check(&goal).ok_or("invalid bound")?;
        w.lower += 1;
        assert!(w.check(&goal).is_none());
        w.lower -= 1;
        goal.0 = [P::from_i64(&[-7, 1]), P::from_i64(&[14, -2])];
        assert!(w.check(&goal).is_none());
        goal.0 = [P::from_i64(&[-500, 1]), P::from_i64(&[1000, -2])];
        assert!(w.check(&goal).is_none());
        goal.0 = [P::one(), P::one()];
        assert!(enclose(&goal).is_none());
        Ok(())
    }
}
