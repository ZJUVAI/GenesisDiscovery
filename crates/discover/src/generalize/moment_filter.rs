//! Necessary tests on a moment ratio. A surviving shape still needs a proof.
use super::series::Shape;
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, ToPrimitive, Zero};
use verify::{UniPoly as P, series::Series};

fn rational(v: usize) -> Q {
    Q::from_integer(v.into())
}

// The coefficient of 1/m in U(m)/V(m) after division by its limit.
pub(super) fn second(p: &P) -> Option<Q> {
    let lead = p.coeffs.last()?;
    if lead.is_zero() {
        return None;
    }
    Some(if p.degree() == 0 {
        Q::zero()
    } else {
        &p.coeffs[p.degree() - 1] / lead
    })
}

struct Data {
    exponent: Q,
    // Each pair represents the term ratio divided by its limiting value.
    ratios: Vec<(Z, Z)>,
}
impl Data {
    fn new(s: &Series, full: bool) -> Option<Self> {
        let [u, v] = &s.step;
        if u.degree() != v.degree() || u.degree() > 16 || s.first.is_zero() {
            return None;
        }
        let exponent = second(u)? - second(v)?;
        let mut ratios = vec![];
        if full {
            let rate = u.coeffs.last()? / v.coeffs.last()?;
            for m in 0..8 {
                let denominator = v.eval_i64(m) * &rate;
                if denominator.is_zero() {
                    return None;
                }
                ratios.push((u.eval_i64(m) / denominator).into_raw());
            }
        }
        Some(Self { exponent, ratios })
    }

    fn possible(&self, [a, b, d]: Shape, half: bool) -> bool {
        let k = 5.min(12 / d);
        // Multiply H by ((a+b)m+1+1/d)_k to obtain a polynomial.
        // The first correction to the ratio determines its degree.
        let shift = if a == 0 {
            rational(1) / rational(d)
        } else if b == 0 {
            Q::one()
        } else {
            rational(1) / rational(2)
        };
        let degree =
            &self.exponent + shift + rational(k) + rational(usize::from(half)) / rational(2);
        let Some(h) = degree
            .to_integer()
            .to_usize()
            .filter(|&h| h <= k && degree.is_integer())
        else {
            return false;
        };
        if self.ratios.is_empty() {
            return true;
        }
        let t = a + b;
        let mut prefix = vec![Z::one()];
        let mut denominators = vec![];
        for (m, (num, den)) in self.ratios.iter().enumerate() {
            let mut top = num * a.pow(a as u32) * b.pow(b as u32);
            let mut bottom = den * t.pow(t as u32);
            for j in 0..t {
                top *= d * (t * m + 1 + k + j) + 1;
            }
            for j in 0..a {
                bottom *= d * (a * m + j) + 1;
            }
            for j in 0..b {
                bottom *= d * (b * m + j + 1);
            }
            if half {
                top *= 2 * m + 2;
                bottom *= 2 * m + 1;
            }
            prefix.push(&prefix[m] * top);
            denominators.push(bottom);
        }
        // Scale all nine polynomial values by a common denominator.
        // Never divide by a term. A vanishing numerator is allowed.
        let mut suffix = Z::one();
        for (j, den) in denominators.iter().enumerate().rev() {
            suffix *= den;
            prefix[j] *= &suffix;
        }
        for _ in 0..=h {
            for i in 0..prefix.len() - 1 {
                prefix[i] = &prefix[i + 1] - &prefix[i];
            }
            prefix.pop();
        }
        prefix.iter().all(Zero::is_zero)
    }
}

/// Retain a shape if any enabled expansion passes. Call only on the
/// bounded shape list produced by series::shapes.
pub fn retain(s: &Series, order: &mut Vec<Shape>, allow_half: bool, full: bool) {
    let Some(data) = Data::new(s, full) else {
        return;
    };
    order.retain(|&shape| {
        let [a, b, d] = shape;
        if !(1..=6).contains(&d) || a > 6 || b > 6 || a + b == 0 || (a + b) * d > 12 {
            return true;
        }
        data.possible(shape, false)
            || (allow_half && b == 0 && d % 2 == 0 && data.possible(shape, true))
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_monomial_moments_survive() -> crate::Result<()> {
        // Independent construction: integrate the weight (1-t^d)^j
        // directly by shifting the second beta argument by j.
        for shape in super::super::series::shapes() {
            let [a, b, d] = shape;
            for j in 0..=5.min(12 / d) {
                let mut top = P::from_i64(&[-1]);
                let mut bottom = P::from_i64(&[7]);
                for i in 0..a {
                    top = top.mul(&P::from_i64(&[(1 + d * i) as i64, (a * d) as i64]))?;
                }
                for i in 0..b {
                    top = top.mul(&P::from_i64(&[(d * (1 + j + i)) as i64, (b * d) as i64]))?;
                }
                for i in 0..a + b {
                    bottom = bottom.mul(&P::from_i64(&[
                        (1 + d * (1 + j + i)) as i64,
                        ((a + b) * d) as i64,
                    ]))?;
                }
                let s = Series {
                    kind: Default::default(),
                    target: rational(2),
                    first: Q::one(),
                    step: [top, bottom],
                };
                let mut order = vec![shape];
                retain(&s, &mut order, false, true);
                assert_eq!(order, [shape], "weight degree {j}");
            }
        }
        Ok(())
    }
    #[test]
    fn repeated_factors_and_missing_roots() {
        let mut s = Series {
            kind: Default::default(),
            target: rational(2),
            first: Q::one(),
            step: [P::from_i64(&[1, 2]), P::from_i64(&[3, 2])],
        };
        let mut choices = vec![[1, 0, 2], [1, 0, 3], [0, 1, 3]];
        retain(&s, &mut choices, false, true);
        assert_eq!(choices, [[1, 0, 2]]);
        // A common polynomial with a root far outside the ranking window.
        for p in &mut s.step {
            *p = p.mul(&P::from_i64(&[503, 2])).unwrap_or_else(|_| P::zero());
        }
        retain(&s, &mut choices, false, true);
        assert_eq!(choices, [[1, 0, 2]]);
        s.step = [P::from_i64(&[1, 2]), P::from_i64(&[0, 2])];
        retain(&s, &mut choices, false, true);
        assert_eq!(choices.len(), 1);
    }
    #[test]
    fn half_power_must_have_its_own_test() {
        let s = Series {
            kind: Default::default(),
            target: rational(2),
            first: Q::one(),
            step: [P::from_i64(&[1, 4, 4]), P::from_i64(&[6, 10, 4])],
        };
        let mut choices = vec![[1, 0, 2]];
        retain(&s, &mut choices, true, true);
        assert_eq!(choices.len(), 1);
        retain(&s, &mut choices, false, true);
        assert!(choices.is_empty());
    }
}
