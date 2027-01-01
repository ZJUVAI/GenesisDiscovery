//! Recover W from W(n+1)/W(n) by matching shifted polynomial factors.
use super::{P, Q};
use num_traits::{One, Zero};

fn divide(mut a: P, b: &P) -> Option<(P, P)> {
    let mut quotient = vec![Q::zero(); a.coeffs.len()];
    while !a.is_zero() && a.degree() >= b.degree() {
        let c = a.coeffs.last()? / b.coeffs.last()?;
        let offset = a.degree() - b.degree();
        for (u, v) in a.coeffs[offset..].iter_mut().zip(&b.coeffs) {
            *u -= &c * v;
            if u.numer().bits() > 8192 || u.denom().bits() > 8192 {
                return None;
            }
        }
        quotient[offset] = c;
        while a.coeffs.last().is_some_and(Zero::is_zero) {
            a.coeffs.pop();
        }
    }
    Some((P::from_coeffs(quotient), a))
}
fn monic(a: &P) -> Option<P> {
    Some(a.scale(&(Q::one() / a.coeffs.last()?)))
}
fn gcd(mut a: P, mut b: P) -> Option<P> {
    while !b.is_zero() {
        let (_, r) = divide(a, &b)?;
        a = b;
        b = r;
    }
    monic(&a)
}
fn exact(a: P, b: &P) -> Option<P> {
    let (q, r) = divide(a, b)?;
    r.is_zero().then_some(q)
}

// Remove an opposite factor before multiplication to stay within the
// polynomial degree bound even when the input ratio has common factors.
fn insert(a: &mut P, b: &mut P, factor: P) -> Option<()> {
    let (quotient, remainder) = divide(b.clone(), &factor)?;
    if remainder.is_zero() {
        *b = quotient;
    } else {
        *a = a.mul(&factor).ok()?;
    }
    Some(())
}

pub(super) fn recover(step: &[P; 2], powers: [i8; 4]) -> Option<[P; 2]> {
    let mut u = monic(&step[0])?;
    let mut v = monic(&step[1])?;
    for (p, d) in powers.into_iter().zip([2, 3, 4, 6]) {
        for _ in 0..p.unsigned_abs() {
            let (a, b) = if p > 0 {
                (&mut u, &mut v)
            } else {
                (&mut v, &mut u)
            };
            for i in [1, d - 1].into_iter().take(if d == 2 { 1 } else { 2 }) {
                insert(a, b, P::from_i64(&[1, 1]))?;
                insert(
                    b,
                    a,
                    P::from_coeffs(vec![Q::new(i.into(), d.into()), Q::one()]),
                )?;
            }
        }
    }
    let mut num = P::one();
    let mut den = P::one();
    for j in std::iter::once(0).chain((1..=16i64).flat_map(|i| [i, -i])) {
        if u.degree() == 0 {
            break;
        }
        let h = gcd(u.clone(), v.shift(j).ok()?)?;
        if h.degree() == 0 {
            continue;
        }
        u = exact(u, &h)?;
        v = exact(v, &h.shift(-j).ok()?)?;
        // h(n)/h(n-j) is the quotient of consecutive products.
        for t in 1..=j {
            num = num.mul(&h.shift(-t).ok()?).ok()?;
        }
        for t in 0..-j {
            den = den.mul(&h.shift(t).ok()?).ok()?;
        }
    }
    if u.degree() != 0 || v.degree() != 0 {
        return None;
    }
    let g = gcd(num.clone(), den.clone())?;
    Some([exact(num, &g)?, exact(den, &g)?])
}
