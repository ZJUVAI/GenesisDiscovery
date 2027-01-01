//! Construct the Taylor coefficients of exp(k integral W/(1-q)).
//! Rational reconstruction proposes a logarithmic primitive. Replay checks it.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::{UniPoly as P, series::Moment};

fn int(n: usize) -> Q {
    Q::from_integer(n.into())
}

fn integrand(m: &Moment, order: usize) -> Option<Vec<Q>> {
    if order > 16 || m.d == 0 || m.a == 0 && m.b == 0 {
        return None;
    }
    let mut x = vec![Q::zero(); m.d as usize + 1];
    x[m.d as usize] = Q::one();
    let x = P::from_coeffs(x);
    let y = P::one().sub(&x);
    let mut q = P::constant(m.scale.clone());
    for _ in 0..m.a {
        q = q.mul(&x).ok()?;
    }
    for _ in 0..m.b {
        q = q.mul(&y).ok()?;
    }
    let mut w = P::zero();
    for c in m.weight.coeffs.iter().rev() {
        w = w.mul(&y).ok()?.add(&P::constant(c.clone()))
    }
    let mut g = Vec::<Q>::new();
    let constant = Q::one() - q.eval_i64(0);
    if constant.is_zero() {
        return None;
    }
    for i in 0..order {
        let mut v = w.coeffs.get(i).cloned().unwrap_or_default();
        for j in 1..=i.min(q.degree()) {
            v += &q.coeffs[j] * &g[i - j];
        }
        g.push(v / &constant);
    }
    Some(g)
}
pub fn exponential(m: &Moment, order: usize) -> Option<Vec<Q>> {
    let g = integrand(m, order)?;
    let mut f = vec![Q::one()];
    for i in 0..order {
        let c = (0..=i).map(|j| &g[j] * &f[i - j]).sum::<Q>() * int(m.power as usize) / int(i + 1);
        f.push(c);
    }
    Some(f)
}

// If h=tan(sqrt(r) I/k)/sqrt(r), then k h'=(1+r h^2) I'.
pub fn tangent(m: &Moment, r: &Q, order: usize) -> Option<Vec<Q>> {
    if m.power == 0 {
        return None;
    }
    let g = integrand(m, order)?;
    let mut h = vec![Q::zero()];
    let mut factor = vec![Q::one()];
    for i in 0..order {
        let next =
            (0..=i).map(|j| &g[j] * &factor[i - j]).sum::<Q>() / int((i + 1) * m.power as usize);
        h.push(next);
        factor.push(r * (0..=i + 1).map(|j| &h[j] * &h[i + 1 - j]).sum::<Q>());
    }
    Some(h)
}
