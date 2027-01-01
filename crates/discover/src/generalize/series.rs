//! Bounded exact search. No row identifiers or reference formulas are inputs.
use algebra::rational_nullspace_basis;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use verify::{
    UniPoly as P,
    series::{Family, Moment, Series},
};

fn int(n: usize) -> Q {
    Q::from_integer(n.into())
}
pub(super) fn unique(mat: Vec<Vec<Q>>, cols: usize, anchor: usize) -> Option<Vec<Q>> {
    let basis = rational_nullspace_basis(mat, cols)?;
    let [v] = basis.as_slice() else { return None };
    if v[anchor].is_zero() {
        return None;
    }
    Some(v.iter().map(|x| x / &v[anchor]).collect())
}

fn fit(data: &[(Q, Q)]) -> Option<[P; 2]> {
    fit_bounded(data, 2)
}
pub(super) fn fit_bounded(data: &[(Q, Q)], limit: usize) -> Option<[P; 2]> {
    for total in 0..=2 * limit {
        if data.len() <= total {
            return None;
        }
        let mut fits = vec![];
        for a in 0..=total {
            let b = total - a;
            if a > limit || b > limit {
                continue;
            }
            let matrix = data
                .iter()
                .map(|(x, y)| {
                    (0..=a)
                        .map(|i| x.pow(i as i32))
                        .chain((0..=b).map(|i| -y * x.pow(i as i32)))
                        .collect()
                })
                .collect();
            if let Some(v) = unique(matrix, total + 2, a + 1) {
                let p = P::from_coeffs(v[..=a].to_vec());
                let q = P::from_coeffs(v[a + 1..].to_vec());
                if data
                    .iter()
                    .all(|(x, y)| !q.eval(x).is_zero() && p.eval(x) == y * q.eval(x))
                {
                    fits.push([p, q])
                }
            }
        }
        if !fits.is_empty() {
            return (fits.len() == 1).then(|| fits.remove(0));
        }
    }
    None
}

#[derive(serde::Deserialize)]
pub struct Observation {
    pub x: Q,
    pub terms: Vec<Q>,
    pub target: Q,
    pub start: u8,
}

/// Infer the stride, first term, geometric factor and logarithm argument.
pub fn infer(rows: &[Observation]) -> Option<Family> {
    if rows.len() < 4
        || rows.len() > 64
        || rows.iter().any(|r| {
            r.start != 0
                || r.terms.len() < 4
                || r.terms.len() > 32
                || r.x.abs() >= Q::one()
                || !r.target.is_positive()
        })
    {
        return None;
    }
    let column =
        |f: fn(&Observation) -> Q| rows.iter().map(|r| (r.x.clone(), f(r))).collect::<Vec<_>>();
    let target = fit(&column(|r| r.target.clone()))?;
    let [c, den] = fit(&column(|r| r.terms[0].clone()))?;
    if den != P::one() {
        return None;
    }
    let mut out = None;
    for d in 1..=8usize {
        let data = rows
            .iter()
            .filter(|r| !r.terms[0].is_zero())
            .map(|r| (r.x.clone(), &r.terms[1] * int(d + 1) / &r.terms[0]))
            .collect::<Vec<_>>();
        let Some([z, den]) = fit(&data) else { continue };
        if den != P::one()
            || !rows.iter().all(|r| {
                r.terms
                    .iter()
                    .enumerate()
                    .all(|(i, t)| t * int(d * i + 1) == c.eval(&r.x) * z.eval(&r.x).pow(i as i32))
            })
        {
            continue;
        }
        let family = Family {
            c: c.clone(),
            z,
            d: d as u8,
            target: target.clone(),
            domain: [-1, 1],
            start: 0,
        };
        if family.check().is_some() && out.replace(family).is_some() {
            return None;
        }
    }
    out
}

// Recover a rational function from Taylor coefficients by Padé approximation.
fn pade(f: &[Q], k: usize) -> Option<[P; 2]> {
    let rows = (k + 1..f.len())
        .map(|i| (0..=k).map(|j| f[i - j].clone()).collect())
        .collect();
    let b = unique(rows, k + 1, 0)?;
    let a = (0..=k)
        .map(|i| (0..=i).map(|j| &b[j] * &f[i - j]).sum())
        .collect();
    Some([P::from_coeffs(a), P::from_coeffs(b)])
}
fn rising(x: Q, n: usize) -> Q {
    (0..n).map(|i| &x + int(i)).product()
}

fn quotient(a: usize, b: usize, scale: &Q, z: &Q, c: &Q) -> Option<Vec<Q>> {
    if z.is_zero() || c.is_zero() {
        return None;
    }
    let mut r = P::constant(-scale);
    for _ in 0..a {
        r = r.mul(&P::from_i64(&[1, -1])).ok()?
    }
    for _ in 0..b {
        r = r.mul(&P::from_i64(&[0, 1])).ok()?
    }
    let k = a + b - 1;
    let mut rem = r.add(&P::one()).scale(c).coeffs;
    let mut w = vec![Q::zero(); k + 1];
    for i in (0..=k).rev() {
        w[i] = &rem[i + 1] / z;
        rem[i] -= &w[i] * (Q::one() - z);
    }
    if !rem[0].is_zero() {
        return None;
    }
    Some(w)
}

fn weight(terms: &[Q], a: usize, b: usize, d: usize, scale: &Q) -> Option<P> {
    let k = 5.min(12 / d);
    let mut mat = vec![];
    let mut base = Q::one();
    for (m, t) in terms.iter().enumerate() {
        let x = int(a * m) + Q::one() / int(d);
        let y = int(b * m + 1);
        let sum = &x + &y;
        let mut row = vec![base.clone()];
        for j in 0..k {
            row.push(&row[j] * (&y + int(j)) / (&sum + int(j)))
        }
        row.push(-t);
        mat.push(row);
        base *= scale * rising(x, a) * rising(y, b) / rising(sum, a + b);
    }
    let basis = rational_nullspace_basis(mat.clone(), k + 2)?;
    if let [v] = basis.as_slice() {
        return (!v[k + 1].is_zero())
            .then(|| P::from_coeffs(v[..=k].iter().map(|x| x / &v[k + 1]).collect()));
    }
    // Multiple weights can have identical moments. Search the rational
    // factors of 1-scale*t^(da)*(1-t^d)^b. For a reduced root t^d=p/q>1,
    // abs(numerator(scale))=q^(a+b). The positive denominator grows with p.
    if basis.len() < 2 || a == 0 || b == 0 || a + b > k + 1 {
        return None;
    }
    let z = inverse_factor(scale, a, b)?;
    let w = quotient(a, b, scale, &z, &Q::one())?;
    let dot = |r: &[Q]| r.iter().zip(&w).map(|(x, y)| x * y).sum::<Q>();
    let first = dot(&mat[0]);
    if first.is_zero() {
        return None;
    }
    let factor = &terms[0] / first;
    if mat.iter().zip(terms).all(|(r, t)| dot(r) * &factor == *t) {
        return Some(P::from_coeffs(w).scale(&factor));
    }
    None
}

// For coprime p>q>0 the absolute denominator increases strictly with p.
fn inverse_factor(scale: &Q, a: usize, b: usize) -> Option<Q> {
    use num_bigint::BigInt;
    if a == 0 || b == 0 || scale.is_zero() || scale.is_negative() != (b % 2 == 1) {
        return None;
    }
    let total = (a + b) as u32;
    let q = scale.numer().abs().nth_root(total);
    if q.pow(total) != scale.numer().abs() {
        return None;
    }
    let mut lo = &q + BigInt::one();
    let mut hi = &q + scale.denom();
    while lo <= hi {
        let p: BigInt = (&lo + &hi) >> 1;
        let den = p.pow(a as u32) * (&p - &q).pow(b as u32);
        match den.cmp(scale.denom()) {
            std::cmp::Ordering::Less => lo = p + 1,
            std::cmp::Ordering::Greater => hi = p - 1,
            std::cmp::Ordering::Equal => return Some(Q::new(q, p)),
        }
    }
    None
}

// Search both signs of roots outside [0,1]. For a negative root -p/q,
// |denominator(scale)| = p^a (p+q)^b, strictly increasing in p.
fn negative_factor(scale: &Q, a: usize, b: usize) -> Option<Q> {
    use num_bigint::BigInt;
    if a == 0 || b == 0 || scale.is_zero() || scale.is_negative() != (a % 2 == 1) {
        return None;
    }
    let degree = (a + b) as u32;
    let q = scale.numer().abs().nth_root(degree);
    if q.pow(degree) != scale.numer().abs() {
        return None;
    }
    let (mut lo, mut hi) = (BigInt::one(), scale.denom().clone());
    while lo <= hi {
        let p: BigInt = (&lo + &hi) >> 1;
        let den = p.pow(a as u32) * (&p + &q).pow(b as u32);
        match den.cmp(scale.denom()) {
            std::cmp::Ordering::Less => lo = p + 1,
            std::cmp::Ordering::Greater => hi = p - 1,
            std::cmp::Ordering::Equal => return Some(Q::new(-q, p)),
        }
    }
    None
}

// Try the complementary cancellation. Require W to vanish at the
// selected root of the geometric denominator.
fn cancel_root(terms: &[Q], a: usize, b: usize, d: usize, scale: &Q, z: &Q) -> Option<P> {
    let k = a + b - 1;
    let y = Q::one() - Q::one() / z;
    let mut row = vec![Q::one()];
    for i in 0..k {
        row.push(&row[i] * &y);
    }
    row.push(Q::zero());
    let mut matrix = vec![row];
    let mut base = Q::one();
    for (m, t) in terms.iter().enumerate() {
        let x = int(a * m) + Q::one() / int(d);
        let y = int(b * m + 1);
        let sum = &x + &y;
        let mut row = vec![base.clone()];
        for j in 0..k {
            row.push(&row[j] * (&y + int(j)) / (&sum + int(j)));
        }
        row.push(-t);
        matrix.push(row);
        base *= scale * rising(x, a) * rising(y, b) / rising(sum, a + b);
    }
    let mut v = unique(matrix, k + 2, k + 1)?;
    v.pop();
    Some(P::from_coeffs(v))
}

/// Second pass for unresolved angles. Cancel either part of a factorization
/// and include primitives whose tangent has a pole at the right endpoint.
pub fn refine_angle(s: &Series) -> Option<Moment> {
    let mut order = shapes();
    super::moment_filter::retain(s, &mut order, false, true);
    refine_shapes(s, &order)
}

/// Try the angle proof on the supplied shapes only. Count each
/// shape once, including any extra weight fits within that shape.
pub fn refine_shapes(s: &Series, order: &[Shape]) -> Option<Moment> {
    let allowed = shapes();
    if order.iter().any(|t| !allowed.contains(t)) {
        return None;
    }
    if s.kind != verify::series::TargetKind::PiOverRoot {
        return None;
    }
    let [u, v] = &s.step;
    if u.degree() != v.degree() || !verify::series::regular(v) {
        return None;
    }
    let rate = u.coeffs.last()? / v.coeffs.last()?;
    if rate.is_zero() || rate.abs() >= Q::one() {
        return None;
    }
    let mut terms = vec![s.first.clone()];
    for m in 0..8 {
        terms.push(&terms[m] * u.eval_i64(m as i64) / v.eval_i64(m as i64));
    }
    for &[a, b, d] in order {
        let scale =
            &rate * int(a + b).pow((a + b) as i32) / (int(a).pow(a as i32) * int(b).pow(b as i32));
        let mut weights = vec![];
        if let Some(w) = weight(&terms, a, b, d, &scale) {
            weights.push(w);
        }
        for z in [inverse_factor(&scale, a, b), negative_factor(&scale, a, b)]
            .into_iter()
            .flatten()
        {
            if let Some(w) = cancel_root(&terms, a, b, d, &scale, &z) {
                weights.push(w);
            }
            if let Some(w) = quotient(a, b, &scale, &z, &Q::one()) {
                let mut factor = Q::one();
                let mut first = Q::zero();
                for (j, c) in w.iter().enumerate() {
                    first += c * &factor;
                    factor *= int(d * (j + 1)) / int(d * (j + 1) + 1);
                }
                if !first.is_zero() {
                    weights.push(P::from_coeffs(w).scale(&(&terms[0] / first)));
                }
            }
        }
        for w in weights {
            let mut cert = Moment {
                half_power: false,
                a: a as u8,
                b: b as u8,
                d: d as u8,
                weight: w,
                scale: scale.clone(),
                radius: rate.abs(),
                primitive: [P::one(), P::one()],
                power: 2,
            };
            for power in [2, 3, 4, 6] {
                cert.power = power;
                let Some(f) = proof::series::tangent(&cert, &s.target, 13) else {
                    continue;
                };
                for k in 1..=5 {
                    if let Some(p) = pade(&f, k) {
                        cert.primitive = p;
                        if cert.check(s).is_some() {
                            return Some(cert);
                        }
                    }
                }
            }
        }
    }
    None
}

/// Reverse the integral on [0,1]. The same series must pass the
/// ordinary moment checker before and after the change of variable.
pub fn reflect(s: &Series, w: &Moment) -> Option<Moment> {
    w.check(s)?;
    if w.half_power || w.d != 1 {
        return None;
    }
    let reverse = |p: &P| -> Option<P> {
        let mut out = p.shift(1).ok()?;
        for x in out.coeffs.iter_mut().skip(1).step_by(2) {
            *x = -x.clone();
        }
        Some(out)
    };
    let mut result = w.clone();
    result.a = w.b;
    result.b = w.a;
    result.weight = reverse(&w.weight)?;
    let [f, g] = &w.primitive;
    let (u, v) = (reverse(f)?, reverse(g)?);
    result.primitive = match s.kind {
        verify::series::TargetKind::Log => [v, u],
        verify::series::TargetKind::PiOverRoot => {
            let (a, b) = (f.eval_i64(1), g.eval_i64(1));
            [
                v.scale(&a).sub(&u.scale(&b)),
                v.scale(&b).add(&u.scale(&(&s.target * a))),
            ]
        }
        _ => return None,
    };
    result.check(s)?;
    Some(result)
}

pub type Shape = [usize; 3];

pub fn shapes() -> Vec<Shape> {
    let mut out = vec![];
    for total in 1..=6 {
        for a in 0..=total {
            let b = total - a;
            if b == 0 && a != 1 {
                continue;
            }
            for d in 1..=6.min(12 / total) {
                out.push([a, b, d]);
            }
        }
    }
    out
}

pub fn search(s: &Series) -> Option<Moment> {
    // The V8 report covers expansion around q(0)=0 only.
    ordered_search(s, &shapes(), &mut Vec::new(), true)
}

/// Only reorder the existing search space. Record work even on failure.
pub fn ordered_search(
    s: &Series,
    order: &[Shape],
    tried: &mut Vec<Shape>,
    zero_constant_only: bool,
) -> Option<Moment> {
    let allowed = shapes();
    if order.iter().any(|t| !allowed.contains(t)) {
        return None;
    }
    let [u, v] = &s.step;
    if u.degree() != v.degree() || !verify::series::regular(v) {
        return None;
    }
    let rate = u.coeffs.last()? / v.coeffs.last()?;
    if rate.abs() >= Q::one() {
        return None;
    }
    let mut terms = vec![s.first.clone()];
    for m in 0..8 {
        terms.push(terms[m].clone() * u.eval_i64(m as i64) / v.eval_i64(m as i64))
    }
    for &[a, b, d] in order {
        tried.push([a, b, d]);
        if a == 0 && zero_constant_only {
            continue;
        }
        let total = a + b;
        let scale =
            &rate * int(total).pow(total as i32) / (int(a).pow(a as i32) * int(b).pow(b as i32));
        if !zero_constant_only && b == 0 && d % 2 == 0 {
            // Try the inverse-square-root expansion with h=t^(d/2).
            let mut h = vec![Q::zero(); d / 2 + 1];
            h[d / 2] = Q::one();
            let mut reduced = terms.clone();
            let mut factor = Q::one();
            for (m, t) in reduced.iter_mut().enumerate() {
                *t *= &factor;
                factor *= int(2 * m + 2) / int(2 * m + 1);
            }
            if let Some(weight) = weight(&reduced, a, b, d, &scale) {
                let mut candidate = Moment {
                    half_power: true,
                    a: a as u8,
                    b: 0,
                    d: d as u8,
                    scale: scale.clone(),
                    radius: rate.abs(),
                    weight,
                    primitive: [P::from_coeffs(h), P::one()],
                    power: 1,
                };
                for k in 1..=12 {
                    candidate.power = k;
                    if candidate.check(s).is_some() {
                        return Some(candidate);
                    }
                }
            }
        }
        let Some(w) = weight(&terms, a, b, d, &scale) else {
            continue;
        };
        let mut cert = Moment {
            half_power: false,
            a: a as u8,
            b: b as u8,
            d: d as u8,
            scale: scale.clone(),
            weight: w,
            radius: rate.abs(),
            primitive: [P::one(), P::one()],
            power: 1,
        };
        for power in 1..=12 {
            cert.power = power;
            let f = match s.kind {
                verify::series::TargetKind::Log => proof::series::exponential(&cert, 13)?,
                verify::series::TargetKind::PiOverRoot if matches!(power, 3 | 4 | 6) => {
                    proof::series::tangent(&cert, &s.target, 13)?
                }
                _ => continue,
            };
            for k in 1..=5 {
                if let Some(p) = pade(&f, k) {
                    cert.primitive = p;
                    if cert.check(s).is_some() {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}

/// Find groups whose step is z*(dm+1)/(dm+d+1). Recover x from z=x^d.
/// Integer rescaling of a logarithm raises its argument to the same power.
pub fn groups(
    goals: &std::collections::BTreeMap<String, Series>,
) -> Vec<(Family, Vec<(String, u8)>)> {
    use std::collections::BTreeMap;
    let mut clusters = BTreeMap::<(usize, Q), Vec<_>>::new();
    for (key, s) in goals {
        if s.kind != verify::series::TargetKind::Log {
            continue;
        }
        let [u, v] = &s.step;
        if u.degree() != 1 || v.degree() != 1 || !verify::series::regular(v) {
            continue;
        }
        let z = &u.coeffs[1] / &v.coeffs[1];
        if z <= Q::zero() || z >= Q::one() {
            continue;
        }
        for d in 1..=8usize {
            let x = Q::new(z.numer().nth_root(d as u32), z.denom().nth_root(d as u32));
            if x.pow(d as i32) != z
                || (0..3).any(|m| {
                    u.eval_i64(m) * int(d * (m as usize + 1) + 1)
                        != v.eval_i64(m) * &z * int(d * m as usize + 1)
                })
            {
                continue;
            }
            for k in 1..=4 {
                let c = &s.first * int(k);
                let obs = (x.clone(), s.target.pow(k as i32));
                clusters
                    .entry((d, c / &x))
                    .or_default()
                    .push((key.clone(), k as u8, obs));
            }
        }
    }
    let mut found = vec![];
    for ((d, slope), entries) in clusters {
        let (keys, data): (Vec<_>, Vec<_>) =
            entries.into_iter().map(|(k, n, r)| ((k, n), r)).unzip();
        // The recurrence already fixes c=slope*x and z=x^d. Only the
        // target remains unknown. Three distinct points suffice for a
        // linear fractional target. Require independent full-domain replay.
        let samples = data;
        if samples
            .iter()
            .map(|p| &p.0)
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            < 3
        {
            continue;
        }
        let Some(target) = fit(&samples) else {
            continue;
        };
        if target.iter().any(|p| p.degree() > 1) {
            continue;
        }
        let mut z = vec![Q::zero(); d + 1];
        z[d] = Q::one();
        let f = Family {
            c: P::from_coeffs(vec![Q::zero(), slope]),
            z: P::from_coeffs(z),
            d: d as u8,
            target,
            domain: [-1, 1],
            start: 0,
        };
        if f.check().is_some() {
            found.push((f, keys))
        }
    }
    found
}

/// Solve for integer powers of the supplied family values.
pub fn reuse(s: &verify::series::Combination, laws: &[Family; 2]) -> Option<verify::series::Reuse> {
    use verify::series::Reuse;
    if s.z <= Q::zero() || s.z >= Q::one() {
        return None;
    }
    let mut w = Reuse {
        laws: laws.clone(),
        points: [
            s.z.clone(),
            Q::new(s.z.numer().nth_root(2), s.z.denom().nth_root(2)),
        ],
        exponents: [0, 0],
        power: 1,
    };
    let mut coeff = [Q::zero(), Q::zero()];
    for (i, [plain, prefix, shift]) in s.blocks.iter().enumerate() {
        let k = &s.z * (plain + prefix / (Q::one() - &s.z)) + shift;
        if !k.is_zero() {
            let c = laws[i].c.eval(&w.points[i]);
            if c.is_zero() {
                return None;
            }
            coeff[i] = k / c;
        }
    }
    for power in 1..=64 {
        let exp = coeff.each_ref().map(|x| x * int(power));
        if exp.iter().all(Q::is_integer) {
            w.power = power as u8;
            for (i, e) in exp.iter().enumerate() {
                w.exponents[i] = e.to_integer().try_into().ok()?
            }
            return w.check(s).map(|()| w);
        }
    }
    None
}

/// Reverse the integral expansion. With y=1-t^d, choose scale so that
/// 1-scale*(1-y)^a*y^b is divisible by 1-z+zy. Export only the resulting
/// term recurrence. A separate search must recover a witness from scratch.
fn lift(f: &Family, x: &Q, a: usize, b: usize) -> Option<Series> {
    let z = f.z.eval(x);
    if z.is_zero() || z.abs() >= Q::one() {
        return None;
    }
    let c = f.c.eval(x);
    let scale = z.pow((a + b) as i32) / (&z - Q::one()).pow(b as i32);
    let k = a + b - 1;
    let w = quotient(a, b, &scale, &z, &c)?;
    let prod = |slope: usize, offset: Q, len: usize| -> Option<P> {
        let mut p = P::one();
        for i in 0..len {
            p = p
                .mul(&P::from_coeffs(vec![&offset + int(i), int(slope)]))
                .ok()?
        }
        Some(p)
    };
    let h = Q::one() / int(f.d as usize);
    let sum = &h + Q::one();
    let mut num = P::zero();
    for (j, coeff) in w.iter().enumerate() {
        let part = prod(b, Q::one(), j)?
            .mul(&prod(a + b, &sum + int(j), k - j)?)
            .ok()?;
        num = num.add(&part.scale(coeff));
    }
    let den = prod(a + b, sum.clone(), k)?;
    let first = num.eval_i64(0) / den.eval_i64(0);
    let u = prod(a, h, a)?
        .mul(&prod(b, Q::one(), b)?)
        .ok()?
        .mul(&num.shift(1).ok()?)
        .ok()?
        .mul(&den)
        .ok()?
        .scale(&scale);
    let v = prod(a + b, sum, a + b)?
        .mul(&num)
        .ok()?
        .mul(&den.shift(1).ok()?)
        .ok()?;
    Some(Series {
        kind: Default::default(),
        first,
        step: [u, v],
        target: f.target[0].eval(x) / f.target[1].eval(x),
    })
}

pub fn expand(laws: &[Family], points: &[Q]) -> Vec<Series> {
    let mut out = vec![];
    for f in laws {
        if f.check().is_none() {
            continue;
        }
        for x in points {
            if x.abs() >= Q::one() {
                continue;
            }
            for a in 1..=3 {
                for b in 1..=4 - a {
                    if let Some(s) = lift(f, x, a, b) {
                        out.push(s)
                    }
                }
            }
        }
    }
    out
}

/// Infer one two-variable quotient from short Cauchy products.
/// The search has no access to the higher powers used for prediction tests.
pub fn power_law(parent: Family) -> Option<verify::series::PowerLaw> {
    parent.check()?;
    let base: Vec<_> = (0..5)
        .map(|n| Q::one() / int(parent.d as usize * n + 1))
        .collect();
    let mut previous = base.clone();
    let mut matrix = vec![];
    for p in 2..=4 {
        let mut prefix = Q::zero();
        let mut current = vec![];
        for n in 0..base.len() {
            prefix += &previous[n];
            let term: Q = (0..=n).map(|i| &base[n - i] * &previous[i]).sum();
            let ratio = &term / &prefix;
            matrix.push(vec![
                Q::one(),
                int(n),
                int(p),
                -&ratio,
                -&ratio * int(n),
                -&ratio * int(p),
            ]);
            current.push(term);
        }
        previous = current;
    }
    let v = unique(matrix, 6, 5)?;
    let law = verify::series::PowerLaw {
        parent,
        numerator: v[..3].to_vec().try_into().ok()?,
        denominator: v[3..].to_vec().try_into().ok()?,
    };
    law.check().map(|()| law)
}

/// Reconstruct the two logarithm coefficients from the first two terms.
pub fn binomial(s: &verify::series::BinomialSum) -> Option<verify::series::BinomialProof> {
    use num_traits::ToPrimitive;
    use verify::series::{BinomialProof, Reduction};
    let r = Q::one() - &s.z;
    if !r.is_positive() {
        return None;
    }
    let root = Q::new(r.numer().sqrt(), r.denom().sqrt());
    if root.pow(2) != r {
        return None;
    }
    let [u, v, w, _, _] = &s.weights;
    let propose = |reduction| {
        let proof = BinomialProof {
            root: root.clone(),
            reduction,
        };
        proof.check(s).map(|()| proof)
    };
    if s.kind == verify::series::TargetKind::Log {
        let first = u / int(2) + (v / int(2) + w * int(3) / int(4)) / &root;
        let second = u * int(3) / int(16) + (v * int(5) / int(16) + w * int(13) / int(32)) / &root;
        let b = int(32) * (second - &first / int(2));
        let a = -int(2) * first - &b / int(2);
        for d in 1..=64 {
            let (x, y) = (&a * int(d), &b * int(d));
            if x.is_integer() && y.is_integer() {
                return propose(Reduction::Logs {
                    a: x.to_integer().to_i32()?,
                    b: y.to_integer().to_i32()?,
                    d: d as i32,
                });
            }
        }
        None
    } else {
        (1..=12).find_map(|power| propose(Reduction::OddSquare { power }))
    }
}

/// Infer each normalization from its first nonzero Taylor coefficient.
/// e_(j-1) on j-1 variables is their product.
pub fn ladder(s: &verify::series::LadderSum) -> Option<verify::series::LadderProof> {
    if s.weights.len() > 8 {
        return None;
    }
    let (mut central, mut product) = (Q::one(), Q::one());
    let constants: Vec<_> = (1..=s.weights.len())
        .map(|j| {
            central *= int(2 * j - 1) / int(2 * j);
            product /= int(j * j);
            &product / &central
        })
        .collect();
    (1..=12)
        .map(|divisor| verify::series::LadderProof {
            divisor,
            constants: constants.clone(),
        })
        .find(|w| w.check(s).is_some())
}

/// Raise the elementary symmetric degree by one. The coefficients of
/// theta^p and theta^p tan(theta) both acquire 4/((p+1)(p+2)).
/// Reconstruct the proof from the new statement without copying constants.
pub fn raise_ladder(
    s: &verify::series::LadderSum,
    parent: &verify::series::LadderProof,
) -> Option<verify::series::LadderSum> {
    parent.check(s)?;
    if s.weights.len() >= 8 {
        return None;
    }
    let mut child = s.clone();
    let k = usize::from(parent.divisor);
    let p = usize::from(s.exponent);
    child.weights.insert(0, Default::default());
    child.exponent += 2;
    child.multiple *= int(4) / int(k * k * (p + 1) * (p + 2));
    Some(child)
}

/// Recover the exponential rate from the recurrence, then test endpoints.
pub fn integral_square(goal: &Series) -> Option<verify::series::IntegralSquare> {
    let [u, v] = &goal.step;
    if u.degree() != v.degree() || v.coeffs.last()?.is_zero() {
        return None;
    }
    let scale = u.coeffs.last()? / v.coeffs.last()?;
    (1..=12)
        .map(|power| verify::series::IntegralSquare {
            scale: scale.clone(),
            power,
        })
        .find(|w| w.check(goal).is_some())
}

/// Fit the quotient of the finite partial-sum difference and the base term.
/// The samples only propose a rational function. Replay proves the identity.
pub fn transport(
    goal: &Series,
    base: &Series,
    proof: &verify::series::BaseProof,
) -> Option<verify::series::Transport> {
    transport_with_filter(goal, base, proof, true)
}

pub fn transport_with_filter(
    goal: &Series,
    base: &Series,
    proof: &verify::series::BaseProof,
    filter: bool,
) -> Option<verify::series::Transport> {
    if goal.kind != base.kind
        || goal.target != base.target
        || goal == base
        || !verify::series::regular(&goal.step[1])
    {
        return None;
    }
    proof.check(base)?;
    let mut a = goal.first.clone();
    let mut b = base.first.clone();
    let mut ratios = vec![];
    let mut delta = Q::zero();
    let mut samples = vec![];
    for m in 0..15 {
        if b.is_zero() {
            return None;
        }
        ratios.push(&a / &b);
        samples.push((int(m), &delta / &b));
        delta += &a - &b;
        a *= goal.step[0].eval_i64(m as i64) / goal.step[1].eval_i64(m as i64);
        b *= base.step[0].eval_i64(m as i64) / base.step[1].eval_i64(m as i64);
    }
    let replay = |boundary, correction| {
        let witness = verify::series::Transport {
            base: base.clone(),
            proof: proof.clone(),
            boundary,
            correction,
        };
        witness.check(goal).map(|()| witness)
    };
    if (!filter || super::boundary::possible(&samples))
        && let Some(w) = fit_bounded(&samples, 6).and_then(|b| replay(b, None))
    {
        return Some(w);
    }
    let verify::series::BaseProof::Moment(proof) = proof else {
        return None;
    };
    if !proof.half_power {
        return None;
    }
    // Fit the boundary B and a compensating binomial term C together.
    // The last column fixes the coefficient of the goal at one.
    for n in 1..=7 {
        let mut mat = vec![];
        for (m, ratio) in ratios.iter().enumerate() {
            let step = base.step[0].eval_i64(m as i64) / base.step[1].eval_i64(m as i64);
            let now = |j: usize| int(m).pow(j as i32);
            let next = |j: usize| int(m + 1).pow(j as i32) * &step;
            let mut row: Vec<_> = (0..n).map(|j| next(j) - now(j)).collect();
            row.extend((0..n).map(now));
            row.push(Q::one() - ratio);
            mat.push(row);
            let mut binomial = vec![Q::zero(); n];
            binomial.extend(
                (0..n).map(|j| int(2 * m + 2) * next(j) - &proof.scale * int(2 * m + 1) * now(j)),
            );
            binomial.push(Q::zero());
            mat.push(binomial);
        }
        if let Some(v) = unique(mat, 2 * n + 1, 2 * n) {
            let b = P::from_coeffs(v[..n].to_vec());
            let c = P::from_coeffs(v[n..2 * n].to_vec());
            if let Some(w) = replay([b, P::one()], Some(c)) {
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
    fn inverse_factor_recovers_large_coprime_pairs() {
        for a in 1..=3 {
            for b in 1..=3 {
                for (p, q) in [(3, 1), (169, 25), (65537, 137)] {
                    let z = int(q) / int(p);
                    let scale = z.pow((a + b) as i32) / (&z - Q::one()).pow(b as i32);
                    assert_eq!(inverse_factor(&scale, a, b), Some(z));
                    assert_eq!(inverse_factor(&-scale, a, b), None);
                    let z = -int(q) / int(p);
                    let scale = z.pow((a + b) as i32) / (&z - Q::one()).pow(b as i32);
                    assert_eq!(negative_factor(&scale, a, b), Some(z));
                    assert_eq!(negative_factor(&-scale, a, b), None);
                }
            }
        }
        assert_eq!(inverse_factor(&(-int(2)), 1, 1), None);
    }
    #[test]
    fn rejects_inconsistent_or_ambiguous_samples() {
        let mut data = (1..=4)
            .map(|j| {
                let x = int(j) / int(j + 1);
                Observation {
                    terms: (0..5).map(|m| x.pow(m + 1) / int(m as usize + 1)).collect(),
                    target: Q::one() / (Q::one() - &x),
                    x,
                    start: 0,
                }
            })
            .collect::<Vec<_>>();
        assert!(infer(&data).is_some());
        assert!(infer(&data[..3]).is_none());
        data[0].start = 1;
        assert!(infer(&data).is_none());
        data[0].start = 0;
        data[0].terms[3] += Q::one();
        assert!(infer(&data).is_none());
        // A constant target fits every training point, but fails the derivative.
        data[0].terms[3] -= Q::one();
        for r in &mut data {
            r.target = int(2);
        }
        assert!(infer(&data).is_none());
    }
}
