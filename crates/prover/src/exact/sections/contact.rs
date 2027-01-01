//! Recover repeated factors at points where the coefficient vector is
//! parallel to a known weight. A polynomial identity checks the resulting sum.
use super::attempt;
use expr::{Poly, PolyLimits};
use num_rational::BigRational as Q;

use verify::{Problem, ProofCert};

fn coefficients(w: &Poly, blocks: &[(Poly, Poly)]) -> Option<Vec<Q>> {
    blocks
        .iter()
        .map(|(m, _)| {
            Some(
                w.terms()
                    .get(m.terms().keys().next()?)
                    .cloned()
                    .unwrap_or_default(),
            )
        })
        .collect()
}

fn contact(w: &Poly, blocks: &[(Poly, Poly)], x: &str) -> Option<(usize, Poly)> {
    let cap = PolyLimits::default();
    let v = coefficients(w, blocks)?;
    let k = v.iter().position(|q| q != &Q::default())?;
    let mut gcd = Poly::zero();
    for (i, (_, c)) in blocks.iter().enumerate() {
        let cross = c.scale(&v[k]).sub(&blocks[k].1.scale(&v[i]), cap).ok()?;
        if cross.is_zero() {
            continue;
        }
        gcd = algebra::univariate_gcd(&gcd, &cross, cap)?;
        if gcd.degree() < 2 {
            return None;
        }
    }
    let (factor, _) = algebra::square_factor(&gcd, x, cap)?;
    Some((k, factor.pow(2, cap).ok()?))
}

/// Solve rhs * h = lhs modulo f. This uses polynomial division,
/// so a double root imposes both value and derivative conditions.
fn multiplier(lhs: &Poly, rhs: &Poly, f: &Poly) -> Option<Poly> {
    let cap = PolyLimits::default();
    let (mut a, mut b) = (f.clone(), rhs.clone());
    let (mut u, mut v) = (Poly::zero(), Poly::one());
    while !b.is_zero() {
        let (q, r) = algebra::divide(&a, &b, cap)?;
        let next = u.sub(&q.mul(&v, cap).ok()?, cap).ok()?;
        (a, b) = (b, r);
        (u, v) = (v, next);
    }
    let scale = a.as_constant()?;
    if scale == Q::default() {
        return None;
    }
    let (_, result) = algebra::divide(&u.mul(lhs, cap).ok()?.scale(&scale.recip()), f, cap)?;
    Some(result)
}

/// Smallest k for which h(t)+k(t-r)^2 is nonnegative on the interval.
/// With z=t-r, maximize -h(r)/z²-h'(r)/z at the endpoints and critical point.
fn lower(h: &Poly, square: &Poly, x: &str, lo: &Q, hi: &Q) -> Option<Q> {
    use std::collections::BTreeMap;
    if h.degree() > 1 || square.degree() != 2 {
        return None;
    }
    let q = |n: i64| Q::from_integer(n.into());
    let line = |p: &Poly| {
        p.terms()
            .get(&expr::Monomial::var(x))
            .cloned()
            .unwrap_or_default()
    };
    let r = -line(square) / q(2);
    if r <= *lo
        || r >= *hi
        || square.eval_rational(&BTreeMap::from([(x.into(), r.clone())]))? != q(0)
    {
        return None;
    }
    let c = h.eval_rational(&BTreeMap::from([(x.into(), r.clone())]))?;
    if c <= q(0) {
        return None;
    }
    let slope = line(h);
    let mut zs = vec![lo - &r, hi - &r];
    if slope != q(0) {
        let z = q(-2) * &c / &slope;
        if zs[0] < z && z < zs[1] {
            zs.push(z);
        }
    }
    zs.iter().map(|z| (-&c / z - &slope) / z).max()
}

/// A one-dimensional dependence permits one shared adjustment. Intersect
/// all the resulting lower and upper bounds. The final L0 replay checks
/// both the signs and the cancellation, independently of this search.
fn repair(
    p: &Problem,
    x: &str,
    blocks: &[(Poly, Poly)],
    parts: &[(Poly, Poly, Poly, Poly)],
) -> Option<ProofCert> {
    let cap = PolyLimits::default();
    let (b, _, _, _) = crate::sparse_sos::lower_poly_target(p, cap)?;
    let (lo, hi) = super::bounds(&b, x)?;
    let mut matrix = vec![vec![]; blocks.len()];
    let mut limits = vec![];
    for (w, f, _, h) in parts {
        for (row, q) in matrix.iter_mut().zip(coefficients(w, blocks)?) {
            row.push(q);
        }
        limits.push(lower(h, f, x, &lo, &hi)?);
    }
    let basis = algebra::rational_nullspace_basis(matrix, parts.len())?;
    let [direction] = basis.as_slice() else {
        return None;
    };
    let mut left: Option<Q> = None;
    let mut right: Option<Q> = None;
    for (d, v) in direction.iter().zip(limits) {
        if d > &Q::default() {
            let bound = v / d;
            left = Some(left.map_or(bound.clone(), |a| a.max(bound)));
        } else if d < &Q::default() {
            let bound = v / d;
            right = Some(right.map_or(bound.clone(), |a| a.min(bound)));
        } else if v > Q::default() {
            return None;
        }
    }
    if let (Some(l), Some(r)) = (&left, &right)
        && l > r
    {
        return None;
    }
    let lambda = left.or(right)?;
    let mut out = vec![];
    for ((w, f, coeff, h), d) in parts.iter().zip(direction) {
        let adjusted = h.add(&f.scale(&(d * &lambda)), cap).ok()?;
        out.push((w.clone(), coeff.mul(&adjusted, cap).ok()?));
    }
    attempt(p, x, out)
}

pub(super) fn propose(
    p: &Problem,
    x: &str,
    blocks: &[(Poly, Poly)],
    candidates: &[&Poly],
) -> Option<ProofCert> {
    let cap = PolyLimits::default();
    if blocks.len() < 3
        || candidates.len() <= blocks.len()
        || blocks.iter().any(|(_, c)| c.degree() > 14)
    {
        return None;
    }
    let contacts = candidates
        .iter()
        .filter_map(|&w| contact(w, blocks, x).map(|(k, f)| (w, k, f)))
        .collect::<Vec<_>>();
    if contacts.len() <= blocks.len() {
        return None;
    }
    let mut parts = vec![];
    let mut out = vec![];
    for (i, (w, k, f)) in contacts.iter().enumerate() {
        let mut coeff = Poly::one();
        for (j, (_, _, other)) in contacts.iter().enumerate() {
            if i != j {
                coeff = coeff.mul(other, cap).ok()?;
            }
        }
        let (_, lhs) = algebra::divide(&blocks[*k].1, f, cap)?;
        let (_, rhs) = algebra::divide(&coeff.scale(&coefficients(w, blocks)?[*k]), f, cap)?;
        let h = multiplier(&lhs, &rhs, f)?;
        out.push(((*w).clone(), coeff.mul(&h, cap).ok()?));
        parts.push(((*w).clone(), f.clone(), coeff, h));
    }
    attempt(p, x, out).or_else(|| repair(p, x, blocks, &parts))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sparse_sos;
    use expr::parse_relation;
    use std::collections::BTreeMap;
    #[test]
    fn more_weights_than_dimensions() -> Result<(), Box<dyn std::error::Error>> {
        let cap = PolyLimits::default();
        let mut totals = [0; 3];
        for n in 4..=7_i64 {
            for d in n + 1..=n + 4 {
                let mut terms = vec![];
                let mut assumptions = vec![parse_relation("t>=0")?, parse_relation("1-t>=0")?];
                for i in 1..=n {
                    let weight = format!("(u+{i}*v+{}*z)", i * i);
                    assumptions.push(parse_relation(&format!("{weight}>=0"))?);
                    let product = (1..=n)
                        .filter(|&j| j != i)
                        .map(|j| format!("({d}*t-{j})^2"))
                        .collect::<Vec<_>>()
                        .join("*");
                    terms.push(format!("{i}*{weight}*{product}"));
                }
                let p = Problem {
                    variables: ["t", "u", "v", "z"].map(String::from).to_vec(),
                    assumptions,
                    goal: parse_relation(&format!("{}>=0", terms.join("+")))?,
                };
                let (b, target, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                let blocks = super::super::sections(&target, "t").ok_or("blocks")?;
                let mut count = 0;
                if super::super::ranked(
                    &p,
                    "t",
                    &blocks,
                    &b,
                    None,
                    &mut count,
                    super::super::SearchOrder::Planes,
                )
                .is_some()
                {
                    totals[0] += 1;
                }
                let c = super::super::super::prove(&p, true, false, true).ok_or("no proof")?;
                verify::verify_proof(&p, &c, cap)?;
                totals[1] += 1;
                for j in 1..=n {
                    let mut bad = p.clone();
                    bad.assumptions.remove((j + 1) as usize);
                    let q = |n: i64| Q::from_integer(n.into());
                    let assignment = BTreeMap::from([
                        ("t".into(), Q::new(j.into(), d.into())),
                        ("u".into(), q(j * j - 1)),
                        ("v".into(), q(-2 * j)),
                        ("z".into(), q(1)),
                    ]);
                    verify::verify_counterexample(
                        &bad,
                        &verify::CounterexampleCert {
                            assignment,
                            precision_bits: 128,
                        },
                    )?;
                    assert!(verify::verify_proof(&bad, &c, cap).is_err());
                    totals[2] += 1;
                }
            }
        }
        println!("basis, contact, deletions {totals:?}");
        Ok(())
    }

    fn four(d: i64, small: i64) -> Result<Problem, Box<dyn std::error::Error>> {
        let mut terms = vec![];
        let mut assumptions = vec![parse_relation("t>=0")?, parse_relation("1-t>=0")?];
        for (i, s) in (1..=4_i64).zip([-1, 3, -3, 1]) {
            let w = format!("(u+{i}*v+{}*z)", i * i);
            assumptions.push(parse_relation(&format!("{w}>=0"))?);
            let c = if i == 2 { small } else { 1000 };
            let h = format!("({c}+({s})*({d}*t-{i}))");
            let f = (1..=4)
                .filter(|&j| j != i)
                .map(|j| format!("({d}*t-{j})^2"))
                .collect::<Vec<_>>()
                .join("*");
            terms.push(format!("{w}*{h}*{f}"));
        }
        Ok(Problem {
            variables: ["t", "u", "v", "z"].map(String::from).to_vec(),
            assumptions,
            goal: parse_relation(&format!("{}>=0", terms.join("+")))?,
        })
    }
    #[test]
    fn slopes() -> Result<(), Box<dyn std::error::Error>> {
        let cap = PolyLimits::default();
        let mut stats = [0; 2];
        for d in 5..=12 {
            for (k, c) in [12, 1].into_iter().enumerate() {
                let p = four(d, c)?;
                let (_, f, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                assert_eq!(f.degree(), 7);
                if let Some(cert) = super::super::super::prove(&p, true, false, true) {
                    verify::verify_proof(&p, &cert, cap)?;
                    stats[k] += 1;
                }
            }
        }
        println!("linear and negative slope cases {stats:?}");
        assert_eq!(stats, [8, 8]);
        Ok(())
    }
}
