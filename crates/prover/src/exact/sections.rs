//! Split a polynomial by the powers of all but one variable. Use the
//! existing univariate square and interval methods on each coefficient.
mod contact;
mod fraction;
use super::{bounds, nonnegative};
use crate::sparse_sos;
use expr::{Monomial, Poly, PolyLimits};
use num_rational::BigRational as Q;
use num_traits::{One, Signed};
use proof::Sign;
use std::collections::BTreeMap;
use verify::{L0Rule as R, Problem, ProofCert};

fn sections(p: &Poly, x: &str) -> Option<Vec<(Poly, Poly)>> {
    let mut terms = BTreeMap::<Monomial, BTreeMap<Monomial, Q>>::new();
    for (m, c) in p.terms() {
        let mut rest = m.powers().clone();
        let factor = match rest.remove(x) {
            Some(k) => Monomial::from_powers([(x.to_owned(), k)].into()),
            None => Monomial::one(),
        };
        terms
            .entry(Monomial::from_powers(rest))
            .or_default()
            .insert(factor, c.clone());
    }
    if !(2..=12).contains(&terms.len()) {
        return None;
    }
    Some(
        terms
            .into_iter()
            .map(|(m, coeff)| {
                (
                    Poly::from_terms([(m, Q::one())].into()),
                    Poly::from_terms(coeff),
                )
            })
            .collect(),
    )
}

fn attempt(problem: &Problem, x: &str, blocks: Vec<(Poly, Poly)>) -> Option<ProofCert> {
    let cap = PolyLimits::default();
    let (mut b, _, _, strict) = sparse_sos::lower_poly_target(problem, cap)?;
    if strict {
        return None;
    }
    let mut sum = None;
    let names = [x.to_owned()];
    for (m, p) in blocks {
        let coeff = nonnegative(&mut b, &p, &names, true)?;
        let id = if m == Poly::one() {
            coeff
        } else {
            let weight = b.sign(&m.to_expr(), Sign::Nonnegative)?;
            b.push_step(R::MulNonNeg(weight, coeff))
        };
        sum = Some(match sum {
            None => id,
            Some(prev) => b.push_step(R::AddNonNeg(prev, id)),
        });
    }
    let c = b.finish(sum?);
    problem.check_proof(&c, cap).ok()?;
    Some(c)
}

/// Express each original monomial as a linear combination of known
/// nonnegative polynomials. The verifier checks the resulting sum directly.
fn change_basis(blocks: &[(Poly, Poly)], weights: &[&Poly]) -> Option<Vec<(Poly, Poly)>> {
    let n = blocks.len();
    let mut rows = vec![];
    for (i, (m, _)) in blocks.iter().enumerate() {
        let key = m.terms().keys().next()?;
        let mut row = weights
            .iter()
            .map(|w| w.terms().get(key).cloned().unwrap_or_default())
            .collect::<Vec<_>>();
        row.resize(2 * n, Q::default());
        row[n + i] = -Q::one();
        rows.push(row);
    }
    let basis = algebra::rational_nullspace_basis(rows, 2 * n)?;
    if basis.len() != n || basis.iter().enumerate().any(|(i, v)| v[n + i] != Q::one()) {
        return None;
    }
    let mut result = vec![];
    for (i, w) in weights.iter().enumerate() {
        let mut coeff = Poly::zero();
        for ((_, p), v) in blocks.iter().zip(&basis) {
            coeff = coeff.add(&p.scale(&v[i]), PolyLimits::default()).ok()?;
        }
        if !coeff.is_zero() {
            result.push(((*w).clone(), coeff));
        }
    }
    Some(result)
}

/// A ranking hint learned only after replay. It stores the signs and
/// degrees of terms, without variable names or numerical coefficients.
#[derive(Default, Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct SectionHistory {
    choices: Vec<(Pattern, u32)>,
}

type Pattern = Vec<Vec<(bool, u32)>>;
fn shape(weights: &[&Poly]) -> Pattern {
    let mut types = weights
        .iter()
        .map(|p| {
            let mut v = p
                .terms()
                .iter()
                .map(|(m, c)| (c.is_negative(), m.degree()))
                .collect::<Vec<_>>();
            v.sort_unstable();
            v
        })
        .collect::<Vec<_>>();
    types.sort_unstable();
    types
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SearchOrder {
    Original,
    Replace,
    Planes,
    Contact,
}

impl SectionHistory {
    /// Learn only from a proved decomposition. Return a fresh proof
    /// and the number of bases tried. Never reuse a conclusion.
    pub fn solve(&mut self, p: &Problem, learn: bool) -> Option<(ProofCert, usize)> {
        self.search(p, learn, SearchOrder::Original)
    }

    pub fn outer_weights(&mut self, p: &Problem) -> Option<(ProofCert, usize)> {
        self.search(p, false, SearchOrder::Replace)
    }

    pub fn support_planes(&mut self, p: &Problem) -> Option<(ProofCert, usize)> {
        self.search(p, false, SearchOrder::Planes)
    }

    fn search(
        &mut self,
        p: &Problem,
        learn: bool,
        order: SearchOrder,
    ) -> Option<(ProofCert, usize)> {
        let cap = PolyLimits::default();
        let (b, target, _, strict) = sparse_sos::lower_poly_target(p, cap)?;
        if strict || target.num_terms() > 96 || target.degree() > 16 || !b.radical_lifts.is_empty()
        {
            return None;
        }
        let mut count = 0;
        for x in target.to_expr().free_vars() {
            if bounds(&b, &x).is_some()
                && let Some(blocks) = sections(&target, &x)
                && let Some((c, key)) = ranked(p, &x, &blocks, &b, Some(self), &mut count, order)
            {
                verify::verify_proof(p, &c, cap).ok()?;
                if learn && self.choices.len() < 128 {
                    if let Some((_, hits)) = self.choices.iter_mut().find(|(k, _)| *k == key) {
                        *hits = hits.saturating_add(1);
                    } else {
                        self.choices.push((key, 1));
                    }
                }
                return Some((c, count));
            }
        }
        None
    }
}

fn alternative(
    p: &Problem,
    x: &str,
    blocks: &[(Poly, Poly)],
    b: &proof::CertBuilder,
) -> Option<ProofCert> {
    Some(ranked(p, x, blocks, b, None, &mut 0, SearchOrder::Contact)?.0)
}

/// Pick a pair that implies every other weight inequality. Check the
/// final orientations, since the weights need not fit in a half plane.
fn outer_pair(candidates: &[&Poly], blocks: &[(Poly, Poly)]) -> Option<u32> {
    if blocks.len() != 2 || candidates.len() < 2 {
        return None;
    }
    let a = blocks[0].0.terms().keys().next()?;
    let b = blocks[1].0.terms().keys().next()?;
    let points = candidates
        .iter()
        .map(|w| {
            (
                w.terms().get(a).cloned().unwrap_or_default(),
                w.terms().get(b).cloned().unwrap_or_default(),
            )
        })
        .collect::<Vec<_>>();
    let cross = |i: usize, j: usize| &points[i].0 * &points[j].1 - &points[i].1 * &points[j].0;
    let mut l = 0;
    let mut r = (1..points.len()).find(|&j| cross(l, j) != Q::default())?;
    if cross(l, r).is_negative() {
        std::mem::swap(&mut l, &mut r);
    }
    for j in 0..points.len() {
        if cross(l, j).is_negative() {
            l = j;
        } else if cross(j, r).is_negative() {
            r = j;
        }
    }
    if !cross(l, r).is_positive()
        || (0..points.len()).any(|j| cross(l, j).is_negative() || cross(j, r).is_negative())
    {
        return None;
    }
    Some((1 << l) | (1 << r))
}

/// Start with independent columns. In coordinates of the current
/// basis, a column with one positive and some negative entries can
/// replace the corresponding basis column. The old column is then a
/// nonnegative combination of the new ones. Stop if no such step exists.
fn outer_basis(candidates: &[&Poly], blocks: &[(Poly, Poly)]) -> Option<u32> {
    if blocks.len() == 2 {
        return outer_pair(candidates, blocks);
    }
    let n = blocks.len();
    let m = candidates.len();
    let mut rows = vec![];
    for (monomial, _) in blocks {
        let key = monomial.terms().keys().next()?;
        rows.push(
            candidates
                .iter()
                .map(|p| p.terms().get(key).cloned().unwrap_or_default())
                .collect::<Vec<_>>(),
        );
    }
    let mut mask = 0;
    let pivot = |rows: &mut Vec<Vec<Q>>, i: usize, j: usize| {
        let a = rows[i][j].clone();
        for x in &mut rows[i] {
            *x /= &a;
        }
        let v = rows[i].clone();
        for (k, r) in rows.iter_mut().enumerate() {
            if i == k {
                continue;
            }
            let c = r[j].clone();
            for (x, y) in r.iter_mut().zip(&v) {
                *x -= &c * y;
            }
        }
    };
    let mut base = vec![];
    for j in 0..m {
        if let Some(i) = (base.len()..n).find(|&i| rows[i][j] != Q::default()) {
            rows.swap(i, base.len());
            pivot(&mut rows, base.len(), j);
            base.push(j);
            mask |= 1 << j;
        }
    }
    if base.len() != n {
        return None;
    }
    for _ in 0..=m - n {
        if rows.iter().flatten().all(|v| !v.is_negative()) {
            return Some(mask);
        }
        let (i, j) = (0..m).find_map(|j| {
            if !rows.iter().any(|r| r[j].is_negative()) {
                return None;
            }
            let mut pos = (0..n).filter(|&i| rows[i][j].is_positive());
            let i = pos.next()?;
            pos.next().is_none().then_some((i, j))
        })?;
        mask ^= (1 << base[i]) | (1 << j);
        base[i] = j;
        pivot(&mut rows, i, j);
    }
    None
}

/// Find n supporting planes. Their zero patterns select columns
/// that belong to all planes but one. If every pattern is present,
/// the planes and selected columns are dual up to positive scaling.
fn facets(candidates: &[&Poly], blocks: &[(Poly, Poly)]) -> Option<u32> {
    let n = blocks.len();
    let m = candidates.len();
    let mut points = vec![Vec::with_capacity(n); m];
    for (u, _) in blocks {
        let key = u.terms().keys().next()?;
        for (v, c) in points.iter_mut().zip(candidates) {
            v.push(c.terms().get(key).cloned().unwrap_or_default());
        }
    }
    let mut planes = std::collections::BTreeSet::new();
    for mask in (1_u32..1 << m).filter(|v| v.count_ones() == n as u32 - 1) {
        if planes.iter().any(|&other| mask & other == mask) {
            continue;
        }
        let rows = points
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, v)| v.clone())
            .collect();
        let basis = algebra::rational_nullspace_basis(rows, n)?;
        let [normal] = basis.as_slice() else {
            continue;
        };
        let mut support = mask;
        let mut sign = None;
        for (i, v) in points.iter().enumerate() {
            if mask & (1 << i) != 0 {
                continue;
            }
            let y: Q = v.iter().zip(normal).map(|(a, b)| a * b).sum();
            if y == Q::default() {
                support |= 1 << i;
            } else if sign.is_some_and(|s| s != y.is_positive()) {
                support = 0;
                break;
            } else {
                sign = Some(y.is_positive());
            }
        }
        if support == 0 || support.count_ones() == m as u32 {
            continue;
        }
        planes.insert(support);
        if planes.len() == n {
            let mut selected = 0;
            for &plane in &planes {
                let outside = planes
                    .iter()
                    .filter(|&&v| v != plane)
                    .fold(!plane, |a, &b| a & b);
                if outside == 0 {
                    return None;
                }
                selected |= 1 << outside.trailing_zeros();
            }
            return Some(selected);
        }
    }
    None
}

fn ranked(
    p: &Problem,
    x: &str,
    blocks: &[(Poly, Poly)],
    b: &proof::CertBuilder,
    history: Option<&SectionHistory>,
    count: &mut usize,
    order: SearchOrder,
) -> Option<(ProofCert, Pattern)> {
    let n = blocks.len();
    if n > 6 {
        return None;
    }
    let support = blocks
        .iter()
        .flat_map(|(m, _)| m.terms().keys())
        .collect::<std::collections::BTreeSet<_>>();
    let one = Poly::one();
    let candidates = b
        .nonneg_steps
        .keys()
        .chain([&one])
        .filter(|w| !w.is_zero() && w.terms().keys().all(|k| support.contains(k)))
        .take(10)
        .collect::<Vec<_>>();
    if candidates.len() < n || candidates.iter().all(|w| w.num_terms() == 1) {
        return None;
    }
    let weights_for = |mask: u32| {
        candidates
            .iter()
            .enumerate()
            .filter_map(|(i, w)| (mask & (1 << i) != 0).then_some(*w))
            .collect::<Vec<_>>()
    };
    let mut masks = (1_u32..1 << candidates.len())
        .filter(|m| m.count_ones() == n as u32)
        .collect::<Vec<_>>();
    if let Some(h) = history
        && !h.choices.is_empty()
    {
        masks.sort_by_cached_key(|&m| {
            std::cmp::Reverse({
                let key = shape(&weights_for(m));
                h.choices
                    .iter()
                    .find(|(k, _)| *k == key)
                    .map_or(0, |(_, n)| *n)
            })
        });
    }
    if order != SearchOrder::Original
        && let Some(pair) = outer_basis(&candidates, blocks).or_else(|| {
            (order != SearchOrder::Replace)
                .then(|| facets(&candidates, blocks))
                .flatten()
        })
        && let Some(i) = masks.iter().position(|&m| m == pair)
    {
        masks[..=i].rotate_right(1);
    } else if order == SearchOrder::Contact
        && let Some(c) = contact::propose(p, x, blocks, &candidates)
            .or_else(|| fraction::propose(p, x, blocks, &candidates))
    {
        return Some((c, shape(&candidates)));
    }
    for mask in masks.into_iter().take(16) {
        *count += 1;
        let weights = weights_for(mask);
        if weights.iter().any(|v| v.num_terms() > 1)
            && let Some(next) = change_basis(blocks, &weights)
            && let Some(c) = attempt(p, x, next)
        {
            return Some((c, shape(&weights)));
        }
    }
    None
}

pub(super) fn propose(p: &Problem, target: &Poly, b: &proof::CertBuilder) -> Option<ProofCert> {
    let actual = target.to_expr().free_vars();
    if !(2..=6).contains(&actual.len()) || target.degree() < 3 || !b.radical_lifts.is_empty() {
        return None;
    }
    for x in actual {
        if bounds(b, &x).is_some()
            && let Some(blocks) = sections(target, &x)
            && let Some(c) =
                attempt(p, &x, blocks.clone()).or_else(|| alternative(p, &x, &blocks, b))
        {
            return Some(c);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    use num_traits::Zero;
    #[test]
    fn tied_maxima() -> Result<(), Box<dyn std::error::Error>> {
        let cap = PolyLimits::default();
        let mut stats = [0; 4];
        for side in ["t", "(1-t)"] {
            for (a, d) in [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (2, 5), (3, 5)] {
                for exponent in [2, 4] {
                    for sign in ["+", "-"] {
                        let statement =
                            format!("{side}*({d}*t-{a})^{exponent}*(u*(1+t){sign}v*(2-t))>=0");
                        let p = Problem {
                            variables: vec!["t".into(), "u".into(), "v".into()],
                            assumptions: ["t>=0", "1-t>=0", "u>=0", "v>=0"]
                                .iter()
                                .map(|s| parse_relation(s))
                                .collect::<Result<_, _>>()?,
                            goal: parse_relation(&statement)?,
                        };
                        let (mut b, target, vars, _) =
                            sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                        let base = nonnegative(&mut b, &target, &vars, true).map(|i| b.finish(i));
                        if let Some(c) = base {
                            verify::verify_proof(&p, &c, cap)?;
                            stats[0] += 1;
                        }
                        let proof = super::super::prove(&p, true, false, true);
                        if sign == "-" {
                            assert!(proof.is_none());
                            let at = if side == "t" { Q::one() } else { Q::zero() };
                            let witness = verify::CounterexampleCert {
                                assignment: BTreeMap::from([
                                    ("t".into(), at),
                                    ("u".into(), Q::zero()),
                                    ("v".into(), Q::one()),
                                ]),
                                precision_bits: 128,
                            };
                            verify::verify_counterexample(&p, &witness)?;
                            stats[3] += 1;
                            continue;
                        }
                        let c = proof.ok_or("missing proof")?;
                        verify::verify_proof(&p, &c, cap)?;
                        stats[1] += 1;
                        for at in [
                            Q::new(a.into(), d.into()),
                            if side == "t" { Q::zero() } else { Q::one() },
                        ] {
                            let point = BTreeMap::from([
                                ("t".into(), at),
                                ("u".into(), Q::one()),
                                ("v".into(), Q::one()),
                            ]);
                            assert!(verify::verify_attainment(&p, &point));
                            stats[2] += 1;
                        }
                    }
                }
            }
        }
        println!("baseline, new, equalities, rejected {stats:?}");
        Ok(())
    }

    #[test]
    fn dependent_weights() -> Result<(), Box<dyn std::error::Error>> {
        let cap = PolyLimits::default();
        let mut stats = [0; 3];
        for a in 1..=4 {
            for d in 1..=4 {
                for (f, g) in [("u", "v"), ("u^2", "v^2"), ("u*v", "v^2")] {
                    let lhs = format!("({a}*{f}-{d}*{g})");
                    let p = Problem {
                        variables: vec!["t".into(), "u".into(), "v".into()],
                        assumptions: ["t>=0", "1-t>=0", &format!("{lhs}>=0"), &format!("{g}>=0")]
                            .iter()
                            .map(|s| parse_relation(s))
                            .collect::<Result<_, _>>()?,
                        goal: parse_relation(&format!(
                            "{lhs}*(2*t-1)^2*(1+t)+{g}*(3*t-1)^2*(2-t)>=0"
                        ))?,
                    };
                    let (b, target, _, _) =
                        sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                    let blocks = sections(&target, "t").ok_or("missing blocks")?;
                    stats[0] += usize::from(attempt(&p, "t", blocks.clone()).is_some());
                    let cert = alternative(&p, "t", &blocks, &b).ok_or("no basis")?;
                    verify::verify_proof(&p, &cert, cap)?;
                    stats[1] += 1;
                    let mut bad = p.clone();
                    bad.assumptions.remove(2);
                    assert!(verify::verify_proof(&bad, &cert, cap).is_err());
                    let witness = verify::CounterexampleCert {
                        assignment: BTreeMap::from([
                            ("u".into(), Q::zero()),
                            ("v".into(), Q::one()),
                            ("t".into(), Q::new(1.into(), 3.into())),
                        ]),
                        precision_bits: 128,
                    };
                    verify::verify_counterexample(&bad, &witness)?;
                    stats[2] += 1;
                }
            }
        }
        println!("raw, changed basis, counterexamples {stats:?}");
        Ok(())
    }
}
