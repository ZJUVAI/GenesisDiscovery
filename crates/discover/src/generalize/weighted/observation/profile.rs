//! Classify rank by common roots of bivariate observation minors.
//! Discovery extracts coefficients in time. Replay uses time evaluations.
use super::{Law, Pencil, Poly, Product, Z, eliminate, pack, shortest, transitions};
use expr::Sturm;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use verify::{
    UniPoly as P,
    state_law::profile::{Drop, Profile},
};

fn primitive(p: &mut Vec<Z>) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    if let Some(c) = p.last() {
        let mut g = p.iter().fold(Z::zero(), |v, a| v.gcd(a));
        if c.is_negative() {
            g = -g;
        }
        for a in p {
            *a /= &g;
        }
    }
}

fn common(mut a: Vec<Z>, mut b: Vec<Z>) -> Vec<Z> {
    primitive(&mut b);
    while !b.is_empty() {
        while a.len() >= b.len() {
            let at = a.len() - b.len();
            let factor = a[a.len() - 1].clone();
            for v in &mut a {
                *v *= &b[b.len() - 1];
            }
            for (v, c) in a[at..].iter_mut().zip(&b) {
                *v -= &factor * c;
            }
            primitive(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    a
}

fn monic(a: &[Z]) -> P {
    let Some(v) = a.last() else {
        return P::zero();
    };
    P::from_coeffs(a.iter().map(|c| Q::new(c.clone(), v.clone())).collect())
}

fn content(p: &Poly) -> Vec<Z> {
    let mut coeffs = vec![vec![]; 11];
    for (&(i, j), c) in p {
        coeffs[i].resize(j + 1, Z::zero());
        coeffs[i][j] = c.clone();
    }
    coeffs.into_iter().fold(vec![], common)
}

fn isolate(top: &P) -> Option<Vec<(Q, Q)>> {
    if top.degree() == 0 {
        return Some(vec![]);
    }
    let chain = Sturm::new(top.coeffs.clone())?;
    let r = chain.radius();
    let mut todo = vec![(-&r, r)];
    let mut out = vec![];
    let mut budget = 8192;
    while let Some((a, b)) = todo.pop() {
        if budget == 0 {
            return None;
        }
        budget -= 1;
        let count = chain.count(&a, &b)?;
        if count == 0 {
            continue;
        }
        if count == 1 && &b - &a <= Q::new(1.into(), 1024.into()) {
            out.push((a, b));
            continue;
        }
        let mut split = None;
        for i in 2..=top.degree() + 2 {
            let m = &a + (&b - &a) / Q::from_integer(i.into());
            if !top.eval(&m).is_zero() {
                split = Some(m);
                break;
            }
        }
        let m = split?;
        todo.push((m.clone(), b));
        todo.push((a, m));
    }
    Some(out)
}

fn present(a: &[Z], top: &[Z], lo: &Q, hi: &Q) -> Option<bool> {
    let g = common(top.to_vec(), a.to_vec());
    if g.len() == 1 {
        return Some(true);
    }
    Some(Sturm::new(monic(&g).coeffs)?.count(lo, hi)? == 0)
}

struct Candidate {
    columns: Vec<usize>,
    leading: Vec<Z>,
    polys: Vec<Poly>,
}

// A chosen column projection can vanish even while the true order
// stays fixed. Cancel common parameter factors across the entire law.
fn normalize(mut law: Law) -> Option<Law> {
    let divisor = law
        .coefficients
        .iter()
        .flatten()
        .cloned()
        .fold(vec![], common);
    if divisor.len() <= 1 {
        return Some(law);
    }
    for row in law
        .coefficients
        .iter_mut()
        .flatten()
        .filter(|r| !r.is_empty())
    {
        let mut quotient = vec![Z::zero(); row.len().checked_sub(divisor.len())? + 1];
        while row.len() >= divisor.len() {
            let offset = row.len() - divisor.len();
            let (factor, rem) = row.last()?.div_rem(divisor.last()?);
            if !rem.is_zero() {
                return None;
            }
            quotient[offset] = factor.clone();
            for (v, c) in row[offset..].iter_mut().zip(&divisor) {
                *v -= &factor * c;
            }
            while row.last().is_some_and(Zero::is_zero) {
                row.pop();
            }
        }
        if !row.is_empty() {
            return None;
        }
        *row = quotient;
    }
    Some(law)
}

pub fn infer(p: &Pencil) -> Option<Profile> {
    let generic = normalize(shortest(p)?.law)?;
    let rank = generic.coefficients.len() - 1;
    let d = p.constant.len();
    let rows: Product = transitions(p).into_iter().map(|m| m[0].clone()).collect();
    let mut levels = vec![];
    let mut factors = vec![vec![]; d];
    for k in 1..=rank {
        let mut candidates = vec![];
        for mask in 1usize..1 << d {
            if mask.count_ones() as usize != k || mask & 1 == 0 {
                continue;
            }
            let columns: Vec<_> = (0..d).filter(|j| mask & (1 << j) != 0).collect();
            let selected = rows[..=k]
                .iter()
                .map(|row| columns.iter().map(|&j| row[j].clone()).collect())
                .collect();
            let polys = eliminate(&selected);
            let leading = content(&polys[k]);
            if leading.is_empty() {
                continue;
            }
            factors[k - 1] = common(factors[k - 1].clone(), leading.clone());
            candidates.push(Candidate {
                columns,
                leading,
                polys,
            });
        }
        levels.push(candidates);
    }
    let layers: Vec<_> = factors.iter().map(|g| monic(g)).collect();
    let top = &factors[rank - 1];
    let mut exceptions = vec![];
    for (lo, hi) in isolate(&layers[rank - 1])? {
        let mut k = rank;
        while k > 0 && !present(&factors[k - 1], top, &lo, &hi)? {
            k -= 1;
        }
        let mut chosen = None;
        for c in levels.get(k.checked_sub(1)?)? {
            if present(&c.leading, top, &lo, &hi)? {
                chosen = Some(c);
                break;
            }
        }
        let c = chosen?;
        exceptions.push(Drop {
            lo,
            hi,
            columns: c.columns.clone(),
            law: pack(c.polys.clone())?,
        });
    }
    Some(Profile {
        generic,
        layers,
        exceptions,
    })
}

use super::super::{entry, recover::peel, transport};
use std::collections::HashMap;
use verify::recurrence::Matrix;

fn contains(g: &P, lo: &Q, hi: &Q) -> Option<bool> {
    if lo >= hi || g.degree() == 0 {
        return Some(false);
    }
    Some(Sturm::new(g.coeffs.clone())?.count(lo, hi)? == 1)
}

// Subtract a(n+j) times row j from row j+1, in descending order.
// The remaining k rows are the parent rows scaled by b(n+j).
fn lift(src: usize, p: &Pencil, parent: &Profile) -> Option<Profile> {
    let b = monic(&content(&entry(p, 1, 0)));
    let mut layers = vec![P::one()];
    let mut power = P::one();
    for g in &parent.layers {
        power = power.mul(&b).ok()?;
        layers.push(g.mul(&power).ok()?);
    }
    let generic = normalize(transport(p, &parent.generic)?)?;
    let r = generic.coefficients.len() - 1;
    let parent_top = &parent.layers[r - 2];
    let mut exceptions = vec![];
    for (lo, hi) in isolate(&layers[r - 1])? {
        let (columns, law) = if contains(&b, &lo, &hi)? {
            (
                vec![0],
                pack(vec![entry(p, 0, 0), Poly::from([((0, 0), (-1).into())])])?,
            )
        } else {
            let mut found = None;
            for e in &parent.exceptions {
                if contains(parent_top, (&lo).max(&e.lo), (&hi).min(&e.hi))? {
                    found = Some(e);
                    break;
                }
            }
            let old = found?;
            let mut law = transport(p, &old.law)?;
            let mut columns = vec![0];
            let mut odd = false;
            for &j in &old.columns {
                let i = match j + 1 {
                    1 => src,
                    t if t == src => 1,
                    t => t,
                };
                odd ^= columns.iter().filter(|&&v| v > i).count() % 2 == 1;
                columns.push(i);
            }
            columns.sort_unstable();
            if odd {
                for c in law.coefficients.iter_mut().flatten().flatten() {
                    *c = -&*c;
                }
            }
            (columns, law)
        };
        exceptions.push(Drop {
            lo,
            hi,
            columns,
            law,
        });
    }
    Some(Profile {
        generic,
        layers,
        exceptions,
    })
}

#[derive(Default)]
pub struct Reuse {
    checked: HashMap<(Matrix, Matrix), Profile>,
}

impl Reuse {
    pub fn solve(&mut self, p: &Pencil) -> Option<Profile> {
        if !p.valid() {
            return None;
        }
        let Some((src, ordered, base)) = peel(p) else {
            return infer(p);
        };
        let key = (base.constant.clone(), base.linear.clone());
        if !self.checked.contains_key(&key) {
            let parent = self.solve(&base)?;
            parent.check(&base)?;
            self.checked.insert(key.clone(), parent);
        }
        lift(src, &ordered, self.checked.get(&key)?)
    }
}

/// The first requested link is the outermost. A missing root means
/// a nonzero constant weight. A repeated root cuts the outer link first.
#[derive(serde::Deserialize)]
pub struct Design {
    parent: Pencil,
    proof: Profile,
    links: Vec<Option<[i64; 2]>>,
}

impl Design {
    pub fn construct(self) -> Option<(Pencil, Profile)> {
        let mut p = self.parent;
        let mut w = self.proof;
        if self.links.is_empty() || self.links.len() > 5usize.checked_sub(p.constant.len())? {
            return None;
        }
        for root in self.links.into_iter().rev() {
            w.check(&p)?;
            let (c, e) = match root {
                None => (1, 0),
                Some([a, b]) if a.unsigned_abs() <= 10000 && (1..=10000).contains(&b) => (-a, b),
                _ => return None,
            };
            let prepend = |mut m: Matrix, diagonal, weight| {
                let mut row = vec![[0, 0]; m.len() + 1];
                row[0] = diagonal;
                row[1] = [weight, weight];
                for r in &mut m {
                    r.insert(0, [0, 0]);
                }
                m.insert(0, row);
                m
            };
            p = Pencil {
                constant: prepend(p.constant, [1, 1], c),
                linear: prepend(p.linear, [1, 0], e),
            };
            w = lift(1, &p, &w)?;
        }
        Some((p, w))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coincident_drops() -> crate::Result<()> {
        let mut p = Pencil {
            constant: vec![vec![[0, 0]; 3]; 3],
            linear: vec![vec![[0, 0]; 3]; 3],
        };
        p.linear[0][2] = [0, 1];
        p.linear[2][1] = [1, 0];
        let mut w = Reuse::default().solve(&p).ok_or("missing profile")?;
        w.check(&p).ok_or("bad profile")?;
        assert_eq!(w.layers, infer(&p).ok_or("no direct profile")?.layers);
        assert_eq!(w.layers[2].degree(), 3);
        assert_eq!(w.exceptions.len(), 1);
        assert_eq!(w.exceptions[0].columns, vec![0]);
        w.exceptions.clear();
        assert!(w.check(&p).is_none());
        Ok(())
    }
}
