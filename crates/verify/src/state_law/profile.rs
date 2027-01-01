//! Rank of observation prefixes at all real parameter values.
//! At fixed integer times, build univariate determinants directly.
//! Their common roots are exactly the parameters where rank falls.
use super::{Law, Pencil};
use crate::UniPoly as P;
use expr::Sturm;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Drop {
    pub lo: Q,
    pub hi: Q,
    pub columns: Vec<usize>,
    pub law: Law,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Profile {
    pub generic: Law,
    pub layers: Vec<P>,
    pub exceptions: Vec<Drop>,
}

fn bounded(v: &Q) -> bool {
    v.numer().bits() <= 4096 && v.denom().bits() <= 4096
}

fn gcd(mut a: P, mut b: P) -> Option<P> {
    while !b.is_zero() {
        let lead = b.coeffs.last()?;
        while !a.is_zero() && a.degree() >= b.degree() {
            let at = a.degree() - b.degree();
            let scale = a.coeffs.last()? / lead;
            for (v, w) in a.coeffs[at..].iter_mut().zip(&b.coeffs) {
                *v -= &scale * w;
                if !bounded(v) {
                    return None;
                }
            }
            while a.coeffs.last().is_some_and(Zero::is_zero) {
                a.coeffs.pop();
            }
        }
        std::mem::swap(&mut a, &mut b);
    }
    if a.is_zero() {
        return Some(a);
    }
    Some(a.scale(&(Q::one() / a.coeffs.last()?)))
}

fn zeros(p: &P, lo: &Q, hi: &Q) -> Option<bool> {
    if p.is_zero() {
        return Some(true);
    }
    if p.degree() == 0 {
        return Some(false);
    }
    Some(Sturm::new(p.coeffs.clone())?.count(lo, hi)? == 1)
}

// First r rows. Column i is the output from initial basis vector i.
fn rows(p: &Pencil, n: usize, r: usize) -> Option<Vec<Vec<P>>> {
    let d = p.constant.len();
    let mut result = vec![vec![P::zero(); d]; r];
    for i in 0..d {
        let mut v = vec![P::zero(); d];
        v[i] = P::one();
        for (j, row) in result.iter_mut().enumerate() {
            row[i] = v[0].clone();
            if j + 1 == r {
                break;
            }
            let mut next = vec![P::zero(); d];
            for (h, w) in next.iter_mut().enumerate() {
                for (l, u) in v.iter().enumerate() {
                    let [a, b] = p.constant[h][l];
                    let [c, e] = p.linear[h][l];
                    let t = (n + j) as i64;
                    *w = w.add(&P::from_i64(&[a + b * t, c + e * t]).mul(u).ok()?);
                }
            }
            v = next;
        }
    }
    Some(result)
}

// Expand along the next row. The map from a column subset to its
// determinant uses the first popcount(subset) rows.
fn determinants(rows: &[Vec<P>], d: usize) -> Option<Vec<P>> {
    let mut out = vec![P::zero(); 1 << d];
    out[0] = P::one();
    for (j, row) in rows.iter().enumerate() {
        for m in 1usize..1 << d {
            if m.count_ones() as usize != j + 1 || m & 1 == 0 {
                continue;
            }
            let mut det = P::zero();
            for (i, v) in row.iter().enumerate() {
                if m & (1 << i) == 0 || v.is_zero() {
                    continue;
                }
                let term = out[m ^ (1 << i)].mul(v).ok()?;
                det = if (m >> (i + 1)).count_ones() % 2 == 0 {
                    det.add(&term)
                } else {
                    det.sub(&term)
                };
            }
            out[m] = det;
        }
    }
    Some(out)
}

fn layers(p: &Pencil) -> Option<Vec<P>> {
    let d = p.constant.len();
    let mut layers = vec![P::zero(); d];
    for n in 0..=d * (d - 1) / 2 {
        let observations = rows(p, n, d)?;
        let dets = determinants(&observations, d)?;
        for (mask, det) in dets.into_iter().enumerate().skip(1) {
            let k = mask.count_ones() as usize;
            let g = &mut layers[k - 1];
            if n <= k * (k - 1) / 2 && !det.is_zero() && *g != P::one() {
                *g = gcd(g.clone(), det)?;
            }
        }
    }
    Some(layers)
}

fn eval_n(a: &[Vec<num_bigint::BigInt>], n: usize) -> P {
    let t = Q::from_integer(n.into());
    a.iter().rev().fold(P::zero(), |v, row| {
        v.scale(&t).add(&P::from_coeffs(
            row.iter().cloned().map(Q::from_integer).collect(),
        ))
    })
}

impl Drop {
    fn check(&self, p: &Pencil, top: &P, k: usize) -> Option<()> {
        let d = p.constant.len();
        let w = &self.law;
        if self.columns.len() != k
            || self.columns.windows(2).any(|c| c[0] >= c[1])
            || self.columns.iter().any(|&i| i >= d)
            || self.columns.first() != Some(&0)
            || w.coefficients.last()?.len() > 1 + k * (k - 1) / 2
            || w.coefficients.len() != k + 1
            || w.degree(p)? > k * (k + 1) / 2
            || w.coefficients.iter().any(|a| a.len() > 1 + k * (k + 1) / 2)
        {
            return None;
        }
        let mask = self.columns.iter().fold(0usize, |m, &i| m | (1 << i));
        let mut leading = P::zero();
        let mut residual = top.clone();
        // At this root the law must vanish on every initial basis vector.
        // The residual has degree at most k(k+1)/2 + k in each variable.
        for n in 0..=k * (k + 1) / 2 + k {
            let obs = rows(p, n, k + 1)?;
            let c: Vec<_> = w.coefficients.iter().map(|a| eval_n(a, n)).collect();
            if n <= k * (k - 1) / 2 {
                let dets = determinants(&obs[..k], d)?;
                let signed = if k.is_multiple_of(2) {
                    dets[mask].clone()
                } else {
                    dets[mask].neg()
                };
                if signed != c[k] {
                    return None;
                }
                leading = gcd(leading, signed)?;
            }
            for i in 0..d {
                let mut sum = P::zero();
                for (a, row) in c.iter().zip(&obs) {
                    sum = sum.add(&a.mul(&row[i]).ok()?);
                }
                residual = gcd(residual, sum)?;
                if residual.degree() == 0 {
                    return None;
                }
            }
        }
        if zeros(&gcd(top.clone(), leading)?, &self.lo, &self.hi)?
            || !zeros(&residual, &self.lo, &self.hi)?
        {
            return None;
        }
        Some(())
    }
}

impl Profile {
    pub fn check(&self, p: &Pencil) -> Option<()> {
        self.generic.check(p)?;
        // Outside the drop set the first k rows are independent.
        // If the leading term vanished, every term would have to vanish.
        // A common parameter root would contradict this unit gcd.
        let mut content = P::zero();
        for r in self.generic.coefficients.iter().flatten() {
            let term = P::from_coeffs(r.iter().cloned().map(Q::from_integer).collect());
            content = gcd(content, term)?;
            if content == P::one() {
                break;
            }
        }
        if content != P::one() {
            return None;
        }
        let order = self.generic.coefficients.len() - 1;
        if self.layers.len() != p.constant.len()
            || self.exceptions.len() > 10
            || self
                .layers
                .iter()
                .any(|v| v.coeffs.len() > 11 || !v.coeffs.iter().all(bounded))
            || self.layers != layers(p)?
            || self.layers.iter().rposition(|v| !v.is_zero())? + 1 != order
        {
            return None;
        }
        let top = &self.layers[order - 1];
        if top.degree() == 0 {
            return self.exceptions.is_empty().then_some(());
        }
        let chain = Sturm::new(top.coeffs.clone())?;
        if chain.total()? != self.exceptions.len()
            || self.exceptions.windows(2).any(|a| a[0].hi > a[1].lo)
        {
            return None;
        }
        for drop in &self.exceptions {
            if !bounded(&drop.lo) || !bounded(&drop.hi) || chain.count(&drop.lo, &drop.hi)? != 1 {
                return None;
            }
            let mut k = 0;
            for g in &self.layers[..order] {
                if zeros(g, &drop.lo, &drop.hi)? {
                    break;
                }
                k += 1;
            }
            if k == 0 || k >= order {
                return None;
            }
            drop.check(p, top, k)?;
        }
        Some(())
    }
}
