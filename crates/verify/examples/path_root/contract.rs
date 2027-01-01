//! Check a strict contraction on a rational cube for a polynomial system.
use expr::{Interval as I, Poly};
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

fn point(n: usize) -> I {
    I::point(Q::from_integer(n.into()))
}

fn gradient(f: &Poly, domain: &[I]) -> Option<Vec<I>> {
    let mut row = vec![point(0); domain.len()];
    for (term, c) in f.terms() {
        for (v, power) in term.powers() {
            let mut d = I::point(c * Q::from_integer((*power).into()));
            for (w, k) in term.powers() {
                let x = domain.get(w.parse::<usize>().ok()?)?;
                d = d.mul(
                    &x.pow_i32(i32::try_from(*k).ok()? - i32::from(v == w))
                        .ok()?,
                );
            }
            let p = row.get_mut(v.parse::<usize>().ok()?)?;
            *p = p.add(&d);
        }
    }
    Some(row)
}

// Apply the same invertible row operations to J(box) and F(center).
// Round only the choice of each multiplier. Apply it exactly.
pub(super) fn check(fs: &[Poly], center: &[Q], radius: &Q) -> Option<Vec<I>> {
    let n = fs.len();
    if n == 0 || n != center.len() || radius <= &Q::zero() {
        return None;
    }
    let env: BTreeMap<_, _> = center
        .iter()
        .enumerate()
        .map(|(i, c)| (i.to_string(), c.clone()))
        .collect();
    let domain = center
        .iter()
        .map(|c| I::new(c - radius, c + radius).ok())
        .collect::<Option<Vec<_>>>()?;
    let mut mat = Vec::new();
    for f in fs {
        let mut row = gradient(f, &domain)?;
        row.push(I::point(f.eval_rational(&env)?));
        mat.push(row);
    }
    let scale = Q::from_integer(10_000_000_000_000_i64.into());
    let mid = |x: &I| (x.lo() + x.hi()) / Q::from_integer(2.into());
    let round = |x: Q| I::point((x * &scale).round() / &scale);
    for i in 0..n {
        let p = (i..n).max_by_key(|&j| mat[j][i].abs().lo().clone())?;
        mat.swap(i, p);
        let d = mid(&mat[i][i]);
        if d.is_zero() {
            return None;
        }
        let s = round(d.recip());
        if s.contains_zero() {
            return None;
        }
        for v in &mut mat[i] {
            *v = v.mul(&s);
        }
        let pivot = mat[i].clone();
        for (j, row) in mat.iter_mut().enumerate() {
            if i == j {
                continue;
            }
            let k = round(mid(&row[i]));
            for (a, b) in row.iter_mut().zip(&pivot) {
                *a = a.sub(&k.mul(b));
            }
        }
    }
    let mut enclosure = vec![];
    for (i, row) in mat.iter().enumerate() {
        let mut norm = Q::zero();
        for (j, v) in row[..n].iter().enumerate() {
            norm += v.sub(&point(usize::from(i == j))).abs().hi();
        }
        if norm >= Q::one() || row[n].abs().hi() + &norm * radius >= *radius {
            return None;
        }
        let error = norm * radius;
        let image = I::point(center[i].clone()).sub(&row[n]);
        enclosure.push(I::new(image.lo() - &error, image.hi() + error).ok()?);
    }
    Some(enclosure)
}
