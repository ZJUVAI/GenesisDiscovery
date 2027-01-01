//! Infer which input coefficients may vary freely while keeping the
//! predicted output terms. A bit corresponds to one input coefficient.
use super::{Law, Pencil, transfer};
use expr::{Poly as P, PolyLimits};
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Serialize)]
pub struct Patterns {
    pub terms: Vec<usize>,
    pub forbidden: Vec<u16>,
    pub count: usize,
    pub maximal: Vec<u16>,
}

// Each of four matrix entries is a + b*n + c*x + d*n*x.
// Keep all sixteen scalar coefficients independent during expansion.
fn entry(i: usize, step: i64) -> Option<P> {
    let lim = PolyLimits::default();
    let n = P::var("n").add(&P::from_i64(step), lim).ok()?;
    let x = P::var("x");
    let mut p = P::zero();
    for (j, term) in [P::one(), n.clone(), x.clone(), n.mul(&x, lim).ok()?]
        .into_iter()
        .enumerate()
    {
        let v = P::var(format!("v{}", 4 * i + j)).mul(&term, lim).ok()?;
        p = p.add(&v, lim).ok()?;
    }
    Some(p)
}

fn minors() -> Option<Vec<P>> {
    let lim = PolyLimits::default();
    let mut state = [[P::one(), P::zero()], [P::zero(), P::one()]];
    let mut rows = vec![state[0].clone()];
    for step in 0..2 {
        let prev = state.clone();
        for (i, row) in state.iter_mut().enumerate() {
            for (j, v) in row.iter_mut().enumerate() {
                *v = P::zero();
                for (k, source) in prev.iter().enumerate() {
                    *v = v
                        .add(&entry(2 * i + k, step)?.mul(&source[j], lim).ok()?, lim)
                        .ok()?;
                }
            }
        }
        rows.push(state[0].clone());
    }
    let mut result = vec![];
    for k in 0..3 {
        let [a, b] = &rows[(k + 1) % 3];
        let [c, d] = &rows[(k + 2) % 3];
        result.push(a.mul(d, lim).ok()?.sub(&b.mul(c, lim).ok()?, lim).ok()?);
    }
    Some(result)
}

pub fn infer(parents: &[(Pencil, Law)]) -> Option<Patterns> {
    let terms = transfer(parents, &[], 0, false)?.terms;
    let mut all = BTreeSet::new();
    for p in minors()? {
        for monomial in p.terms().keys() {
            let mut id = 0;
            let mut mask = 0u16;
            for (name, &degree) in monomial.powers() {
                match name.as_str() {
                    "n" => id += 4 * degree as usize,
                    "x" => id += degree as usize,
                    _ => mask |= 1u16.checked_shl(name.strip_prefix('v')?.parse().ok()?)?,
                }
            }
            if !terms.contains(&id) {
                all.insert(mask);
            }
        }
    }
    // If a smaller forbidden set is present, any superset is redundant.
    let forbidden: Vec<_> = all
        .iter()
        .copied()
        .filter(|&m| !all.iter().any(|&s| s != m && m & s == s))
        .collect();
    let allowed = |m: u16| m & 0xf0 != 0 && !forbidden.iter().any(|&s| m & s == s);
    let mut count = 0;
    let mut maximal = vec![];
    for m in 0..=u16::MAX {
        if allowed(m) {
            count += 1;
            if (0..16).all(|j| m & (1 << j) != 0 || !allowed(m | (1 << j))) {
                maximal.push(m);
            }
        }
    }
    Some(Patterns {
        terms,
        forbidden,
        count,
        maximal,
    })
}

// Specialize the symbolic minors by removing inactive input coefficients.
// Keep n, x and every active coefficient as free real variables.
pub fn families(parents: &[(Pencil, Law)]) -> Option<Vec<(u16, Vec<expr::Expr>)>> {
    let patterns = infer(parents)?;
    let laws = minors()?;
    let mut out = vec![];
    for mask in patterns.maximal.into_iter().chain(patterns.forbidden) {
        let mut terms = vec![];
        for law in &laws {
            let mut active = std::collections::BTreeMap::new();
            for (m, c) in law.terms() {
                let mut keep = true;
                for name in m.powers().keys() {
                    if let Some(index) = name.strip_prefix('v') {
                        keep &= mask & 1u16.checked_shl(index.parse().ok()?)? != 0;
                    }
                }
                if keep {
                    active.insert(m.clone(), c.clone());
                }
            }
            terms.push(P::from_terms(active).to_expr());
        }
        out.push((mask, terms));
    }
    Some(out)
}

// The unrestricted expansion supplies a control with no learned support.
pub fn unrestricted() -> Option<Vec<expr::Expr>> {
    Some(minors()?.iter().map(P::to_expr).collect())
}
