//! Symbolic replay of bivariate laws for finite mathematical operations.
//! The samples used in discovery have no role in acceptance.
use expr::{Poly as P, PolyLimits};
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::Deserialize;

const CAP: PolyLimits = PolyLimits {
    max_degree: 12,
    max_monomials: 91,
};
type Form = Vec<i32>;
type Point = [Form; 2];
#[derive(Deserialize)]
pub enum Goal {
    Area(Vec<Point>),
    Sets(Vec<Form>, Vec<[usize; 2]>),
    Path(usize, Vec<(usize, usize, Form)>),
    Operators(usize, usize, Vec<(bool, Form)>),
    Rotations(usize, Vec<Form>),
    Jobs(Vec<Point>),
    Distance(Vec<Form>, Vec<Vec<i32>>),
    Signs(usize, Vec<Form>),
    Maximum([i32; 2], Vec<Form>),
    Determinant(Vec<Vec<Form>>),
}

fn q(i: i64) -> Q {
    Q::from_integer(i.into())
}
fn add(a: &P, b: &P) -> Option<P> {
    a.add(b, CAP).ok()
}
fn sub(a: &P, b: &P) -> Option<P> {
    a.sub(b, CAP).ok()
}
fn mul(a: &P, b: &P) -> Option<P> {
    a.mul(b, CAP).ok()
}
fn nonnegative(a: &P) -> bool {
    a.terms().values().all(|x| !x.is_negative())
}
fn positive(a: &P) -> bool {
    !a.is_zero() && nonnegative(a)
}

fn poly(v: &[Q]) -> Option<P> {
    if v.is_empty()
        || v.len() > 21
        || v.iter()
            .any(|c| c.numer().bits().max(c.denom().bits()) > 512)
    {
        return None;
    }
    let mut p = P::zero();
    for ((i, j), c) in (0..=5)
        .flat_map(|d| (0..=d).map(move |i| (i, d - i)))
        .zip(v)
    {
        if !c.is_zero() {
            let m = mul(
                &P::var("p").pow(i, CAP).ok()?,
                &P::var("q").pow(j, CAP).ok()?,
            )?;
            p = add(&p, &m.scale(c))?;
        }
    }
    Some(p)
}
fn form(v: &Form) -> Option<P> {
    if v.len() > 21 {
        return None;
    }
    poly(&v.iter().map(|&x| q(x.into())).collect::<Vec<_>>())
}
fn points(v: &[Point]) -> Option<Vec<[P; 2]>> {
    v.iter().map(|[x, y]| Some([form(x)?, form(y)?])).collect()
}
fn forms(v: &[Form]) -> Option<Vec<P>> {
    v.iter().map(form).collect()
}

fn area(v: &[Point]) -> Option<P> {
    if !(3..=16).contains(&v.len()) {
        return None;
    }
    let points = points(v)?;
    let [x, y] = &points[0];
    let mut total = P::zero();
    for ab in points[1..].windows(2) {
        let [a, b] = &ab[0];
        let [c, d] = &ab[1];
        let left = mul(&sub(a, x)?, &sub(d, y)?)?;
        let right = mul(&sub(b, y)?, &sub(c, x)?)?;
        total = add(&total, &sub(&left, &right)?)?;
    }
    Some(total)
}

fn sets(v: &[Form], edges: &[[usize; 2]]) -> Option<P> {
    if !(1..=10).contains(&v.len()) || edges.len() > 45 {
        return None;
    }
    let mut adjacent = vec![0usize; v.len()];
    for &[i, j] in edges {
        if i >= v.len() || j >= v.len() || i == j {
            return None;
        }
        adjacent[i] |= 1 << j;
        adjacent[j] |= 1 << i;
    }
    fn split(mask: usize, adj: &[usize], w: &[P]) -> Option<P> {
        if mask == 0 {
            return Some(P::one());
        }
        let i = mask.trailing_zeros() as usize;
        let rest = mask & (mask - 1);
        add(
            &split(rest, adj, w)?,
            &mul(&w[i], &split(rest & !adj[i], adj, w)?)?,
        )
    }
    split((1 << v.len()) - 1, &adjacent, &forms(v)?)
}

fn paths(n: usize, edges: &[(usize, usize, Form)]) -> Option<Vec<P>> {
    if !(2..=9).contains(&n) || edges.len() > 36 {
        return None;
    }
    let mut costs = vec![vec![]; n];
    costs[0].push(P::zero());
    let mut seen = std::collections::BTreeSet::new();
    for i in 0..n {
        for (a, b, c) in edges {
            if *a >= *b || *b >= n {
                return None;
            }
            if *a == i {
                if !seen.insert((i, b)) {
                    return None;
                }
                let w = form(c)?;
                let (prefix, suffix) = costs.split_at_mut(*b);
                for x in &prefix[i] {
                    suffix[0].push(add(x, &w)?);
                }
            }
        }
    }
    costs.pop()
}

// Write the product as a sum of c_ij X^i D^j, with D X = X D + 1.
fn operators(start: usize, end: usize, ops: &[(bool, Form)]) -> Option<P> {
    if start > 10 || end > 16 || ops.len() > 6 {
        return None;
    }
    let mut terms = std::collections::BTreeMap::from([((0usize, 0usize), P::one())]);
    for (diff, w) in ops {
        let w = form(w)?;
        let mut next = std::collections::BTreeMap::new();
        for ((i, j), c) in terms {
            let mut put = |key, item: &P| -> Option<()> {
                let v = next.entry(key).or_insert_with(P::zero);
                *v = add(v, item)?;
                Some(())
            };
            put((i, j), &mul(&c, &w)?)?;
            if *diff {
                put((i, j + 1), &c)?;
                if i > 0 {
                    put((i - 1, j), &c.scale(&q(i as i64)))?;
                }
            } else {
                put((i + 1, j), &c)?;
            }
        }
        terms = next;
    }
    let mut total = P::zero();
    for ((i, j), c) in terms {
        if j <= start && start - j + i == end {
            let factor = (0..j).map(|k| (start - k) as i64).product();
            total = add(&total, &c.scale(&q(factor)))?;
        }
    }
    Some(total)
}

fn rotations(n: usize, colors: &[Form]) -> Option<P> {
    if !(1..=6).contains(&n) || !(1..=6).contains(&colors.len()) {
        return None;
    }
    let mut total = P::zero();
    for r in 0..n {
        let mut step = 1;
        while !(r * step).is_multiple_of(n) {
            step += 1;
        }
        let mut sum = P::zero();
        for c in colors {
            sum = add(&sum, &form(c)?.pow(step as u32, CAP).ok()?)?;
        }
        total = add(&total, &sum.pow((n / step) as u32, CAP).ok()?)?;
    }
    Some(total.scale(&(q(1) / q(n as i64))))
}

// A job with smaller duration/weight can be moved left by adjacent
// exchanges. Check every required comparison over the full domain.
fn jobs(v: &[Point]) -> Option<P> {
    if !(1..=12).contains(&v.len()) {
        return None;
    }
    let mut jobs = points(v)?;
    let mut elapsed = P::zero();
    let mut cost = P::zero();
    while !jobs.is_empty() {
        let mut best = None;
        for (i, [t, w]) in jobs.iter().enumerate() {
            if !positive(t) || !positive(w) {
                return None;
            }
            let mut first = true;
            for [s, v] in &jobs {
                first &= nonnegative(&sub(&mul(s, w)?, &mul(t, v)?)?);
            }
            if first {
                best = Some(i);
                break;
            }
        }
        let [t, w] = jobs.remove(best?);
        elapsed = add(&elapsed, &t)?;
        cost = add(&cost, &mul(&elapsed, &w)?)?;
    }
    Some(cost)
}

fn distance(point: &[Form], basis: &[Vec<i32>]) -> Option<P> {
    let n = point.len();
    if !(2..=8).contains(&n) || basis.len() >= n {
        return None;
    }
    let mut orthogonal = Vec::<(Vec<Q>, Q)>::new();
    let dot = |x: &[Q], y: &[Q]| x.iter().zip(y).map(|(a, b)| a * b).sum::<Q>();
    for b in basis {
        if b.len() != n {
            return None;
        }
        let mut v: Vec<_> = b.iter().map(|&a| q(a.into())).collect();
        for (u, norm) in &orthogonal {
            let c = dot(&v, u) / norm;
            for (a, x) in v.iter_mut().zip(u) {
                *a -= &c * x;
            }
        }
        let norm = dot(&v, &v);
        if norm.is_zero() {
            return None;
        }
        orthogonal.push((v, norm));
    }
    let mut residual = forms(point)?;
    for (u, norm) in &orthogonal {
        let mut proj = P::zero();
        for (a, x) in residual.iter().zip(u) {
            proj = add(&proj, &a.scale(x))?;
        }
        for (a, x) in residual.iter_mut().zip(u) {
            *a = sub(a, &proj.scale(&(x / norm)))?;
        }
    }
    let mut total = P::zero();
    for a in residual {
        total = add(&total, &mul(&a, &a)?)?;
    }
    Some(total)
}

fn signs(k: usize, weights: &[Form]) -> Option<P> {
    if k > 5 || weights.is_empty() || weights.len() > 8 {
        return None;
    }
    let w = forms(weights)?;
    let n = 1usize << w.len();
    let mut total = P::zero();
    for mask in 0..n {
        let mut sum = P::zero();
        for (i, t) in w.iter().enumerate() {
            sum = if mask & (1 << i) == 0 {
                add(&sum, t)?
            } else {
                sub(&sum, t)?
            };
        }
        total = add(&total, &sum.pow(k as u32, CAP).ok()?)?;
    }
    Some(total.scale(&(q(1) / q(n as i64))))
}

// At the supplied rational point r in [0,1] the gap vanishes.
// Divide twice by t-r and require a nonnegative quotient for t>=0.
fn maximum([a, b]: [i32; 2], coeff: &[Form]) -> Option<P> {
    if b <= 0 || a < 0 || a > b || !(3..=9).contains(&coeff.len()) {
        return None;
    }
    let r = q(a.into()) / q(b.into());
    let mut v = forms(coeff)?;
    let mut value = P::zero();
    for c in v.iter().rev() {
        value = add(&value.scale(&r), c)?;
    }
    for c in &mut v {
        *c = c.neg();
    }
    v[0] = add(&v[0], &value)?;
    for _ in 0..2 {
        for j in (1..v.len()).rev() {
            v[j - 1] = add(&v[j - 1], &v[j].scale(&r))?;
        }
        if !v.remove(0).is_zero() {
            return None;
        }
    }
    v.iter().all(nonnegative).then_some(value)
}

fn determinant(v: &[Vec<Form>]) -> Option<P> {
    if !(1..=5).contains(&v.len()) || v.iter().any(|r| r.len() != v.len()) {
        return None;
    }
    fn expand(rows: &[Vec<P>], cols: usize) -> Option<P> {
        if rows.is_empty() {
            return Some(P::one());
        }
        let mut out = P::zero();
        let mut plus = true;
        for (j, c) in rows[0].iter().enumerate() {
            if cols & (1 << j) != 0 {
                let term = mul(c, &expand(&rows[1..], cols ^ (1 << j))?)?;
                out = if plus {
                    add(&out, &term)?
                } else {
                    sub(&out, &term)?
                };
                plus = !plus;
            }
        }
        Some(out)
    }
    let m = v.iter().map(|r| forms(r)).collect::<Option<Vec<_>>>()?;
    expand(&m, (1 << v.len()) - 1)
}

pub struct Check(Vec<P>);
impl Goal {
    pub fn prepare(&self) -> Option<Check> {
        let x = match self {
            Self::Area(v) => area(v)?,
            Self::Sets(v, e) => sets(v, e)?,
            Self::Path(n, e) => return Some(Check(paths(*n, e)?)),
            Self::Operators(i, j, v) => operators(*i, *j, v)?,
            Self::Rotations(n, v) => rotations(*n, v)?,
            Self::Jobs(v) => jobs(v)?,
            Self::Distance(v, b) => distance(v, b)?,
            Self::Signs(k, v) => signs(*k, v)?,
            Self::Maximum(r, v) => maximum(*r, v)?,
            Self::Determinant(v) => determinant(v)?,
        };
        Some(Check(vec![x]))
    }
}
impl Check {
    pub fn accepts(&self, answer: &[Q]) -> bool {
        let Some(p) = poly(answer) else {
            return false;
        };
        self.0.contains(&p)
            && self
                .0
                .iter()
                .all(|x| sub(x, &p).is_some_and(|v| nonnegative(&v)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn symbolic_replay() -> Result<(), String> {
        use Goal::*;
        let c = |x| vec![x];
        let cases = [
            (Area(vec![[c(0), c(0)], [c(2), c(0)], [c(0), c(3)]]), 6),
            (Sets(vec![c(3), c(4)], vec![[0, 1]]), 8),
            (Path(3, vec![(0, 1, c(2)), (1, 2, c(3)), (0, 2, c(6))]), 5),
            (Operators(2, 2, vec![(false, c(0)), (true, c(0))]), 3),
            (Rotations(3, vec![c(1), c(1)]), 4),
            (Jobs(vec![[c(3), c(1)], [c(1), c(2)]]), 6),
            (Distance(vec![c(1), c(3)], vec![vec![1, 1]]), 2),
            (Signs(4, vec![c(1), c(2)]), 41),
            (Maximum([1, 2], vec![c(0), c(4), c(-4)]), 1),
            (Determinant(vec![vec![c(1), c(2)], vec![c(3), c(4)]]), -2),
        ];
        for (i, (g, n)) in cases.into_iter().enumerate() {
            let check = g.prepare().ok_or_else(|| format!("invalid input {i}"))?;
            assert!(check.accepts(&[q(n)]), "failed {i}");
            assert!(!check.accepts(&[q(n + 1)]));
            assert!(!check.accepts(&[q(n), q(-1), q(1)]));
        }
        assert!(Maximum([1, 2], vec![c(0), c(-4), c(4)]).prepare().is_none());
        assert!(
            Distance(vec![c(1), c(1)], vec![vec![0, 0]])
                .prepare()
                .is_none()
        );
        assert!(Path(2, vec![(0, 0, c(1))]).prepare().is_none());
        assert!(Sets(vec![c(1)], vec![[0, 1]]).prepare().is_none());
        Ok(())
    }
}
