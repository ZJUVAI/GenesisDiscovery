//! Find polynomial multipliers and the normalization of both paths.
//! Search receives no sum weights until the final comparison.
pub mod screen;
pub mod walk;
use num_rational::BigRational as Q;
use verify::dougall::{Goal, Proof};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn basis(x: i64, y: i64) -> [i64; 10] {
    [
        1,
        x,
        y,
        x * x,
        x * y,
        y * y,
        x * x * x,
        x * x * y,
        x * y * y,
        y * y * y,
    ]
}
fn solve(equations: Vec<Vec<Q>>, size: usize) -> Option<Vec<Q>> {
    let space = algebra::rational_nullspace_basis(equations, size + 1)?;
    let [v] = space.as_slice() else {
        return None;
    };
    if v[size] == q(0) {
        return None;
    }
    Some(v[..size].iter().map(|a| a / &v[size]).collect())
}
pub fn infer(quadratic: bool) -> Option<Proof> {
    fit(quadratic, None)
}

fn fit_slow() -> Option<Vec<Q>> {
    let mut slow = Vec::new();

    for z in 1..=5 {
        let a = q(6 * z + 3) / q(2);
        let b = q(2 * z + 3) / q(2);
        for k in 1..=5 {
            let t = q(k + 2 * z + 1);
            let across = q(k + 1) * t.pow(2);

            for m in 0..=3 {
                let alpha = &a + q(m);
                let d = (&alpha + q(k)) * (&b + q(m + k)).pow(2);
                let mut row: Vec<_> = [1, z, m, k]
                    .into_iter()
                    .zip([1, z, m, k + 1])
                    .map(|(p, r)| q(p) + q(r) * &across / &d)
                    .collect();
                row.extend(basis(z, m).map(|e| q(e) * (&alpha + q(2 * k + 1)) / &d));
                row.push(-alpha - q(2 * k));
                slow.push(row);
            }
        }
    }
    solve(slow, 14)
}

fn fit(quadratic: bool, parent: Option<&Proof>) -> Option<Proof> {
    let mut fast = Vec::new();
    for z in 1..=5 {
        let a = q(6 * z + 3) / q(2);
        let b = q(2 * z + 3) / q(2);
        for k in 1..=5 {
            let t = q(k + 2 * z + 1);
            let across = q(k + 1) * t.pow(2);
            if quadratic {
                let alpha = q(4 * z + 3) / q(2);
                let den = q(k + z + 2);
                let c = q(2 * k + 2 * z + 1) / q(2);
                let r = (&alpha + q(k + 1)) * den.pow(2);
                let lead = &alpha + q(k);
                let mut row: Vec<_> = basis(z, k)
                    .into_iter()
                    .zip(basis(z, k + 1))
                    .take(6)
                    .map(|(p, v)| (q(p) + q(v * (k + 1)) * c.pow(2) / &r) / &lead)
                    .collect();
                let factor = q(z + 1) * c.pow(2) * (&alpha + q(2 * k + 2)) / (lead * r);
                row.extend([factor.clone(), q(z) * factor, -(&alpha + q(2 * k))]);
                fast.push(row);
                continue;
            }
            let d = (&a + q(k)) * (&a + q(k + 1));
            let r = (&a + q(k + 2)) * (&b + q(k)).pow(2);
            let mut row: Vec<_> = basis(z, k)
                .into_iter()
                .zip(basis(z, k + 1))
                .map(|(p, v)| (q(p) + q(v) * &across / &r) / &d)
                .collect();
            let factor = t.pow(2) * (t + q(1)).pow(2) * (&a + q(2 * k + 3)) / (d * r);
            row.extend([factor.clone(), q(z) * factor, -(&a + q(2 * k))]);
            fast.push(row);
        }
    }
    let s = if let Some(previous) = parent {
        previous
            .slow
            .iter()
            .chain(&previous.slow_step)
            .cloned()
            .collect()
    } else {
        fit_slow()?
    };
    let size = if quadratic { 6 } else { 10 };
    let f = solve(fast, size + 2)?;
    let p = Proof {
        quadratic,
        slow: s[..4].to_vec().try_into().ok()?,
        slow_step: s[4..].to_vec().try_into().ok()?,
        fast: std::array::from_fn(|i| if i < size { f[i].clone() } else { q(0) }),
        fast_step: f[size..].to_vec().try_into().ok()?,
    };
    p.identity()?;
    Some(p)
}

pub fn reverse(p: &Proof) -> Option<Goal> {
    p.identity()?;
    let value = |n: i64| {
        let poly: Q = basis(n, 0)
            .into_iter()
            .zip(&p.fast)
            .map(|(x, a)| q(x) * a)
            .sum();
        if p.quadratic {
            return poly / q(n + 1);
        }
        let a = q(6 * n + 3) / q(2);
        poly * q(3 * (6 * n + 5)) / (q(64 * (2 * n + 1)) * &a * (a + q(1)))
    };
    let u = (value(1) - value(0)) / q(2);
    let v = value(0) - &u;
    let g = Goal {
        quadratic: p.quadratic,
        weights: [u, v],
        multiple: q(1),
    };
    p.check(&g)?;
    Some(g)
}

/// Retain a first path only after independent replay of the full proof.
#[derive(Default)]
pub struct Search {
    parent: Option<Proof>,
}
impl Search {
    pub fn search(&mut self, g: &Goal) -> Option<Proof> {
        let p = fit(g.quadratic, self.parent.as_ref())?;
        if reverse(&p)?.weights.map(|w| w * &g.multiple) != g.weights {
            return None;
        }
        p.check(g)?;
        if self.parent.is_none() {
            self.parent = Some(p.clone());
        }
        Some(p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn transfer_slow_path() -> crate::Result<()> {
        let parent = infer(false).ok_or("parent")?;
        let mut cache = Search::default();
        let mut first = reverse(&parent).ok_or("parent boundary")?;
        first.weights.swap(0, 1);
        assert!(cache.search(&first).is_none());
        assert!(cache.parent.is_none());
        first.weights.swap(0, 1);
        cache.search(&first).ok_or("parent replay")?;
        let mut p = infer(true).ok_or("quadratic fit")?;
        assert_eq!(p.slow, parent.slow);
        assert_eq!(p.slow_step, parent.slow_step);
        let mut g = reverse(&p).ok_or("quadratic boundary")?;
        assert_eq!(g.weights, [q(3) / q(2), q(1) / q(2)]);
        let reused = cache.search(&g).ok_or("reuse")?;
        assert_eq!(reused.fast, p.fast);
        assert_eq!(reused.fast_step, p.fast_step);
        g.quadratic = false;
        assert!(p.check(&g).is_none());
        p.fast[6] = q(1);
        assert!(p.identity().is_none());
        Ok(())
    }
    #[test]
    fn recover_both_paths() -> crate::Result<()> {
        let p = infer(false).ok_or("no fit")?;
        let mut g = reverse(&p).ok_or("boundary failed")?;
        assert_eq!(g.weights, [q(11) / q(128), q(10) / q(128)]);
        for i in 0..26 {
            let mut w = p.clone();
            *w.slow
                .iter_mut()
                .chain(&mut w.slow_step)
                .chain(&mut w.fast)
                .chain(&mut w.fast_step)
                .nth(i)
                .ok_or("coefficient")? += q(1);
            assert!(w.check(&g).is_none());
        }
        g.multiple = q(0);
        g.weights = [q(0), q(0)];
        assert!(p.check(&g).is_none());
        Ok(())
    }
}
