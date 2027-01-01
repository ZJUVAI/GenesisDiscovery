//! Select the direction from the limiting ratio. Recover the two
//! unknown polynomials without using the first term or finite ratios.
use super::{Q, basis, fit_slow, q, solve};
use num_traits::Zero;
use verify::dougall::walk::{Certificate, Goal, Linear, Proof, Request};

fn rate([s, b, c, d]: [u8; 4]) -> Q {
    let a = i64::from(s);
    let [i, j, l] = [b, c, d].map(i64::from);
    let mut r = q(if (a + i + j + l) % 2 == 0 { 1 } else { -1 });
    for v in [i, j, l, a - i - j, a - j - l, a - i - l] {
        if v != 0 {
            r *= q(v).pow(v as i32);
        }
    }
    for v in [a - i, a - j, a - l] {
        r /= q(v).pow(v as i32);
    }
    r
}

fn fit(log: bool, slopes: [u8; 4], slow: &[Q], linear: bool) -> Option<Proof> {
    let [s, b, c, d] = slopes;
    let width = 3 * s - b - c - d;
    let mut order = 2 * width - 3 * s;
    if linear {
        if width != 5 || order != 1 {
            return None;
        }
        order += 1;
    }
    let count = usize::from(width * (width - 1) / 2);
    let mut grid = Vec::new();
    for n in 1..=5 {
        let a = q(3) / q(2) + q(i64::from(s) * n);
        for k in 1..=5 {
            let mut shift = q(1);
            let mut here = q(1);
            let mut next = q(1);
            for (i, t) in [b, c, d].into_iter().enumerate() {
                let x = if log && i > 0 { q(1) / q(2) } else { q(1) } + q(i64::from(t) * n);
                let y = &a + q(1) - &x;
                next *= (&x + q(k)) / (&y + q(k));
                for j in 0..s - t {
                    let v = &y + q(k + i64::from(j));
                    shift /= &v;
                    if j + 1 < s - t {
                        here /= &v;
                        next /= v + q(1);
                    }
                }
                for j in 0..t {
                    shift *= &x + q(k + i64::from(j));
                }
            }
            let mut row: Vec<_> = basis(n, k)
                .into_iter()
                .zip(basis(n, k + 1))
                .take(count)
                .map(|(p, r)| q(p) * &here + q(r) * &next)
                .collect();
            let z = shift * (&a + q(2 * k + i64::from(s)));
            row.extend((0..=order).map(|i| &z * q(n).pow(i.into())));
            if linear {
                for i in 0..4 {
                    row.push(q(n.pow(4 - i)) * (q(k.pow(i)) * &here + q((k + 1).pow(i)) * &next));
                }
                row.push(-q(n) * (&a + q(2 * k)));
            }
            row.push(-(&a + q(2 * k)));
            grid.push(row);
        }
    }
    let end = count + usize::from(order) + 1;
    let v = solve(grid, end + if linear { 5 } else { 0 })?;
    Some(Proof {
        slopes,
        slow: slow[..4].to_vec().try_into().ok()?,
        slow_step: slow[4..].to_vec().try_into().ok()?,
        fast: std::array::from_fn(|i| if i < count { v[i].clone() } else { q(0) }),
        scale: std::array::from_fn(|i| v[..end].get(i + count).cloned().unwrap_or_else(Q::zero)),
        linear: linear.then(|| Linear {
            slope: v[end + 4].clone(),
            top: std::array::from_fn(|i| v[end + i].clone()),
        }),
    })
}

fn candidates(log: bool) -> Vec<[u8; 4]> {
    let mut list = Vec::new();
    for s in 1..=3 {
        for b in 0..s {
            for c in 0..s {
                for d in c..s {
                    if !log && b > c {
                        continue;
                    }
                    let width = 3 * s - b - c - d;
                    let slopes = [s, b, c, d];
                    if width <= 5 && 2 * width >= 3 * s && 2 * width - 3 * s <= 4 {
                        list.push(slopes);
                    }
                }
            }
        }
    }
    list
}

pub fn directions(log: bool, target: &Q) -> Vec<[u8; 4]> {
    candidates(log)
        .into_iter()
        .filter(|&v| rate(v) == *target)
        .collect()
}

// Form r(n) H(n+1,0)/H(n,0) and shift the index to j=n+1.
fn propose(log: bool, proof: &Proof) -> Option<Goal> {
    use verify::UniPoly as P;
    let mut coeffs = [0, 1, 3, 6].map(|i| proof.fast[i].clone()).to_vec();
    let mut divisor = P::one();
    if let Some(l) = &proof.linear {
        coeffs.push(l.top[0].clone());
        divisor = P::from_coeffs(vec![q(1), l.slope.clone()]);
    }
    let h = P::from_coeffs(coeffs);
    let mut e = P::one();
    let mut u = P::from_coeffs(proof.scale.to_vec());
    let mut v = P::one();
    let s = proof.slopes[0];
    for (i, &t) in proof.slopes[1..].iter().enumerate() {
        let x = if log && i > 0 { q(1) / q(2) } else { q(1) };
        let y = q(5) / q(2) - &x;
        let d = s - t;
        for j in 0..t {
            u = u
                .mul(&P::from_coeffs(vec![&x + q(j.into()), q(t.into())]))
                .ok()?;
        }
        for j in 0..d {
            let factor = P::from_coeffs(vec![&y + q(j.into()), q(d.into())]);
            v = v.mul(&factor).ok()?;
            if j + 1 < d {
                e = e.mul(&factor).ok()?;
            }
        }
    }
    let initial = h.eval_i64(0) / e.eval_i64(0) / q(if log { 2 } else { 1 });
    let num = u.mul(&e).ok()?.shift(-1).ok()?.mul(&h).ok()?;
    let den = v
        .mul(&h)
        .ok()?
        .shift(-1)
        .ok()?
        .mul(&e)
        .ok()?
        .mul(&divisor)
        .ok()?;
    let g = Goal {
        log,
        initial,
        ratio: [num, den],
    };
    proof.check(&g)?;
    Some(g)
}

#[derive(serde::Serialize)]
pub struct Trial {
    pub log: bool,
    pub slopes: [u8; 4],
    pub result: Option<(Goal, Proof, Option<verify::series_product::Decomposition>)>,
}

pub fn generate(extend: bool, allow_unit: bool) -> Option<Vec<Trial>> {
    use crate::generalize::series_product::{Method, infer};
    let slow = fit_slow()?;
    let mut trials = Vec::new();
    for log in [false, true] {
        for slopes in candidates(log) {
            let result = fit(log, slopes, &slow, false)
                .or_else(|| {
                    if extend {
                        fit(log, slopes, &slow, true)
                    } else {
                        None
                    }
                })
                .and_then(|w| {
                    if !allow_unit && matches!(rate(slopes),r if r==q(-1) || r==q(1)) {
                        return None;
                    }
                    let g = propose(log, &w)?;
                    let product = infer(&g.ratio, Method::Cancel);
                    Some((g, w, product))
                });
            trials.push(Trial {
                log,
                slopes,
                result,
            });
        }
    }
    Some(trials)
}

#[derive(Default)]
pub struct Search {
    old: super::Search,
    slow: Option<Vec<Q>>,
}
impl Search {
    fn solve(&mut self, g: &Goal) -> Option<Proof> {
        let [p, r] = &g.ratio;
        if p.degree() != r.degree() || r.coeffs.last()?.is_zero() {
            return None;
        }
        let target = p.coeffs.last()? / r.coeffs.last()?;
        let slopes = directions(g.log, &target);
        if slopes.is_empty() {
            return None;
        }
        let slow = if let Some(v) = &self.slow {
            v.clone()
        } else if let Some(p) = &self.old.parent {
            p.slow.iter().chain(&p.slow_step).cloned().collect()
        } else {
            fit_slow()?
        };
        for dir in slopes {
            if let Some(w) = fit(g.log, dir, &slow, false).or_else(|| fit(g.log, dir, &slow, true))
                && w.check(g).is_some()
            {
                self.slow = Some(slow);
                return Some(w);
            }
        }
        None
    }

    pub fn search(&mut self, g: &Request) -> Option<Certificate> {
        match g {
            Request::Direct(d) => Some(Certificate::Direct(Box::new(self.old.search(d)?))),
            Request::Ratio(r) => Some(Certificate::Ratio(Box::new(self.solve(r)?))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verify::UniPoly as P;
    #[test]
    fn unit_limit() -> crate::Result<()> {
        let slow = fit_slow().ok_or("missing slow path")?;
        for log in [false, true] {
            for slopes in [[1, 0, 0, 0], [2, 1, 1, 1]] {
                let proof = fit(log, slopes, &slow, false).ok_or("missing fit")?;
                let g = propose(log, &proof).ok_or("no convergence proof")?;
                let mut bad = proof.clone();
                bad.scale = bad.scale.map(|c| c * q(2));
                assert!(bad.check(&g).is_none());
                let mut search = Search::default();
                search.solve(&g).ok_or("missing forward proof")?;
            }
        }
        Ok(())
    }

    #[test]
    fn rational_multiplier() -> crate::Result<()> {
        let slow = fit_slow().ok_or("missing start")?;
        let dir = [3, 0, 2, 2];
        assert!(fit(true, dir, &slow, false).is_none());
        let proof = fit(true, dir, &slow, true).ok_or("missing linear fit")?;
        let goal = propose(true, &proof).ok_or("invalid boundary")?;
        assert_eq!(goal.initial, q(11) / q(15));
        use crate::generalize::series_product::{Method, infer};
        let product = infer(&goal.ratio, Method::Cancel).ok_or("product missed")?;
        assert_eq!(product.powers, [-2, 0, 2, -1]);
        let mut search = Search::default();
        search.solve(&goal).ok_or("forward search failed")?;
        for slope in [q(-1), q(-1) / q(12), q(0), q(2)] {
            let mut bad = proof.clone();
            bad.linear.as_mut().ok_or("no factor")?.slope = slope;
            assert!(bad.check(&goal).is_none());
        }
        for j in [1, 2, 30] {
            let mut bad = goal.clone();
            for p in &mut bad.ratio {
                *p = p
                    .mul(&P::from_i64(&[-j, 1]))
                    .map_err(|_| "product failed")?;
            }
            assert!(proof.check(&bad).is_none());
        }
        assert!(fit(true, [3, 2, 0, 2], &slow, true).is_none());
        Ok(())
    }

    #[test]
    fn reverse_without_catalog() -> crate::Result<()> {
        let trials = generate(false, false).ok_or("no starting sum")?;
        assert_eq!(trials.len(), 16);
        let mut checked = 0;
        let mut search = Search::default();
        for trial in trials {
            if let Some((goal, proof, product)) = trial.result {
                proof.check(&goal).ok_or("invalid generated proof")?;
                product
                    .ok_or("missing decomposition")?
                    .check(&goal.ratio)
                    .ok_or("invalid decomposition")?;
                assert_eq!(proof.slopes, trial.slopes);
                assert_eq!(goal.log, trial.log);
                let recovered = search.solve(&goal).ok_or("failed forward recovery")?;
                recovered.check(&goal).ok_or("invalid recovery")?;
                checked += 1;
            }
        }
        assert_eq!(checked, 10);
        Ok(())
    }
    #[test]
    fn transfer_with_unknown_direction() -> crate::Result<()> {
        let mut search = Search::default();
        let mut goals = [
            (
                true,
                [2, 1, 0, 0],
                13,
                16,
                vec![0, 13, 20, -208, -320],
                vec![-56, -176, 288, 1472, 1280],
            ),
            (
                true,
                [2, 0, 1, 1],
                2,
                3,
                vec![0, 2, -5, -4, 12],
                vec![-3, -10, 25, 80, 48],
            ),
            (
                false,
                [3, 0, 2, 2],
                7,
                10,
                vec![0, 0, -1344, 1280, 2816],
                vec![-15, 192, 2712, 6912, 4752],
            ),
        ];
        for (log, slopes, num, den, p, r) in &mut goals {
            let mut g = Goal {
                log: *log,
                initial: q(*num) / q(*den),
                ratio: [P::from_i64(p), P::from_i64(r)],
            };
            let w = search.solve(&g).ok_or("missing fit")?;
            assert_eq!(w.slopes, *slopes);
            let mut bad = w.clone();
            bad.slopes[0] = 0;
            assert!(bad.check(&g).is_none());
            bad = w.clone();
            bad.scale[0] += q(1);
            assert!(bad.check(&g).is_none());
            g.initial += q(1);
            assert!(w.check(&g).is_none());
        }
        Ok(())
    }
}
