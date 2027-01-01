//! Transfer a WZ identity to a monotone path and update its coefficients
//! by adjacent ratios. Search over endpoints for a fixed edge budget.
use num_rational::BigRational as Q;
use num_traits::One;
use verify::wz::{Kernel, Pair};
use verify::wz_path::{Estimate, Parent, Route};

fn q(n: usize) -> Q {
    Q::from_integer(n.into())
}
fn times(a: &mut [Q], c: &Q, b: &Q) {
    for i in (1..a.len()).rev() {
        a[i] = &a[i] * c + &a[i - 1] * b;
    }
    a[0] *= c;
}
fn divide(a: &mut [Q], v: usize) {
    a[0] /= q(v * v);
    for i in 1..a.len() {
        a[i] = (&a[i] + &a[i - 1]) / q(v * v);
    }
}
fn scale(a: &mut [Q], c: Q) {
    for v in a {
        *v *= &c;
    }
}
fn normalization(p: &Pair, i: usize) -> (usize, Q) {
    let odd = matches!(p.kernel, Kernel::Factorial { linear: false, .. });
    let order = 2 + usize::from(odd) + 2 * i;
    let u = q(1 << (order - 1));
    let factor = if matches!(p.kernel, Kernel::Factorial { k: -1, .. }) {
        &u / (&u - q(1))
    } else {
        Q::one()
    };
    (order, factor)
}

// Start on the vertical axis. Increase n and decrease k together.
// Replace the numerator factors by positive coefficient majorants.
fn bounds(p: &Pair, budget: usize, depth: usize) -> Vec<Vec<Q>> {
    let v = budget + 1;
    let mut a = vec![q(0); depth + 1];
    a[0] = match p.kernel {
        Kernel::Factorial { linear: false, .. } => q(1) / q(v),
        _ => q(1),
    };
    divide(&mut a, v);
    let mut out = vec![];
    for n in 1..=budget {
        let k = budget + 1 - n;
        let c = match p.kernel {
            Kernel::Factorial { .. } => {
                times(&mut a, &q(n * n), &q(1));
                scale(&mut a, q(1) / q(k * (2 * n + k)));
                q(2 * n + k) / q(2 * n)
            }
            Kernel::Product { scale: s } => {
                times(&mut a, &q(n * n), &q(s.into()));
                divide(&mut a, k);
                scale(&mut a, q(n) / q(2 * (2 * n - 1)));
                q(v) / q(n)
            }
        };
        out.push(
            a.iter()
                .enumerate()
                .map(|(i, x)| x * &c * normalization(p, i).1)
                .collect(),
        );
    }
    out
}

fn evaluate(p: &Pair, route: &Route, radii: &[Q]) -> Vec<Estimate> {
    let mut series = vec![q(1); route.depth + 1];
    let mut sum = vec![q(0); series.len()];
    let (mut n, mut k) = (0usize, 0usize);
    for ch in route
        .word
        .bytes()
        .cycle()
        .take(route.word.len() * route.repeats)
    {
        let h = ch == b'H';
        let m = n + 1;
        let v = m + k;
        let u = 2 * m + k;
        let mut term = series.clone();
        let c = &p.coefficients;
        match p.kernel {
            Kernel::Factorial { n: e, k: f, linear } => {
                if h {
                    let a = &c[0] * q(m * m) + &c[1] * q(m * k) + &c[2] * q(k * k);
                    times(&mut term, &a, &c[3]);
                    scale(&mut term, q(1) / q(2 * u * if linear { 1 } else { m }));
                } else if linear {
                    scale(&mut term, q(v));
                }
                times(&mut series, &q(v * v), &-q(1));
                if h {
                    times(&mut series, &q(m * m), &-q(1));
                    scale(&mut series, Q::from_integer(e.into()) / q(u * (u + 1)));
                } else {
                    scale(&mut series, Q::from_integer(f.into()) * q(k + 1) / q(u));
                }
            }
            Kernel::Product { scale: s } => {
                if h {
                    scale(
                        &mut term,
                        (&c[0] * q(m) + &c[1] * q(k)) / q(2 * (2 * m - 1)),
                    );
                    times(&mut series, &q(m * m), &-q(s.into()));
                    scale(&mut series, q(m) / q(2 * (2 * m - 1)));
                } else {
                    times(&mut series, &q((k + 1) * (k + 1)), &-q(1));
                }
            }
        }
        divide(&mut series, v + 1);
        for (x, y) in sum.iter_mut().zip(term) {
            *x += y;
        }
        if h {
            n += 1;
        } else {
            k += 1;
        }
    }
    sum.into_iter()
        .enumerate()
        .map(|(i, x)| {
            let (order, factor) = normalization(p, i);
            Estimate {
                order,
                center: x * factor,
                radius: radii[i].clone(),
            }
        })
        .collect()
}

pub fn search(parent: &Parent, budget: usize, depth: usize) -> Option<Vec<(Route, Vec<Estimate>)>> {
    if !(2..=128).contains(&budget) || !budget.is_multiple_of(2) || depth > 6 {
        return None;
    }
    let p = parent.pair()?;
    let limits = bounds(p, budget, depth);
    let word = |n: usize| {
        let len = (1..=32).find(|k| budget.is_multiple_of(*k) && (k * n).is_multiple_of(budget))?;
        let path = (0..len)
            .map(|i| {
                if (i + 1) * n / budget > i * n / budget {
                    'H'
                } else {
                    'V'
                }
            })
            .collect();
        Some(Route {
            word: path,
            repeats: budget / len,
            depth,
        })
    };
    let best = (1..=budget)
        .filter(|&n| word(n).is_some())
        .min_by_key(|&n| limits[n - 1].iter().max())?;
    [budget, budget / 2, best]
        .into_iter()
        .map(|n| {
            let mut r = word(n)?;
            // Take horizontal steps first on the diagonal.
            if r.word == "VH" {
                r.word = "HV".into();
            }
            let values = evaluate(p, &r, &limits[n - 1]);
            Some((r, values))
        })
        .collect()
}

use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::ToPrimitive;
use verify::wz_path::Ratio;
fn features(n: i64, k: i64) -> [i64; 10] {
    [
        1,
        n,
        k,
        n * n,
        n * k,
        k * k,
        n * n * n,
        n * n * k,
        n * k * k,
        k * k * k,
    ]
}
pub fn infer(parent: &Parent) -> Option<Ratio> {
    let pair = parent.pair()?;
    let mut data = vec![];
    for budget in 2..=9 {
        let values = bounds(pair, budget, 0);
        for (i, p) in values.windows(2).enumerate() {
            data.push((
                features((i + 1) as i64, (budget - i - 1) as i64),
                &p[1][0] / &p[0][0],
            ));
        }
    }
    for len in [1, 3, 6, 10] {
        let rows = data
            .iter()
            .map(|(v, r)| {
                let terms = v[..len].iter().map(|x| Q::from_integer((*x).into()));
                terms.clone().chain(terms.map(|x| -r * x)).collect()
            })
            .collect();
        let basis = algebra::rational_nullspace_basis(rows, 2 * len)?;
        for rule in basis {
            let d = rule.iter().fold(Z::one(), |m, t| m.lcm(t.denom()));
            let mut a = [0; 10];
            let mut b = [0; 10];
            for j in 0..len {
                a[j] = (&rule[j] * &d).to_integer().to_i64()?;
                b[j] = (&rule[len + j] * &d).to_integer().to_i64()?;
            }
            if b.iter().sum::<i64>() < 0 {
                for v in a.iter_mut().chain(&mut b) {
                    *v = -*v;
                }
            }
            let law = Ratio {
                numerator: a,
                denominator: b,
            };
            if law.check(parent).is_some() {
                return Some(law);
            }
        }
    }
    None
}

// Use only after replay. If two endpoints tie, return the smaller n.
fn minimum(law: &Ratio, budget: usize) -> (usize, usize) {
    let (mut lo, mut hi, mut calls) = (1, budget, 0);
    while lo < hi {
        let n = (lo + hi) / 2;
        let vars = features(n as i64, (budget - n) as i64);
        let eval = |v: &[i64; 10]| {
            v.iter()
                .zip(vars)
                .map(|(x, y)| i128::from(*x) * i128::from(y))
                .sum::<i128>()
        };
        calls += 1;
        if eval(&law.numerator) >= eval(&law.denominator) {
            hi = n;
        } else {
            lo = n + 1;
        }
    }
    (lo, calls)
}
pub fn predict(parent: &Parent, law: &Ratio, budgets: &[usize]) -> Option<Vec<(usize, usize)>> {
    law.check(parent)?;
    solve_checked(law, budgets)
}

/// Fit and replay once, then use the same search as a reused law.
pub fn fit_predict(parent: &Parent, budgets: &[usize]) -> Option<Vec<(usize, usize)>> {
    solve_checked(&infer(parent)?, budgets)
}

fn solve_checked(law: &Ratio, budgets: &[usize]) -> Option<Vec<(usize, usize)>> {
    if budgets.len() > 512 || budgets.iter().any(|&b| !(1..=1_000_000).contains(&b)) {
        return None;
    }
    Some(budgets.iter().map(|&b| minimum(law, b)).collect())
}

/// Baseline that does not use any inferred ratio. Compute every bound
/// using adjacent updates and keep the first minimizing endpoint.
pub fn scan(parent: &Parent, budgets: &[usize]) -> Option<Vec<usize>> {
    if budgets.len() > 512 || budgets.iter().any(|&b| !(1..=512).contains(&b)) {
        return None;
    }
    let p = parent.pair()?;
    budgets
        .iter()
        .map(|&b| {
            let v = bounds(p, b, 0);
            Some(1 + (0..b).min_by_key(|&i| &v[i][0])?)
        })
        .collect()
}

/// For each prefix of orders, return the first endpoint with the smallest
/// maximum radius. The second output counts distinct radius vectors read.
pub fn select(
    parent: &Parent,
    law: &Ratio,
    budget: usize,
    depth: usize,
) -> Option<(Vec<usize>, usize)> {
    if !(1..=128).contains(&budget) {
        return None;
    }
    law.check(parent)?;
    let tail = parent.tails(depth)?;
    let pivot = minimum(law, budget).0;
    // Each radius divided by the base radius is nondecreasing in n.
    // Thus no endpoint to the right can improve a prefix maximum.
    let mut best = tail(pivot, budget - pivot)?;
    for i in 1..best.len() {
        best[i] = best[i].clone().max(best[i - 1].clone());
    }
    let mut choices = vec![pivot; depth + 1];
    let mut visits = 1;
    for n in (1..pivot).rev() {
        let row = tail(n, budget - n)?;
        visits += 1;
        // All earlier base radii are at least this large. Keep ties.
        if row[0] > best[depth] {
            break;
        }
        let mut peak = &row[0];
        for (i, x) in row.iter().enumerate() {
            peak = peak.max(x);
            if peak <= &best[i] {
                best[i] = peak.clone();
                choices[i] = n;
            }
        }
    }
    Some((choices, visits))
}

#[cfg(test)]
mod tests {
    use super::*;
    use verify::wz::Goal;
    fn parent() -> Option<Parent> {
        let goal = Goal {
            order: 3,
            alternating: true,
            weights: [q(1), q(0)],
            multiple: -q(2) / q(5),
        };
        Some(Parent {
            proof: super::super::wz::search(&goal)?,
            goal,
            index: 0,
        })
    }

    #[test]
    fn all_paths_to_one_endpoint_agree() -> crate::Result<()> {
        let p = parent().ok_or("no pair")?;
        let mut cases = search(&p, 12, 6).ok_or("no route")?;
        for (r, w) in &cases {
            assert_eq!(p.enclose(r).as_ref(), Some(w));
        }
        let (route, proof) = &mut cases[1];
        route.word = "VVHH".into();
        route.repeats = 3;
        assert_eq!(p.enclose(route).as_ref(), Some(&*proof));
        route.word = "V".into();
        assert!(p.enclose(route).is_none());
        route.word = "H".into();
        route.repeats = usize::MAX;
        assert!(p.enclose(route).is_none());
        Ok(())
    }

    #[test]
    fn rule_is_valid_beyond_the_fit_and_rejects_bad_domains() -> crate::Result<()> {
        let p = parent().ok_or("no pair")?;
        let mut law = infer(&p).ok_or("no rule")?;
        let budgets = [1, 2, 3, 8, 12, 35, 58, 97];
        let fast = predict(&p, &law, &budgets).ok_or("prediction")?;
        assert_eq!(
            fast.iter().map(|v| v.0).collect::<Vec<_>>(),
            scan(&p, &budgets).ok_or("scan")?
        );
        assert_eq!(minimum(&law, 3).0, 2);
        assert!(predict(&p, &law, &[0]).is_none());
        for b in 1..=14 {
            let rows = bounds(p.pair().ok_or("parent")?, b, 6);
            let (chosen, _) = select(&p, &law, b, 6).ok_or("selection")?;
            for (d, n) in chosen.iter().enumerate() {
                assert_eq!(
                    Some(*n),
                    (1..=b).min_by_key(|&j| rows[j - 1][..=d].iter().max())
                );
            }
        }
        assert!(select(&p, &law, 129, 0).is_none());
        assert!(select(&p, &law, 1, 7).is_none());
        let tail = p.tails(1).ok_or("tail")?;
        assert!(tail(0, 1).is_none());
        assert!(tail(1, usize::MAX).is_none());
        law.denominator = [0; 10];
        assert!(select(&p, &law, 2, 1).is_none());
        assert!(law.check(&p).is_none());
        Ok(())
    }
}
