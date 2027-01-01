//! Fit the coefficient that removes the next unpaired denominator factor.
use super::q;
use num_bigint::BigInt as Z;
use verify::shifted_wz::tail::{Accuracy, Prefix, Step, Uniform};

pub fn fit(count: usize, axes: &[usize]) -> Option<Vec<Step>> {
    if !(1..=64).contains(&count) || axes.len() > 64 {
        return None;
    }
    let n = count as i64;
    let mut lengths = [0i64; 2];
    let mut constant = q(0);
    let mut reciprocal = q(1);
    let mut out = Vec::new();
    for &axis in axes {
        let a = *lengths.get(axis)?;
        if a >= n {
            return None;
        }
        // Set z=-a to eliminate the unknown next remainder.
        reciprocal /= q(n - a);
        let weight = (&constant + &reciprocal) / q((2 * n - a).pow(2));
        constant = &weight * q(4 * n - lengths[0] - lengths[1]);
        out.push(Step {
            axis,
            weight,
            next: [constant.clone(), reciprocal.clone()],
        });
        lengths[axis] += 1;
    }
    Some(out)
}

/// Select the smaller next coefficient. The weight increases with
/// the length of the chosen product at a fixed state.
pub fn balanced(count: usize, budget: usize) -> Option<Vec<Step>> {
    if !(1..=64).contains(&count) || budget > 64 || budget > 2 * count {
        return None;
    }
    let axes: Vec<_> = (0..budget).map(|j| j % 2).collect();
    fit(count, &axes)
}

/// Find the first sufficient count and then the first sufficient prefix.
/// No sampled values of the series or shifts enter the calculation.
pub fn uniform(g: &Accuracy) -> Option<Uniform> {
    if !(1..=128).contains(&g.places) || g.parent.kernel != super::Kernel::Square {
        return None;
    }
    let parent = super::search(&g.parent)?;
    let target = Z::from(10).pow(g.places.into());
    let factorial = |k: usize| (1..=k).map(Z::from).product::<Z>();
    for n in 2usize..=64 {
        // A necessary condition for this certificate follows from
        // bounding both binomial coefficients by powers of two.
        if (Z::from(n.pow(3)) << (6 * n)) < target {
            continue;
        }
        let mut path = balanced(n, (2 * n).min(64))?;
        let mut top = &target * factorial(n).pow(4);
        let bottom = factorial(2 * n - 1).pow(2);
        for (index, step) in path.iter().enumerate().skip(2) {
            if &top * step.weight.numer() <= &bottom * step.weight.denom() {
                path.truncate(index + 1);
                let cert = Uniform {
                    parent,
                    count: n,
                    path,
                };
                cert.check(g)?;
                return Some(cert);
            }
            top *= index / 2;
        }
    }
    None
}

/// Minimize the sum of both counts. Prefer fewer main terms on ties.
pub fn prefix(g: &Accuracy) -> Option<Prefix> {
    if !(1..=128).contains(&g.places) || g.parent.kernel != super::Kernel::Square {
        return None;
    }
    let parent = super::search(&g.parent)?;
    let (count, prefix, _) = select(g.places, false)?;
    let cert = Prefix {
        parent,
        count,
        prefix,
    };
    cert.check(g)?;
    Some(cert)
}

// Locate the first true value of a monotone predicate on [lo,hi].
// The caller establishes that hi passes or checks the result.
fn first(mut lo: usize, mut hi: usize, mut predicate: impl FnMut(usize) -> bool) -> usize {
    while lo < hi {
        let mid = (lo + hi) / 2;
        if predicate(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

fn limits(total: usize) -> (usize, usize) {
    (total.saturating_sub(64).max(1), (total - 2).min(64))
}

// Compare adjacent widths at fixed total without factorials.
// The ratio is strictly increasing. See tools/v9/SHIFTED_WZ.md.
fn minimum(total: usize) -> usize {
    let (lo, hi) = limits(total);
    first(lo, hi, |n| {
        let k = (total - n) as u128;
        let n = n as u128;
        let s = total as u128;
        n * (n + 1).pow(3) * (k - 1).pow(2) * (s + n + 1)
            >= k.pow(2) * (k - 2).pow(2) * (s + n + 2) * (s + n).pow(2)
    })
}

/// Return the main count, direct count and number of full width tests.
/// Both policies use the same factorial table and tie rule.
pub fn select(places: u16, scan: bool) -> Option<(usize, usize, usize)> {
    if !(1..=128).contains(&places) {
        return None;
    }
    let target = Z::from(10).pow(places.into());
    let mut factorial = vec![Z::from(1)];
    for i in 1..=191usize {
        factorial.push(&factorial[i - 1] * i);
    }
    let mut tests = 0;
    let mut passes = |total: usize, n: usize| {
        tests += 1;
        let k = total - n;
        let numerator = &target * k.pow(2) * factorial[n].pow(4) * factorial[k - 2].pow(2);
        let denominator = factorial[k + 2 * n - 1].pow(2) * (2 * n) * (k + 2 * n + 1) * (k + n - 1);
        numerator <= denominator
    };
    if scan {
        for total in 3usize..=128 {
            let (lo, hi) = limits(total);
            for n in lo..=hi {
                if passes(total, n) {
                    return Some((n, total - n, tests));
                }
            }
        }
        return None;
    }
    let total = first(3, 128, |s| passes(s, minimum(s)));
    let n = first(limits(total).0, minimum(total), |i| passes(total, i));
    passes(total, n).then_some((n, total - n, tests))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::shifted_wz::{Kernel, infer};
    #[test]
    fn compare_every_prefix_target() {
        for target in 1..=128 {
            let scan = select(target, true);
            let fast = select(target, false);
            assert!(fast.is_some());
            assert_eq!(fast.map(|(n, k, _)| (n, k)), scan.map(|(n, k, _)| (n, k)));
        }
    }
    #[test]
    fn prefix_needs_positive_shift_and_both_counts() -> crate::Result<()> {
        let parent =
            super::super::reverse(&infer(Kernel::Square).ok_or("parent")?).ok_or("goal")?;
        let mut g = Accuracy { parent, places: 30 };
        let mut cert = prefix(&g).ok_or("missing prefix")?;
        assert!(cert.enclose(&q(-1), 0).is_none());
        assert!(cert.enclose(&q(0), 0).is_none());
        let bounds = cert.enclose(&q(1), 2).ok_or("interval")?;
        for [lo, hi] in bounds {
            assert!(lo < hi && (hi - lo) * q(10).pow(30) <= q(1));
        }
        g.places = 128;
        assert!(cert.check(&g).is_none());
        cert.prefix = 1;
        assert!(cert.enclose(&q(1), 1).is_none());
        Ok(())
    }
    #[test]
    fn uniform_targets_and_rejections() -> crate::Result<()> {
        let parent =
            super::super::reverse(&infer(Kernel::Square).ok_or("missing proof")?).ok_or("goal")?;
        let mut g = Accuracy { parent, places: 30 };
        let mut cert = uniform(&g).ok_or("no uniform bound")?;
        cert.check(&g).ok_or("replay")?;
        g.places = 128;
        assert!(cert.check(&g).is_none());
        g.places = 30;
        cert.path.pop();
        assert!(cert.check(&g).is_none());
        cert.path = fit(cert.count, &[0, 0, 0]).ok_or("path")?;
        g.places = 1;
        assert!(cert.check(&g).is_none());
        g.places = 0;
        assert!(uniform(&g).is_none());
        Ok(())
    }
    #[test]
    fn boundaries_and_damaged_paths() -> crate::Result<()> {
        let proof = infer(Kernel::Square).ok_or("missing proof")?;
        assert!(fit(0, &[0]).is_none());
        assert!(fit(1, &[1, 1]).is_none());
        assert!(fit(1, &[2]).is_none());
        let path = fit(1, &[0, 1]).ok_or("no path")?;
        let x = q(1);
        let old = proof.enclose(&x, 1, 2).ok_or("old")?;
        let refined = proof.enclose_with_tail(&x, 1, 2, &path).ok_or("refined")?;
        for ([a, b], [c, d]) in old.into_iter().zip(refined) {
            assert!(a <= c && c < d && d <= b);
        }
        let mut bad = path;
        bad[1].next[1] += q(1);
        assert!(proof.enclose_with_tail(&x, 1, 0, &bad).is_none());
        let mut bad = fit(2, &[0]).ok_or("missing path")?;
        bad[0].weight = -bad[0].weight.clone();
        assert!(proof.enclose_with_tail(&x, 2, 0, &bad).is_none());
        assert!(
            proof
                .enclose_with_tail(&x, 2, 0, &vec![bad[0].clone(); 65])
                .is_none()
        );
        Ok(())
    }
}
