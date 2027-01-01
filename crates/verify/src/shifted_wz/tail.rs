//! Replay positive differences for the omitted sum. The signed remainder
//! and the coefficient argument are in tools/v9/SHIFTED_WZ.md.
use super::{Q, q};
use num_traits::Signed;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub axis: usize,
    pub weight: Q,
    pub next: [Q; 2],
}

pub(super) fn check(count: usize, path: &[Step]) -> Option<()> {
    if !(1..=64).contains(&count) || path.len() > 64 || path.len() > 4 * count {
        return None;
    }
    let n = count as i64;
    let m = 2 * n;
    let mut lengths = [0i64; 2];
    let mut state = [q(0), q(1)];
    for step in path {
        let a = *lengths.get(step.axis)?;
        if a >= m
            || !step.weight.is_positive()
            || step.next.iter().chain([&step.weight]).any(|v| {
                v.is_negative()
                    || !v.denom().is_positive()
                    || v.numer().bits().max(v.denom().bits()) > 2048
            })
        {
            return None;
        }
        // After leading cubes cancel the degree is at most two.
        for z in 1..=3 {
            let d = q(z + n);
            let delta = q((z + m).pow(2) - (z + lengths[0]) * (z + lengths[1]));
            let value = |s: &[Q; 2]| &s[0] * &d + &s[1];
            if value(&state) + q(z + a) * value(&step.next) != &step.weight * delta * &d {
                return None;
            }
        }
        lengths[step.axis] += 1;
        state = step.next.clone();
    }
    Some(())
}

// Multiply a truncated power series in t by c-t.
fn multiply(f: &mut [Q], c: &Q) {
    for j in (1..f.len()).rev() {
        f[j] = &f[j] * c - &f[j - 1];
    }
    f[0] *= c;
}

pub(super) fn refine(
    x: &Q,
    count: usize,
    path: &[Step],
    mut f: Vec<Q>,
    output: &mut [[Q; 2]],
) -> Option<()> {
    if path.is_empty() {
        return Some(());
    }
    // Remove three initial factors. The remaining coefficients are
    // nonnegative because every subsequent factor cancels a denominator.
    multiply(&mut f, x);
    multiply(&mut f, x);
    multiply(&mut f, &(x + q(count as i64)));
    let mut running: Vec<_> = output.iter().map(|p| p[0].clone()).collect();
    let mut lengths = [0i64; 2];
    for (index, step) in path.iter().enumerate() {
        for (j, v) in running.iter_mut().enumerate() {
            if f[j].is_negative() {
                return None;
            }
            let term = &f[j] * &step.weight / q(((j + 1) * (j + 2) / 2) as i64);
            let [lo, hi] = &mut output[j];
            if index % 2 == 0 {
                *v += term;
                if *v < *hi {
                    hi.clone_from(v);
                }
            } else {
                *v -= term;
                if *v > *lo {
                    lo.clone_from(v);
                }
            }
            if *lo > *hi {
                return None;
            }
        }
        multiply(&mut f, &(x + q(1 + lengths[step.axis])));
        lengths[step.axis] += 1;
    }
    Some(())
}

/// Uniform absolute width at every positive shift and integer order >= 3.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Accuracy {
    pub parent: super::Goal,
    pub places: u16,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Uniform {
    pub parent: super::Proof,
    pub count: usize,
    pub path: Vec<Step>,
}

impl Uniform {
    pub fn check(&self, goal: &Accuracy) -> Option<()> {
        if goal.parent.kernel != super::Kernel::Square || !(1..=128).contains(&goal.places) {
            return None;
        }
        self.parent.check(&goal.parent)?;
        check(self.count, &self.path)?;
        let (last, prefix) = self.path.split_last()?;
        let mut lengths = [0usize; 2];
        for step in prefix {
            lengths[step.axis] += 1;
        }
        if lengths.contains(&0) {
            return None;
        }
        // Adjacent truncations differ by H. After cancellation H has
        // only reciprocal factors. Evaluate at z=0 to bound every
        // coefficient of H(x+1-t) by positivity at t=1.
        let mut bound = last.weight.clone();
        for k in 1..=self.count {
            bound *= q((k as i64).pow(4));
        }
        for length in lengths {
            for i in length..2 * self.count {
                bound /= q(i as i64);
            }
        }
        (bound * q(10).pow(i32::from(goal.places)) <= q(1)).then_some(())
    }
}

/// Sum the first K reciprocal powers directly. Use the saved proof at x+K.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Prefix {
    pub parent: super::Proof,
    pub count: usize,
    pub prefix: usize,
}

impl Prefix {
    fn valid(&self) -> bool {
        (1..=64).contains(&self.count)
            && (2..=64).contains(&self.prefix)
            && self.parent.kernel == super::Kernel::Square
    }
    pub fn check(&self, g: &Accuracy) -> Option<()> {
        if !self.valid() || !(1..=128).contains(&g.places) {
            return None;
        }
        self.parent.check(&g.parent)?;
        let n = self.count as i64;
        let k = self.prefix as i64;
        // At y=x+K the old width is at most ratio(y) F(N,y-1).
        // Each factor decreases after pairing y^2 with (y-1)^(-2).
        let mut cap = q(k * k) / q(2 * n * (k + 2 * n + 1) * (k + n - 1));
        for i in 1..=n {
            cap *= q(i.pow(4));
        }
        for i in k - 1..=k - 1 + 2 * n {
            cap /= q(i * i);
        }
        (cap * q(10).pow(i32::from(g.places)) <= q(1)).then_some(())
    }

    pub fn enclose(&self, x: &Q, depth: usize) -> Option<Vec<[Q; 2]>> {
        if !self.valid()
            || !super::small(x)
            || !x.is_positive()
            || x.numer().bits().max(x.denom().bits()) > 12
        {
            return None;
        }
        let mut bounds = self
            .parent
            .enclose(&(x + q(self.prefix as i64)), self.count, depth)?;
        let mut sums = vec![q(0); bounds.len()];
        for i in 0..self.prefix {
            let reciprocal = (x + q(i as i64)).recip();
            let mut term = reciprocal.pow(3);
            for value in &mut sums {
                *value += &term;
                term *= &reciprocal;
            }
        }
        for ([lo, hi], sum) in bounds.iter_mut().zip(sums) {
            *lo += &sum;
            *hi += sum;
        }
        Some(bounds)
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt as Z;

    #[test]
    fn one_fewer_direct_term_beats_the_uniform_correction_cap() {
        // Cancel (N!)^4. Compare the direct upper bound with a lower
        // bound on the last correction for every admissible pair of
        // positive lengths, including unbalanced paths.
        let mut fact = vec![Z::from(1)];
        for j in 1..=191usize {
            fact.push(&fact[j - 1] * j);
        }
        for n in 2usize..=64 {
            let m = 2 * n;
            for h in 2..=63.min(m - 1) {
                let left = fact[h - 2].pow(2)
                    * h.pow(2)
                    * m
                    * Z::from(n).pow((h + 1) as u32)
                    * fact[m - 1].pow(2);
                let right = fact[h + m - 1].pow(2) * (h + m + 1) * (h + n - 1);
                for a in h.saturating_sub(n).max(1)..=n.min(h - 1) {
                    let b = h - a;
                    assert!(left < &right * &fact[a - 1] * &fact[b - 1]);
                }
            }
        }
    }
}
