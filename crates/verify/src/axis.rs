//! Exact identification conditional on additive axes with geometric increments.
//! A certificate says nothing about a score outside this class.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Axis {
    pub step: Q,
    pub ratio: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Readings {
    /// Magnitude at the origin. Choose the positive sign there.
    pub anchor: u64,
    /// Magnitudes at distances 1 and 2, with optional distance 3.
    pub lines: Vec<Vec<u64>>,
}

fn exact(x: u64) -> Q {
    Q::from_integer(x.into())
}

impl Readings {
    /// Compare each signed extension with the proposed axis. Two signed
    /// increments determine its ratio, unless both are zero (constant).
    fn alternatives(&self) -> Option<Vec<Vec<Axis>>> {
        if self.anchor == 0 || !(1..=64).contains(&self.lines.len()) {
            return None;
        }
        let mut rows = vec![];
        for v in &self.lines {
            if !(2..=3).contains(&v.len()) {
                return None;
            }
            let mut choices = vec![];
            for mask in 0..(1 << v.len()) {
                let mut prev = exact(self.anchor);
                let mut delta = vec![];
                for (i, &m) in v.iter().enumerate() {
                    let value = if mask & (1usize << i) == 0 {
                        exact(m)
                    } else {
                        -exact(m)
                    };
                    delta.push(&value - prev);
                    prev = value;
                }
                let ratio = if delta[0].is_zero() {
                    if !delta[1].is_zero() {
                        continue;
                    }
                    Q::one()
                } else {
                    &delta[1] / &delta[0]
                };
                if !ratio.is_positive() || (v.len() == 3 && delta[2] != &ratio * &delta[1]) {
                    continue;
                }
                let a = Axis {
                    step: delta[0].clone(),
                    ratio,
                };
                if !choices.contains(&a) {
                    choices.push(a);
                }
            }
            if choices.is_empty() {
                return None;
            }
            rows.push(choices);
        }
        Some(rows)
    }

    pub fn check(&self, axes: &[Axis]) -> Option<()> {
        let rows = self.alternatives()?;
        (axes.len() == rows.len()
            && rows
                .iter()
                .zip(axes)
                .all(|(v, a)| v.as_slice() == std::slice::from_ref(a)))
        .then_some(())
    }

    /// Require distinct magnitudes for every possible combination, including
    /// those that do not fit the last observation. This checks the design too.
    pub fn check_joint(&self, axes: &[Axis], point: &[u8], score: u64) -> Option<()> {
        if self.lines.len() > 8
            || point.len() != self.lines.len()
            || axes.len() != point.len()
            || point.iter().any(|&k| k > 16)
        {
            return None;
        }
        let rows = self.alternatives()?;
        let mut partial = vec![(exact(self.anchor), true)];
        for ((row, &k), selected) in rows.iter().zip(point).zip(axes) {
            if row.len() > 2 {
                return None;
            }
            let mut next = vec![];
            for axis in row {
                let mut value = Q::zero();
                for _ in 0..k {
                    value = value * &axis.ratio + &axis.step;
                }
                for (x, ok) in &partial {
                    next.push((x + &value, *ok && axis == selected));
                }
            }
            partial = next;
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut found = false;
        for (x, ok) in partial {
            let y = x.abs();
            if ok {
                found = y == exact(score);
            }
            if !seen.insert(y) {
                return None;
            }
        }
        found.then_some(())
    }
}

impl Readings {
    /// Each ambiguous pair has opposite signed readings at its first
    /// difference. Below the anchor, a row with two or more coordinates
    /// cannot hide distinct signed totals with equal magnitudes.
    pub fn check_overlap(&self, axes: &[Axis], cols: &[Vec<bool>], replies: &[u128]) -> Option<()> {
        self.check_calibrated(
            axes,
            cols,
            replies,
            &vec![None; replies.len().min(255)],
            None,
        )
    }

    fn signed_choices(&self, axes: &[Axis]) -> Option<(Vec<u64>, Vec<i128>)> {
        if axes.len() != self.lines.len() || self.lines.iter().any(|v| v.len() != 2) {
            return None;
        }
        let mut weights = vec![];
        let mut signed = vec![];
        for (lines, chosen) in self.lines.chunks(64).zip(axes.chunks(64)) {
            let block = Self {
                anchor: self.anchor,
                lines: lines.to_vec(),
            };
            for (row, selected) in block.alternatives()?.iter().zip(chosen) {
                let [l, r] = row.as_slice() else {
                    return None;
                };
                if !row.contains(selected) {
                    return None;
                }
                let value = |axis: &Axis| {
                    let mut y = exact(self.anchor) + &axis.step;
                    if l.step == r.step {
                        y += &axis.step * &axis.ratio;
                    }
                    y
                };
                let v = value(selected);
                if value(l) != -value(r) || v.is_zero() || !v.is_integer() {
                    return None;
                }
                let x = i128::try_from(v.to_integer()).ok()?;
                weights.push(x.unsigned_abs() as u64);
                signed.push(x);
            }
        }
        Some((weights, signed))
    }

    pub fn check_calibrated(
        &self,
        axes: &[Axis],
        cols: &[Vec<bool>],
        replies: &[u128],
        extra: &[Option<u128>],
        reference: Option<(&Readings, &Axis)>,
    ) -> Option<()> {
        if extra.len() != replies.len() {
            return None;
        }
        let shift = if let Some((r, axis)) = reference {
            if r.anchor != self.anchor || axis.step.is_zero() || !axis.step.is_integer() {
                return None;
            }
            r.check(std::slice::from_ref(axis))?;
            Some(i128::try_from(axis.step.to_integer()).ok()?)
        } else {
            None
        };
        let n = self.lines.len();
        if cols.iter().any(|c| c.len() != replies.len())
            || !(1..=1024).contains(&n)
            || axes.len() != n
            || cols.len() != n
            || !(1..=255).contains(&replies.len())
            || self.lines.iter().any(|line| line.len() != 2)
        {
            return None;
        }
        let (weights, signed) = self.signed_choices(axes)?;
        crate::axis_counts::separates(&weights, cols)?;
        for (i, &m) in replies.iter().enumerate() {
            let mut y = i128::from(self.anchor);
            let mut total = 0_i128;
            let mut observed = 0_i128;
            let mut smallest = i128::MAX;
            let mut divisor = 0_i128;
            for (col, &x) in cols.iter().zip(&signed) {
                if col[i] {
                    y += x - i128::from(self.anchor);
                    observed += x;
                    total += x.abs();
                    smallest = smallest.min(x.abs());
                    let mut v = x.abs();
                    while v != 0 {
                        (divisor, v) = (v, divisor % v);
                    }
                }
            }
            if total == 0 || y.unsigned_abs() != m {
                return None;
            }
            if let Some(second) = extra[i] {
                if (y + shift?).unsigned_abs() != second {
                    return None;
                }
            } else if y != 0 {
                // Reflection would change the signed total by -2y.
                let other = observed - 2 * y;
                let margin = total - other.abs();
                if margin >= 0 && (margin == 0 || margin >= 2 * smallest) && y % divisor == 0 {
                    return None;
                }
            }
        }
        Some(())
    }
}

/// One original coordinate supplies a signed fractional change. Other
/// coordinates have integer first and second scores. The denominator
/// clears the reference readings without changing the other axes.
pub fn check_fractional(
    data: &Readings,
    axes: &[Axis],
    cols: &[Vec<bool>],
    scores: &[Q],
    reference: usize,
    third: &Q,
) -> Option<()> {
    let n = data.lines.len();
    if !(2..=1025).contains(&n)
        || reference >= n
        || axes.len() != n
        || scores.len() > 255
        || third.is_negative()
        || third.denom().bits() > 64
        || third.numer().bits() > 256
    {
        return None;
    }
    let line = &data.lines[reference];
    if line.len() != 2 {
        return None;
    }
    let r = Readings {
        anchor: data.anchor,
        lines: vec![line.clone()],
    };
    let mut matched = 0;
    let mut shifted = None;
    for ax in &r.alternatives()?[0] {
        let d = &ax.step * (Q::one() + &ax.ratio + &ax.ratio * &ax.ratio);
        if (exact(data.anchor) + &d).abs() == *third {
            matched += 1;
            if ax == &axes[reference] {
                shifted = Some(d);
            }
        }
    }
    let d = shifted?;
    if matched != 1 || d.is_integer() {
        return None;
    }
    let mut rest = data.clone();
    rest.lines.remove(reference);
    if axes.iter().any(|v| {
        [&v.ratio, &v.step]
            .iter()
            .any(|q| q.numer().bits() > 128 || q.denom().bits() > 128)
    }) {
        return None;
    }
    let mut chosen = axes.to_vec();
    chosen.remove(reference);
    if cols.len() != n - 1
        || cols.iter().any(|v| v.len() != scores.len())
        || rest.lines.iter().any(|v| v.len() != 2)
    {
        return None;
    }
    let (weights, signed) = rest.signed_choices(&chosen)?;
    crate::axis_counts::separates(&weights, cols)?;
    for (i, m) in scores.iter().enumerate() {
        let mut y = i128::from(data.anchor);
        for (v, c) in signed.iter().zip(cols) {
            if c[i] {
                y += v - i128::from(data.anchor);
            }
        }
        if (Q::from_integer(y.into()) + &d).abs() != *m {
            return None;
        }
    }
    Some(())
}
