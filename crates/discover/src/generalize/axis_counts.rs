//! Overlap coordinate queries. Each column selects some odd subsets.
use std::collections::BTreeSet;

pub fn design(weights: &[u64]) -> Option<Vec<Vec<bool>>> {
    if weights.is_empty() || weights.contains(&0) || weights.len() > 1024 {
        return None;
    }
    let mut cols = vec![vec![]; weights.len()];
    let mut at = 0;
    for s in 1_usize..=255 {
        let end = weights.len().min(at + s.count_ones() as usize);
        let mut order: Vec<_> = (at..end).collect();
        order.sort_by_key(|&j| weights[j]);
        let odd: Vec<_> = (1..=s)
            .filter(|&t| t & s == t && t.count_ones() % 2 == 1)
            .collect();
        for (j, i) in order.into_iter().enumerate() {
            let keep: BTreeSet<_> = odd[..1 << j].iter().copied().collect();
            cols[i] = (1..=255).map(|t| keep.contains(&(t & s))).collect();
        }
        at = end;
        if at == weights.len() {
            for col in &mut cols {
                col.truncate(s);
            }
            return Some(cols);
        }
    }
    None
}

/// Recover binary choices from exact weighted counts. Process large
/// supports first. A direct alternating sum reads the next block.
pub fn recover(weights: &[u64], counts: &[i128]) -> Option<Vec<bool>> {
    let cols = design(weights)?;
    if counts.len() != cols[0].len()
        || counts
            .iter()
            .any(|&x| !(0..=i128::from(u64::MAX) * 1024).contains(&x))
    {
        return None;
    }
    let mut residual = counts.to_vec();
    let mut bits = vec![false; weights.len()];
    let mut end = weights.len();
    for s in (1..=counts.len()).rev() {
        let start = (1..s).map(|k| k.count_ones() as usize).sum::<usize>();
        let mut order: Vec<_> = (start..end).collect();
        order.sort_by_key(|&j| weights[j]);
        let mut t = s;
        let mut total = 0;
        while t > 0 {
            if t.count_ones() % 2 == 1 {
                total += residual[t - 1];
            } else {
                total -= residual[t - 1];
            }
            t = (t - 1) & s;
        }
        for (j, i) in order.into_iter().enumerate().rev() {
            let w = i128::from(weights[i]);
            if total >= w << j {
                total -= w << j;
                bits[i] = true;
                for (r, &used) in residual.iter_mut().zip(&cols[i]) {
                    if used {
                        *r -= w;
                    }
                }
            }
        }
        if total != 0 {
            return None;
        }
        end = start;
    }
    residual.iter().all(|&r| r == 0).then_some(bits)
}

use super::axis::options;
use verify::axis::{Axis, Readings};

pub struct Overlap {
    pub cols: Vec<Vec<bool>>,
    pub replies: Vec<u128>,
    pub axes: Vec<Axis>,
    pub extra: Vec<Option<u128>>,
}

/// Ask for magnitudes only. The two initial readings per axis are
/// supplied separately. Return None for shapes outside this design.
pub fn magnitudes(data: &Readings, mut read: impl FnMut(&[u8]) -> Option<u128>) -> Option<Overlap> {
    calibrated(data, None, |q, _| read(q))
}

struct Inputs {
    steps: Vec<u8>,
    weights: Vec<u64>,
    choices: Vec<Vec<Axis>>,
}
fn inputs(data: &Readings) -> Option<Inputs> {
    let a = data.anchor;
    if a == 0 {
        return None;
    }
    let mut steps = vec![];
    let mut weights = vec![];
    let mut choices = vec![];
    for line in &data.lines {
        let &[x, y] = line.as_slice() else {
            return None;
        };
        let mut pair = options(a, x, y);
        if pair.len() != 2 {
            return None;
        }
        let k = if x > y { 2 } else { 1 };
        weights.push(line[k - 1]);
        steps.push(k as u8);
        pair.sort_by(|l, r| l.step.cmp(&r.step).then_with(|| r.ratio.cmp(&l.ratio)));
        choices.push(pair);
    }
    Some(Inputs {
        steps,
        weights,
        choices,
    })
}

/// An optional reference axis supplies a known nonzero signed increment.
/// Query it only if both possible totals survive the checks.
pub fn calibrated(
    data: &Readings,
    delta: Option<i128>,
    mut read: impl FnMut(&[u8], bool) -> Option<u128>,
) -> Option<Overlap> {
    if delta.is_some_and(|x| x == 0 || x.unsigned_abs() > 2 * u128::from(u64::MAX)) {
        return None;
    }
    if !(1..=1024).contains(&data.lines.len()) {
        return None;
    }
    let a = data.anchor;
    let Inputs {
        steps,
        weights,
        choices,
    } = inputs(data)?;
    let cols = design(&weights)?;
    let mut counts = vec![];
    let mut replies = vec![];
    let mut extra = vec![];
    for i in 0..cols[0].len() {
        let mut total = 0_i128;
        let mut gcd = 0_i128;
        let mut min = i128::MAX;
        let mut query = vec![0; steps.len()];
        let mut size = 0_i128;
        for (j, c) in cols.iter().enumerate() {
            if c[i] {
                size += 1;
                gcd = num_integer::gcd(gcd, i128::from(weights[j]));
                min = min.min(i128::from(weights[j]));
                total += i128::from(weights[j]);
                query[j] = steps[j];
            }
        }
        if size == 0 {
            return None;
        }
        let offset = (size - 1) * i128::from(a);
        let m = read(&query, false)?;
        replies.push(m);
        if m > (offset + total) as u128 {
            return None;
        }
        let valid = |s: i128| {
            s.abs() <= total
                && (s + total) % (2 * gcd) == 0
                && (s.abs() == total || total - s.abs() >= 2 * min)
        };
        let lo = offset - m as i128;
        let hi = offset + m as i128;
        let mut second = None;
        let sum = match (valid(lo), valid(hi)) {
            (false, false) => return None,
            (true, false) => lo,
            (false, true) => hi,
            (true, true) if m == 0 => offset,
            _ => {
                let d = delta?;
                let score = read(&query, true)?;
                second = Some(score);
                if (d + m as i128).unsigned_abs() == score {
                    hi
                } else if (d - m as i128).unsigned_abs() == score {
                    lo
                } else {
                    return None;
                }
            }
        };
        extra.push(second);
        counts.push((sum + total) / 2);
    }
    let bits = recover(&weights, &counts)?;
    let axes = choices
        .into_iter()
        .zip(bits)
        .map(|(p, bit)| p[usize::from(bit)].clone())
        .collect();
    Some(Overlap {
        cols,
        replies,
        extra,
        axes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn weighted_trials() -> crate::Result<()> {
        for n in [4, 12, 32, 80, 192, 448, 1024] {
            for mode in 0..3 {
                let w: Vec<u64> = (0..n)
                    .map(|i| match mode {
                        0 => 1,
                        1 => 1 + (17 * i + 3) % 101,
                        _ => u64::MAX - i,
                    })
                    .collect();
                let mut cols = design(&w).ok_or("design")?;
                verify::axis_counts::separates(&w, &cols).ok_or("collision")?;
                let m = cols[0].len();
                for t in 0..8 {
                    let bits: Vec<_> = (0..n).map(|j| (j * 13 + t * 3) % 17 < t * 2 + 1).collect();
                    let mut counts = vec![0; m];
                    for ((&yes, col), &weight) in bits.iter().zip(&cols).zip(&w) {
                        for (v, &used) in counts.iter_mut().zip(col) {
                            if used && yes {
                                *v += i128::from(weight);
                            }
                        }
                    }
                    assert_eq!(recover(&w, &counts).as_ref(), Some(&bits));
                    counts[0] = -1;
                    assert!(recover(&w, &counts).is_none());
                }
                if mode == 0 {
                    println!("axes={n} count queries={m}");
                }
                cols[0].fill(false);
                assert!(verify::axis_counts::separates(&w, &cols).is_none());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod actual {
    use super::*;
    #[test]
    fn magnitude_replay() -> crate::Result<()> {
        let mut signs = [0; 3];
        for n in [4, 12, 32, 80, 192, 448, 1024] {
            for mode in 0..4 {
                let a = match mode {
                    0 => 17_u64,
                    1 => 113,
                    2 => 3,
                    _ => 4096,
                };
                let mut lines = vec![];
                let mut signed = vec![];
                for i in 0..n {
                    let h = match mode {
                        0 => 1,
                        1 => 1 + (37 * i) % 109,
                        _ => a - 1,
                    };
                    let delayed = mode == 1 && i % 2 == 0;
                    lines.push(if delayed {
                        vec![h + 1, h]
                    } else {
                        vec![h, if mode == 0 { 7 } else { a + 1 }]
                    });
                    signed.push(i128::from(h) * if mode >= 2 || i % 3 == 0 { 1 } else { -1 });
                }
                let data = Readings { anchor: a, lines };
                let mut answer = magnitudes(&data, |point| {
                    let mut s = i128::from(a);
                    for (j, &k) in point.iter().enumerate() {
                        if k != 0 {
                            assert_eq!(k, if mode == 1 && j % 2 == 0 { 2 } else { 1 });
                            s += signed[j] - i128::from(a);
                        }
                    }
                    signs[(s.signum() + 1) as usize] += 1;
                    Some(s.unsigned_abs())
                })
                .ok_or("design failed")?;
                data.check_overlap(&answer.axes, &answer.cols, &answer.replies)
                    .ok_or("bad answer")?;
                answer.replies[0] += 1;
                assert!(
                    data.check_overlap(&answer.axes, &answer.cols, &answer.replies)
                        .is_none()
                );
                answer.replies.pop();
                assert!(
                    data.check_overlap(&answer.axes, &answer.cols, &answer.replies)
                        .is_none()
                );
            }
        }
        println!("negative zero positive = {signs:?}");
        assert!(!signs.contains(&0));
        Ok(())
    }
}

#[cfg(test)]
mod large {
    use super::*;
    #[test]
    fn signed_reference() -> crate::Result<()> {
        let reference = Readings {
            anchor: 6,
            lines: vec![vec![12, 18, 24]],
        };
        let reference_axis = Axis {
            step: num_rational::BigRational::from_integer(6.into()),
            ratio: num_rational::BigRational::from_integer(1.into()),
        };
        for mode in 0..3 {
            let mut costs = vec![];
            for n in [4, 12, 32, 80, 192, 448, 1024] {
                let mut lines = vec![];
                let mut values = vec![];
                for j in 0..n {
                    let x = match mode {
                        0 => 12,
                        1 => 7,
                        _ => 7 + (j * 13) % 17,
                    };
                    lines.push(vec![x, 2 * x]);
                    values.push(if j % 3 == 0 {
                        i128::from(x)
                    } else {
                        -i128::from(x)
                    });
                }
                let data = Readings { anchor: 6, lines };
                let mut calls = 0;
                let mut out = calibrated(&data, Some(6), |q, shift| {
                    calls += 1;
                    let mut y = if shift { 12_i128 } else { 6 };
                    for (k, &x) in q.iter().zip(&values) {
                        if *k == 1 {
                            y += x - 6;
                        } else {
                            assert_eq!(*k, 0);
                        }
                    }
                    Some(y.unsigned_abs())
                })
                .ok_or("no proposal")?;
                let check = |out: &Overlap| {
                    data.check_calibrated(
                        &out.axes,
                        &out.cols,
                        &out.replies,
                        &out.extra,
                        Some((&reference, &reference_axis)),
                    )
                };
                check(&out).ok_or("replay")?;
                costs.push(calls);
                if let Some(i) = out.extra.iter().position(Option::is_some) {
                    out.extra[i] = None;
                    assert!(check(&out).is_none());
                }
            }
            println!("large mode={mode} joint readings={costs:?}");
        }
        Ok(())
    }
}

use num_rational::BigRational as Q;
use num_traits::{One, Signed};
pub struct Fractional {
    pub axes: Vec<Axis>,
    pub reference: usize,
    pub third: Q,
    pub cols: Vec<Vec<bool>>,
    pub scores: Vec<Q>,
}

/// Find an axis whose third signed value is fractional for either path.
/// Every remaining total has known parity before adding this shift.
pub fn fractional(data: &Readings, mut read: impl FnMut(&[u8]) -> Option<Q>) -> Option<Fractional> {
    let n = data.lines.len();
    if !(2..=1025).contains(&n) {
        return None;
    }
    let mut group = inputs(data)?;
    let a = Q::from_integer(data.anchor.into());
    let change = |ax: &Axis| &ax.step * (Q::one() + &ax.ratio + &ax.ratio * &ax.ratio);
    let reference = group
        .choices
        .iter()
        .position(|p| p.iter().all(|ax| !change(ax).is_integer()))?;
    let mut query = vec![0; n];
    query[reference] = 3;
    let third = read(&query)?;
    let axis = group
        .choices
        .remove(reference)
        .into_iter()
        .find(|ax| (&a + change(ax)).abs() == third)?;
    let d = change(&axis);
    group.weights.remove(reference);
    group.steps.remove(reference);
    let cols = design(&group.weights)?;
    let mut scores = vec![];
    let mut counts = vec![];
    for i in 0..cols[0].len() {
        let mut base = &a + &d;
        let mut point = vec![0; n - 1];
        for (j, c) in cols.iter().enumerate() {
            if c[i] {
                base -= &a + Q::from_integer(group.weights[j].into());
                point[j] = group.steps[j];
            }
        }
        point.insert(reference, 3);
        let m = read(&point)?;
        if m.is_negative() {
            return None;
        }
        let c = ([m.clone(), -m.clone()])
            .iter()
            .map(|v| (v - &base) / num_bigint::BigInt::from(2))
            .find(|v| v.is_integer())?;
        counts.push(i128::try_from(c.to_integer()).ok()?);
        scores.push(m);
    }
    let bits = recover(&group.weights, &counts)?;
    let mut axes: Vec<_> = group
        .choices
        .into_iter()
        .zip(bits)
        .map(|(p, b)| p[usize::from(b)].clone())
        .collect();
    axes.insert(reference, axis);
    Some(Fractional {
        axes,
        reference,
        third,
        cols,
        scores,
    })
}

#[cfg(test)]
mod fractions {
    use super::*;
    #[test]
    fn both_signs() -> crate::Result<()> {
        for n in [4, 12, 32, 80, 192, 448, 1024] {
            for flip in [false, true] {
                let data = Readings {
                    anchor: 6,
                    lines: (0..n)
                        .map(|j| {
                            let x = 7 + (j * 13) % 17;
                            vec![x, 2 * x]
                        })
                        .collect(),
                };
                let mut calls = 0;
                let mut out = fractional(&data, |point| {
                    calls += 1;
                    let mut y = Q::from_integer(6.into());
                    for (j, &k) in point.iter().enumerate() {
                        if k == 0 {
                            continue;
                        }
                        let x = data.lines[j][0] as i64 * if (j % 3 == 0) ^ flip { 1 } else { -1 };
                        y += Q::from_integer((x - 6).into());
                        if k == 3 {
                            y += Q::from_integer(x.into()) + Q::new((x * x).into(), (x - 6).into());
                        } else {
                            assert_eq!(k, 1);
                        }
                    }
                    Some(y.abs())
                })
                .ok_or("no fit")?;
                let check = |p: &Fractional| {
                    verify::axis::check_fractional(
                        &data,
                        &p.axes,
                        &p.cols,
                        &p.scores,
                        p.reference,
                        &p.third,
                    )
                };
                check(&out).ok_or("replay")?;
                out.scores[0] += Q::one();
                assert!(check(&out).is_none());
                if !flip {
                    println!("mixed n={n} ref={} calls={calls}", out.reference);
                }
            }
        }
        let flat = Readings {
            anchor: 6,
            lines: vec![vec![12, 24]; 4],
        };
        assert!(fractional(&flat, |_| panic!("no eligible reference")).is_none());
        Ok(())
    }
}
