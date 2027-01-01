//! Choose an additional observation only if the first two leave a choice.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use verify::axis::{Axis, Readings};

fn exact(x: u64) -> Q {
    Q::from_integer(x.into())
}

pub(super) fn options(anchor: u64, x: u64, y: u64) -> Vec<Axis> {
    let a = exact(anchor);
    let mut out = vec![];
    for first in [exact(x), -exact(x)] {
        let step = &first - &a;
        for second in [exact(y), -exact(y)] {
            let ratio = if step.is_zero() {
                if second != first {
                    continue;
                }
                Q::one()
            } else {
                (second - &first) / &step
            };
            let axis = Axis {
                step: step.clone(),
                ratio,
            };
            if axis.ratio.is_positive() && !out.contains(&axis) {
                out.push(axis);
            }
        }
    }
    out
}

/// Read distance zero once. The callback receives (coordinate, distance).
pub fn recover(
    n: usize,
    mut read: impl FnMut(usize, u8) -> Option<u64>,
) -> Option<(Readings, Vec<Axis>)> {
    if !(1..=64).contains(&n) {
        return None;
    }
    let anchor = read(0, 0)?;
    if anchor == 0 {
        return None;
    }
    let mut lines = vec![];
    let mut axes = vec![];
    for i in 0..n {
        let x = read(i, 1)?;
        let y = read(i, 2)?;
        let mut line = vec![x, y];
        let mut candidates = options(anchor, x, y);
        if candidates.len() > 1 {
            let z = read(i, 3)?;
            line.push(z);
            candidates.retain(|ax| {
                let r = &ax.ratio;
                (exact(anchor) + &ax.step * (Q::one() + r + r * r)).abs() == exact(z)
            });
        }
        if candidates.len() != 1 {
            return None;
        }
        axes.push(candidates.pop()?);
        lines.push(line);
    }
    Some((Readings { anchor, lines }, axes))
}

pub struct Joint {
    pub point: Vec<u8>,
    pub trials: usize,
    pub choices: usize,
    responses: std::collections::BTreeMap<Q, Vec<Axis>>,
}
impl Joint {
    pub fn select(&self, score: u64) -> Option<&[Axis]> {
        self.responses.get(&exact(score)).map(Vec::as_slice)
    }
}

/// Add one axis at a time. Keep the signed sums distinct in magnitude
/// and nonzero so that an additional axis can always be tried.
pub fn design(data: &Readings, limit: u8) -> Option<Joint> {
    if data.anchor == 0 || !(1..=8).contains(&data.lines.len()) || !(1..=16).contains(&limit) {
        return None;
    }
    let mut sums = vec![(exact(data.anchor), Vec::<Axis>::new())];
    let mut point = vec![];
    let mut trials = 0;
    for line in &data.lines {
        let &[x, y] = line.as_slice() else {
            return None;
        };
        let axes = options(data.anchor, x, y);
        if !(1..=2).contains(&axes.len()) {
            return None;
        }
        let start = u8::from(axes.len() != 1);
        let mut increments = vec![Q::zero(); axes.len()];
        let k = (0..=limit).find(|&k| {
            if k > 0 {
                for (v, a) in increments.iter_mut().zip(&axes) {
                    *v += &a.step * a.ratio.pow(i32::from(k - 1));
                }
            }
            if k < start {
                return false;
            }
            trials += 1;
            let mut distinct = std::collections::BTreeSet::new();
            sums.iter().all(|(s, _)| {
                increments.iter().all(|v| {
                    let y = (s + v).abs();
                    !y.is_zero() && distinct.insert(y)
                })
            })
        })?;
        point.push(k);
        let mut next = vec![];
        for (s, prev) in sums {
            for (v, a) in increments.iter().zip(&axes) {
                let mut path = prev.clone();
                path.push(a.clone());
                next.push((&s + v, path));
            }
        }
        sums = next;
    }
    Some(Joint {
        point,
        trials,
        choices: sums.len(),
        responses: sums.into_iter().map(|(s, p)| (s.abs(), p)).collect(),
    })
}

/// A pair needs no search over distances. A zero response is allowed.
pub fn pair(data: &Readings) -> Option<Joint> {
    let [u, v] = data.lines.as_slice() else {
        return None;
    };
    let a = data.anchor;
    if a == 0 || u.len() != 2 || v.len() != 2 {
        return None;
    }
    let (x, y) = (u[0], u[1]);
    let (z, w) = (v[0], v[1]);
    let left = options(a, x, y);
    let right = options(a, z, w);
    if left.len() != 2 || right.len() != 2 {
        return None;
    }
    // Use the first step that has opposite signs on each axis.
    let primary = |x, y| if x < a && y < x { (2, y) } else { (1, x) };
    let (i, h) = primary(x, y);
    let (j, g) = primary(z, w);
    let exceptional = |x: u64, y: u64| {
        let (a, x, y) = (exact(a), exact(x), exact(y));
        &x * &x * exact(2) + &y * &y + exact(2) * &a * &y == &a * &a
    };
    let point = if h != g {
        [i, j]
    } else if h > a {
        [1, 2]
    } else if j == 2 || !exceptional(z, w) {
        [i, 3]
    } else if i == 2 || !exceptional(x, y) {
        [3, j]
    } else {
        [1, 4]
    };
    let increment = |axis: &Axis, k: u8| -> Q {
        (0..k)
            .map(|j| &axis.step * axis.ratio.pow(i32::from(j)))
            .sum()
    };
    let mut responses = std::collections::BTreeMap::new();
    for l in &left {
        for r in &right {
            let m = (exact(a) + increment(l, point[0]) + increment(r, point[1])).abs();
            if responses.insert(m, vec![l.clone(), r.clone()]).is_some() {
                return None;
            }
        }
    }
    Some(Joint {
        point: point.to_vec(),
        trials: 1,
        choices: 4,
        responses,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shorter_prefix_and_mutations() -> crate::Result<()> {
        // 3 x - 10 and x^2 - 8 agree in magnitude at x=1,2,3.
        // For a geometric grid use 3 x - 15 and x^2 - 13 at 1,2,4.
        let (mut r, mut axes) = recover(2, |i, k| {
            Some(if i == 0 {
                (3_i64 * (1 << k) - 15).unsigned_abs()
            } else {
                12
            })
        })
        .ok_or("fit")?;
        r.check(&axes).ok_or("invalid")?;
        assert_eq!(r.lines[0].len(), 3);
        assert_eq!(axes[0].ratio, exact(2));
        axes[0].ratio = exact(4);
        assert!(r.check(&axes).is_none());
        axes[0].ratio = exact(2);
        r.lines[0].pop();
        assert!(r.check(&axes).is_none());
        r.anchor = 0;
        assert!(r.check(&axes).is_none());
        assert!(recover(1, |_, _| Some(0)).is_none());
        Ok(())
    }
}

#[cfg(test)]
mod study {
    use super::*;

    #[test]
    fn rational_ratios_and_zero_crossings() -> crate::Result<()> {
        let mut total = 0;
        let mut extra = 0;
        let mut zeros = 0;
        for a in 1_i64..=16 {
            for d in -16_i64..=16 {
                for num in 1_i64..=6 {
                    for den in 1_i64..=6 {
                        if num_integer::gcd(num, den) != 1 {
                            continue;
                        }
                        let u = a * den * den;
                        let p = d * den * den;
                        let v = [
                            u,
                            u + p,
                            u + p + d * num * den,
                            u + p + d * num * den + d * num * num,
                        ];
                        let (r, axes) = recover(1, |_, k| Some(v[k as usize].unsigned_abs()))
                            .ok_or("fit failed")?;
                        r.check(&axes).ok_or("replay failed")?;
                        assert_eq!(axes[0].step, Q::from_integer(p.into()));
                        assert_eq!(
                            axes[0].ratio,
                            if d == 0 {
                                Q::one()
                            } else {
                                Q::new(num.into(), den.into())
                            }
                        );
                        total += 1;
                        extra += usize::from(r.lines[0].len() == 3);
                        zeros += usize::from(v.contains(&0));
                    }
                }
            }
        }
        println!("axes={total} extra={extra} zeros={zeros}");
        Ok(())
    }
}

#[cfg(test)]
mod combined {
    use super::*;
    #[test]
    fn probe_costs() -> crate::Result<()> {
        for dim in [2, 4, 6, 8] {
            for repeated in [false, true] {
                let mut stats = [0usize; 6];
                for seed in 0..32_i64 {
                    let anchor = 3 + seed % 8;
                    let params: Vec<_> = (0..dim)
                        .map(|i| {
                            let j = if repeated { 0 } else { i as i64 };
                            let step = 1 + (3 * seed + 5 * j) % 11;
                            let ratio = 1 + (seed + 3 * j + j * j) % 4;
                            (step, ratio)
                        })
                        .collect();
                    let readings = Readings {
                        anchor: anchor as u64,
                        lines: params
                            .iter()
                            .map(|(d, r)| vec![(anchor + d) as u64, (anchor + d + d * r) as u64])
                            .collect(),
                    };
                    let Some(probe) = design(&readings, 16) else {
                        stats[0] += 1;
                        continue;
                    };
                    let k = *probe.point.iter().max().ok_or("empty")? as usize;
                    stats[1] += usize::from(k <= 3);
                    stats[2] += usize::from(k <= 8);
                    stats[3] = stats[3].max(k);
                    stats[4] += probe.trials;
                    stats[5] += probe.choices;
                    let answer = anchor
                        + params
                            .iter()
                            .zip(&probe.point)
                            .map(|((d, r), &k)| (0..k).fold(0, |s, _| s * r + d))
                            .sum::<i64>();
                    let score = answer.unsigned_abs();
                    let axes = probe.select(score).ok_or("missing response")?;
                    readings
                        .check_joint(axes, &probe.point, score)
                        .ok_or("replay")?;
                    for (ax, &(d, r)) in axes.iter().zip(&params) {
                        assert_eq!(ax.step, exact(d as u64));
                        assert_eq!(ax.ratio, exact(r as u64));
                    }
                    if seed == 0 {
                        assert!(
                            readings
                                .check_joint(axes, &probe.point, score + 1)
                                .is_none()
                        );
                        assert!(readings.check_joint(axes, &vec![0; dim], score).is_none());
                    }
                }
                println!("dimension={dim} repeated={repeated} {stats:?}");
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod pairs {
    use super::*;
    use num_traits::ToPrimitive;
    #[test]
    fn exceptional_gap() -> crate::Result<()> {
        let data = Readings {
            anchor: 17 * 24,
            lines: vec![vec![24, 7 * 24]; 2],
        };
        let joint = pair(&data).ok_or("fourth step")?;
        assert_eq!(joint.point, [1, 4]);
        for (m, axes) in &joint.responses {
            assert!(m.is_integer());
            data.check_joint(axes, &joint.point, m.to_integer().to_u64().ok_or("range")?)
                .ok_or("replay")?;
            for i in 0..=3 {
                for j in 0..=3 {
                    let mut values = std::collections::BTreeSet::new();
                    for path in joint.responses.values() {
                        let mut sum = exact(data.anchor);
                        for (ax, k) in path.iter().zip([i, j]) {
                            for t in 0..k {
                                sum += &ax.step * ax.ratio.pow(t);
                            }
                        }
                        values.insert(sum.abs());
                    }
                    assert!(values.len() < 4);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn exhaustive_pairs() -> crate::Result<()> {
        let mut counts = [0_usize; 5];
        let mut zeros = 0;
        for a in 1..=8 {
            let mut rows = vec![];
            for x in 0..=8 {
                for y in 0..=8 {
                    if options(a, x, y).len() == 2 {
                        rows.push([x, y]);
                    }
                }
            }
            for &[x, y] in &rows {
                for &[z, w] in &rows {
                    let denom = |x: u64| if a > x { (a - x) * (a + x) } else { 1 };
                    let scale = denom(x) * denom(z);
                    let data = Readings {
                        anchor: a * scale,
                        lines: vec![vec![x * scale, y * scale], vec![z * scale, w * scale]],
                    };
                    let design = pair(&data).ok_or("no pair")?;
                    counts[*design.point.iter().max().ok_or("point")? as usize] += 1;
                    assert_eq!(design.responses.len(), 4);
                    for (m, axes) in &design.responses {
                        assert!(m.is_integer());
                        let score = m.to_integer().to_u64().ok_or("overflow")?;
                        zeros += usize::from(score == 0);
                        data.check_joint(axes, &design.point, score)
                            .ok_or("bad pair")?;
                    }
                }
            }
        }
        println!("pair counts={counts:?} zero replies={zeros}");
        Ok(())
    }
}
