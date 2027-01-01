//! Independent exact existence checks on bounded, external finite tasks.
use serde::Deserialize;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

#[derive(Deserialize)]
pub enum Goal {
    Reset(Vec<[usize; 2]>, usize),
    Fractions(i64, i64),
    Queens(usize, Vec<[usize; 2]>),
    Difference(usize, usize),
    Norm(i64, i64),
    Dice(Vec<i64>, Vec<i64>, i64, i64, i64),
    Change(i64, i64, i64),
    Matrix(i64, i64),
    Coloring(usize, Vec<[usize; 2]>),
    Separator(Vec<[i64; 3]>),
    Diagram(usize),
    Prefix(Vec<i64>),
}

fn between(v: &[i64], lo: i64, hi: i64) -> bool {
    v.iter().all(|&x| (lo..=hi).contains(&x))
}

impl Goal {
    pub fn accepts(&self, x: &[i64]) -> bool {
        if x.is_empty() || x.len() > 32 || !between(x, -128, 128) {
            return false;
        }
        match self {
            Self::Reset(t, n) => {
                if !(2..=16).contains(&t.len())
                    || x.len() != *n
                    || !between(x, 0, 1)
                    || t.iter().flatten().any(|&j| j >= t.len())
                {
                    return false;
                }
                let mut images: BTreeSet<_> = (0..t.len()).collect();
                for &c in x {
                    images = images.into_iter().map(|i| t[i][c as usize]).collect();
                }
                images.len() == 1
            }
            Self::Fractions(p, q) => {
                if x.len() != 4
                    || !between(x, 2, 18)
                    || x.windows(2).any(|w| w[0] >= w[1])
                    || *q <= 0
                {
                    return false;
                }
                let denom: i128 = x.iter().map(|&v| i128::from(v)).product();
                let sum: i128 = x.iter().map(|&v| denom / i128::from(v)).sum();
                sum * i128::from(*q) == denom * i128::from(*p)
            }
            Self::Queens(n, blocked) => {
                if *n != x.len()
                    || !between(x, 0, *n as i64 - 1)
                    || blocked
                        .iter()
                        .any(|&[i, j]| i >= *n || j >= *n || x[i] == j as i64)
                {
                    return false;
                }
                [0, -1, 1].iter().all(|s| {
                    x.iter()
                        .enumerate()
                        .map(|(i, &v)| v + s * i as i64)
                        .collect::<BTreeSet<_>>()
                        .len()
                        == *n
                })
            }
            Self::Difference(n, k) => {
                if !(2..=64).contains(n)
                    || x.len() != *k
                    || x[0] != 0
                    || !between(x, 0, *n as i64 - 1)
                    || x.windows(2).any(|w| w[0] >= w[1])
                {
                    return false;
                }
                let residues: BTreeSet<_> = x.iter().copied().collect();
                (1..*n as i64).all(|d| x.iter().any(|v| residues.contains(&((v + d) % *n as i64))))
            }
            Self::Norm(d, target) => {
                matches!(x,[a,b] if (2..=100).contains(d) && between(x,1,60) && a*a-d*b*b==*target)
            }
            Self::Dice(a, b, s, u, v) => {
                if a.len() != 5
                    || b.len() != 5
                    || x.len() != 5
                    || !between(x, 1, 10)
                    || x.windows(2).any(|w| w[0] > w[1])
                    || !between(a, 1, 10)
                    || !between(b, 1, 10)
                    || !between(&[*u, *v], 0, 25)
                {
                    return false;
                }
                let wins = |p: &[i64], q: &[i64]| {
                    p.iter()
                        .map(|i| q.iter().filter(|j| i > *j).count() as i64)
                        .sum::<i64>()
                };
                x.iter().sum::<i64>() == *s && wins(x, a) >= *u && wins(b, x) >= *v
            }
            Self::Change(a, b, t) => {
                if x.len() != 3
                    || !between(x, 0, 15)
                    || !(2..=60).contains(a)
                    || b <= a
                    || *b > 100
                    || !(1..=256).contains(t)
                {
                    return false;
                }
                let mut left = *t;
                let mut used = 0;
                for coin in [*b, *a, 1] {
                    while left >= coin {
                        used += 1;
                        left -= coin;
                    }
                }
                x[0] + a * x[1] + b * x[2] == *t && x.iter().sum::<i64>() < used
            }
            Self::Matrix(s, p) => {
                if !between(x, -4, 4) {
                    return false;
                }
                let [a, b, c, d] = x else {
                    return false;
                };
                [0, 1, -1].iter().all(|&t| {
                    i128::from((t - a) * (t - d) - b * c)
                        == i128::from(t * t) - i128::from(t) * i128::from(*s) + i128::from(*p)
                })
            }
            Self::Coloring(n, edges) => {
                x.len() == *n
                    && x[0] == 0
                    && between(x, 0, 2)
                    && edges.iter().all(|&[i, j]| i < *n && j < *n && x[i] != x[j])
            }
            Self::Separator(points) => {
                if x.len() != 3 || !between(x, -7, 7) || points.is_empty() || points.len() > 64 {
                    return false;
                }
                points.iter().all(|&[a, b, label]| {
                    matches!(label, -1 | 1)
                        && i128::from(label)
                            * (i128::from(a) * i128::from(x[0])
                                + i128::from(b) * i128::from(x[1])
                                + i128::from(x[2]))
                            > 0
                })
            }
            Self::Diagram(n) => {
                if *n != x.len()
                    || !between(x, 0, *n as i64)
                    || x.iter().sum::<i64>() != *n as i64
                    || x.windows(2).any(|p| p[0] < p[1])
                {
                    return false;
                }
                x.iter()
                    .enumerate()
                    .all(|(j, &v)| x.iter().filter(|&&y| y > j as i64).count() == v as usize)
            }
            Self::Prefix(w) => {
                if x.len() != w.len()
                    || !(2..=12).contains(&w.len())
                    || !between(x, 1, w.len() as i64 - 1)
                    || !between(w, 1, 1000)
                    || x.windows(2).any(|p| p[0] > p[1])
                {
                    return false;
                }
                let mut open = 1;
                let mut depth = 0;
                for &v in x {
                    open = (open << (v - depth)) - 1;
                    if open < 0 {
                        return false;
                    }
                    depth = v;
                }
                let mut h: BinaryHeap<_> = w.iter().copied().map(Reverse).collect();
                let mut best = 0;
                while h.len() > 1 {
                    let (Some(Reverse(a)), Some(Reverse(b))) = (h.pop(), h.pop()) else {
                        return false;
                    };
                    best += a + b;
                    h.push(Reverse(a + b));
                }
                x.iter().zip(w).map(|(a, b)| a * b).sum::<i64>() == best
            }
        }
    }
}
