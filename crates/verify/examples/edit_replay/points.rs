//! Exact polynomial identity on the triangular integer grid. Both
//! sides have total degree at most five. Overflow means unknown.
use super::Q;
use num_traits::ToPrimitive;
use verify::families::Goal;

fn evaluate(c: &[i128], x: i128, y: i128) -> Option<i128> {
    let mut sum = 0i128;
    let mut it = c.iter();
    for d in 0..=5 {
        for i in 0..=d {
            let Some(&a) = it.next() else {
                return Some(sum);
            };
            sum = sum.checked_add(a.checked_mul(x.pow(i) * y.pow(d - i))?)?;
        }
    }
    it.next().is_none().then_some(sum)
}

fn at(c: &[i32], x: i128, y: i128) -> Option<i128> {
    if c.len() > 3 {
        return None;
    }
    let w = |i: usize| i128::from(c.get(i).copied().unwrap_or_default());
    Some(w(0) + w(1) * y + w(2) * x)
}

// Assign the first r rows to a subset of r columns. Each previously
// assigned column above j makes one inversion with the new column.
fn det(a: &[Vec<Vec<i32>>], x: i128, y: i128) -> Option<i128> {
    let n = a.len();
    if !(1..=5).contains(&n) || a.iter().any(|r| r.len() != n) {
        return None;
    }
    let mut dp = [0i128; 32];
    dp[0] = 1;
    for mask in 0usize..(1 << n) - 1 {
        let row = &a[mask.count_ones() as usize];
        for (j, c) in row.iter().enumerate() {
            if mask & (1 << j) != 0 {
                continue;
            }
            let sign = if (mask >> (j + 1)).count_ones() % 2 == 0 {
                1
            } else {
                -1
            };
            let term = dp[mask].checked_mul(sign * at(c, x, y)?)?;
            let next = mask | (1 << j);
            dp[next] = dp[next].checked_add(term)?;
        }
    }
    Some(dp[(1 << n) - 1])
}

fn apply(start: usize, end: usize, ops: &[(bool, Vec<i32>)], x: i128, y: i128) -> Option<i128> {
    if start > 10 || end > 16 || ops.len() > 5 {
        return None;
    }
    let mut row = [0i128; 17];
    row[start] = 1;
    for (step, (diff, c)) in ops.iter().enumerate() {
        let mut next = [0i128; 17];
        let weight = at(c, x, y)?;
        for j in 0..=start + step {
            next[j] = next[j].checked_add(row[j].checked_mul(weight)?)?;
            if *diff {
                if j > 0 {
                    next[j - 1] = next[j - 1].checked_add(row[j].checked_mul(j as i128)?)?;
                }
            } else {
                next[j + 1] = next[j + 1].checked_add(row[j])?;
            }
        }
        row = next;
    }
    Some(row[end])
}

pub(super) fn check(goal: &Goal, answer: &[Q]) -> Option<bool> {
    let c = answer
        .iter()
        .map(|v| {
            if v.is_integer() {
                v.numer().to_i128()
            } else {
                None
            }
        })
        .collect::<Option<Vec<_>>>()?;
    // Each entry is affine. A determinant multiplies at most five
    // entries. Each operator adds at most one to the parameter degree.
    for x in 0..=5 {
        for y in 0..=5 - x {
            let value = match goal {
                Goal::Determinant(a) => det(a, x, y)?,
                Goal::Operators(s, t, a) => apply(*s, *t, a, x, y)?,
                _ => return None,
            };
            if value != evaluate(&c, x, y)? {
                return Some(false);
            }
        }
    }
    Some(true)
}
