//! Eliminate columns of affine inequalities while tracking nonnegative multipliers.
use num_integer::Integer;
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
type Row = Vec<i128>;

fn combine(a: &Row, b: &Row, col: usize) -> Option<Row> {
    let g = a[col].gcd(&b[col]);
    let x = b[col].checked_neg()? / g;
    let y = a[col] / g;
    let mut out: Row = a
        .iter()
        .zip(b)
        .map(|(&u, &v)| u.checked_mul(x)?.checked_add(v.checked_mul(y)?))
        .collect::<Option<_>>()?;
    if out.contains(&i128::MIN) {
        return None;
    }
    let d = out.iter().fold(0i128, |g, t| g.gcd(t)).max(1);
    for t in &mut out {
        *t /= d;
    }
    Some(out)
}

fn solve(rows: Vec<Vec<i64>>, goal: Vec<i64>) -> Option<Vec<i64>> {
    let width = goal.len();
    if !(2..=24).contains(&width) || rows.len() > 64 || rows.iter().any(|r| r.len() != width) {
        return None;
    }
    let n = rows.len() + 2;
    let mut unit = vec![0; width];
    unit[0] = 1;
    let mut active = vec![];
    for (i, r) in rows.into_iter().chain([unit, goal]).enumerate() {
        let mut v: Row = r
            .into_iter()
            .map(|x| if i + 1 == n { -i128::from(x) } else { x.into() })
            .collect();
        v.resize(width + n, 0);
        v[width + i] = 1;
        active.push(v);
    }
    let mut cols: Vec<_> = (0..width).collect();
    while !cols.is_empty() {
        let i = *cols.iter().min_by_key(|&&i| {
            active.iter().filter(|r| r[i] > 0).count() * active.iter().filter(|r| r[i] < 0).count()
        })?;
        cols.retain(|&j| j != i);
        let mut next = BTreeMap::new();
        let mut add = |v: Row| {
            let g = v[..width].iter().fold(0i128, |g, x| g.gcd(x)).max(1);
            let dir: Row = v[..width].iter().map(|t| t / g).collect();
            next.entry((dir, v[width + n - 1] > 0)).or_insert(v);
        };
        let neg: Vec<_> = active.iter().filter(|r| r[i] < 0).collect();
        if neg.len() * active.iter().filter(|r| r[i] > 0).count() > 50000 {
            return None;
        }
        for row in &active {
            if row[i] == 0 {
                add(row.clone());
            }
            if row[i] > 0 {
                for other in &neg {
                    add(combine(row, other, i)?);
                }
            }
        }
        if next.len() > 4096 {
            return None;
        }
        active = next.into_values().collect();
    }
    let proof = active.iter().find(|r| r[width + n - 1] > 0)?;
    proof[width..]
        .iter()
        .map(|&x| i64::try_from(x).ok())
        .collect()
}
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
type Half = (Row, bool);

// A strict final row asks for a violation. Undo elimination in reverse order.
fn counter(rows: Vec<Vec<i64>>, goal: Vec<i64>) -> Option<Vec<Q>> {
    let w = goal.len();
    if !(2..=24).contains(&w) || rows.len() > 64 || rows.iter().any(|r| r.len() != w) {
        return None;
    }
    let mut active: Vec<Half> = rows
        .into_iter()
        .map(|row| (row.into_iter().map(i128::from).collect(), false))
        .collect();
    active.push((goal.into_iter().map(|t| -i128::from(t)).collect(), true));
    let mut history = Vec::new();
    for i in (1..w).rev() {
        let mut next = BTreeMap::new();
        let neg: Vec<_> = active.iter().filter(|(v, _)| v[i] < 0).collect();
        if neg.len() * active.iter().filter(|(v, _)| v[i] > 0).count() > 50000 {
            return None;
        }
        for (v, s) in &active {
            let mut add = |v: Row, strict: bool| {
                next.entry(v)
                    .and_modify(|old: &mut bool| *old |= strict)
                    .or_insert(strict);
            };
            if v[i] == 0 {
                add(v.clone(), *s);
            }
            if v[i] > 0 {
                for (other, t) in &neg {
                    add(combine(v, other, i)?, *s || *t);
                }
            }
        }
        if next.len() > 4096 {
            return None;
        }
        history.push(active);
        active = next.into_iter().collect();
    }
    if active.iter().any(|(v, s)| v[0] < 0 || (*s && v[0] == 0)) {
        return None;
    }
    let mut point = vec![Q::one()];
    for constraints in history.into_iter().rev() {
        let i = point.len();
        let mut lower = None;
        let mut upper = None;
        for (v, _) in constraints {
            if v[i] == 0 {
                continue;
            }
            let offset = v
                .iter()
                .zip(&point)
                .map(|(&a, b)| b * Q::from_integer(a.into()))
                .sum::<Q>();
            let y = -offset / Q::from_integer(v[i].into());
            if v[i] > 0 && lower.as_ref().is_none_or(|a| &y > a) {
                lower = Some(y);
            } else if v[i] < 0 && upper.as_ref().is_none_or(|a| &y < a) {
                upper = Some(y);
            }
        }
        point.push(match (lower, upper) {
            (Some(a), Some(b)) => (a + b) / Q::from_integer(2.into()),
            (Some(a), None) => a + Q::one(),
            (None, Some(b)) => b - Q::one(),
            _ => Q::zero(),
        });
    }
    Some(point.split_off(1))
}
#[path = "affine_cone/compose.rs"]
mod compose;
#[path = "affine_cone/embed.rs"]
mod embed;
#[path = "affine_cone/reduce.rs"]
mod reduce;
#[path = "affine_cone/simplex.rs"]
mod simplex;
fn main() -> discover::Result<()> {
    let mode = std::env::args().nth(1);
    if matches!(
        mode.as_deref(),
        Some("compose" | "learn" | "defer" | "prefer")
    ) {
        let mut lines = io::stdin().lock().lines();
        let mut memory =
            compose::Memory::new(serde_json::from_str(&lines.next().ok_or("missing rows")??)?)
                .ok_or("invalid input")?;
        for line in lines {
            let line = line?;
            if mode.as_deref() != Some("compose") {
                let (goal, prior, extract) = serde_json::from_str(&line)?;
                println!(
                    "{}",
                    serde_json::to_string(&memory.learn(
                        goal,
                        prior,
                        extract,
                        matches!(mode.as_deref(), Some("defer" | "prefer")),
                        mode.as_deref() == Some("prefer")
                    ))?
                );
                continue;
            }
            let (goal, prior, pairs) = serde_json::from_str(&line)?;
            println!(
                "{}",
                serde_json::to_string(&memory.query(goal, prior, pairs))?
            );
        }
        return Ok(());
    }
    for line in io::stdin().lock().lines() {
        let line = line?;
        if mode.as_deref() == Some("reduce") {
            let (parents, test, restrict) = serde_json::from_str(&line)?;
            println!(
                "{}",
                serde_json::to_string(&reduce::solve(parents, test, restrict))?
            );
            continue;
        }
        if matches!(mode.as_deref(), Some("embed" | "refit")) {
            let (template, query) = serde_json::from_str(&line)?;
            println!(
                "{}",
                serde_json::to_string(&embed::solve(
                    template,
                    query,
                    mode.as_deref() == Some("refit")
                ))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("simplex") {
            let (a, b, prior) = serde_json::from_str(&line)?;
            println!("{}", serde_json::to_string(&simplex::search(a, b, prior))?);
            continue;
        }
        let (a, b) = serde_json::from_str(&line)?;
        if std::env::args().nth(1).as_deref() == Some("counter") {
            println!("{}", serde_json::to_string(&counter(a, b))?);
        } else {
            println!("{}", serde_json::to_string(&solve(a, b))?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn distinguish_boundary_and_violation() -> Result<(), String> {
        let rows = vec![vec![0, 1, -1], vec![0, 0, 1]];
        let valid = vec![0, 1, 0];
        assert!(solve(rows.clone(), valid.clone()).is_some());
        assert!(counter(rows.clone(), valid).is_none());
        let false_goal = vec![-1, 1, 0];
        assert!(solve(rows.clone(), false_goal.clone()).is_none());
        let point = counter(rows, false_goal).ok_or("missing point")?;
        assert!(point[0] < Q::one() && point[0] >= point[1] && point[1] >= Q::zero());
        Ok(())
    }
    #[test]
    fn exact_pair_with_unequal_weights() -> Result<(), String> {
        let mut m = compose::Memory::new(vec![vec![0, 2, 0], vec![0, 0, 3]]).ok_or("memory")?;
        let (w, pivots, hit, _) = m
            .learn(vec![0, 1, 1], vec![], false, true, true)
            .ok_or("proof")?;
        assert_eq!((w, pivots, hit), (vec![3, 2, 0, 6], 0, true));
        assert!(
            m.learn(vec![0, -1, -1], vec![], false, true, true)
                .is_none()
        );
        Ok(())
    }
    #[test]
    fn no_malformed_rows() {
        assert!(compose::Memory::new(vec![vec![1, 0], vec![2]]).is_none());
        assert!(solve(vec![vec![1, 0]], vec![1]).is_none());
        assert!(counter(vec![vec![0]], vec![1, 2]).is_none());
        assert!(simplex::search(vec![vec![0, 1]], vec![1, 2], vec![0]).is_none());
    }
}
