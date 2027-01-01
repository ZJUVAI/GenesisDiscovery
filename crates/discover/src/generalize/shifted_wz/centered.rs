//! Learn the next weight by cancelling the highest term and one root.
use super::{Q, q};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use verify::shifted_wz::centered::{Step, Task};

fn multiply(p: &mut Vec<BigInt>, a: i64, b: i64) {
    p.push(BigInt::zero());
    for i in (1..p.len()).rev() {
        p[i] = &p[i] * a + &p[i - 1] * b;
    }
    p[0] *= a;
}
fn column(n: i64, j: i64, d: i64) -> Vec<Q> {
    let mut p = vec![BigInt::one()];
    for i in 0..j {
        multiply(&mut p, n + i, j);
    }
    for _ in 0..2 {
        multiply(&mut p, -n, 1);
    }
    for _ in 0..d {
        multiply(&mut p, 1, 2);
    }
    // The second term is the negative reflection of the first.
    p.into_iter()
        .step_by(2)
        .map(|v| Q::from_integer(v * 2))
        .collect()
}
fn next(task: &Task, n: i64, prev: &[Q]) -> Option<Step> {
    let j = i64::from(task.factor);
    let m = j / 2;
    let low = column(n, j, (j + 1) % 2);
    let high = column(n, j, (j + 1) % 2 + 2);
    let mut target = vec![q(0); prev.len() + 2];
    for (i, v) in prev.iter().enumerate() {
        target[i] += v * q(n.pow(4));
        target[i + 1] -= v * q(2 * n * n);
        target[i + 2] += v;
    }
    target[0] -= q((2 - j * j) * n * n);
    target[1] += q(1);
    let top = if n == m + 1 {
        if !target.last()?.is_zero() || !high.last()?.is_zero() {
            return None;
        }
        task.free.clone()
    } else {
        -target.last()? / high.last()?
    };
    for (u, v) in target.iter_mut().zip(high) {
        *u += v * &top;
    }
    let root = q(n * n) / q(j * j);
    let eval = |p: &[Q]| p.iter().rev().fold(q(0), |v, c| v * &root + c);
    let divisor = eval(&low);
    if divisor.is_zero() {
        return None;
    }
    let bottom = -eval(&target) / divisor;
    for (u, v) in target.iter_mut().zip(low) {
        *u += v * &bottom;
    }
    let mut weight = Vec::new();
    let mut last = q(0);
    for c in target.iter().take(prev.len()) {
        last = (c + last * q(n * n * j * j)) / q(n.pow(4));
        weight.push(last.clone());
    }
    Some(Step {
        weight,
        flux: [bottom, top],
    })
}
pub fn generate(task: &Task) -> Option<Vec<Step>> {
    if !task.valid() {
        return None;
    }
    let mut out = Vec::new();
    let mut prev = vec![q(0); usize::from(task.factor / 2) + 1];
    for n in 1..=i64::from(task.count) {
        let step = next(task, n, &prev)?;
        prev.clone_from(&step.weight);
        out.push(step);
    }
    Some(out)
}

/// Choose the unique free coefficient that cancels the upper boundary.
pub fn coefficient(factor: u8, count: u8) -> Option<Q> {
    let task = Task {
        factor,
        count,
        free: q(0),
    };
    if !task.valid() || count <= factor / 2 {
        return None;
    }
    let j = i64::from(factor);
    let m = j / 2;
    let prefix = generate(&Task {
        count: factor / 2,
        ..task.clone()
    })?;
    // Compute the coefficient of x^(4m+1) after multiplying by D_m.
    let mut constant = q(0);
    for (i, step) in prefix.iter().enumerate() {
        let n = i as i64 + 1;
        let mut p = vec![BigInt::one()];
        for t in 1..n {
            multiply(&mut p, t * t, t * j);
            multiply(&mut p, t * t, -t * j);
        }
        for h in 0..j {
            multiply(&mut p, -n - h, j);
        }
        for _ in 0..2 {
            multiply(&mut p, n, 1);
        }
        for t in n + 1..=m {
            for _ in 0..2 {
                multiply(&mut p, -t, 1);
                multiply(&mut p, t, 1);
            }
        }
        for _ in 0..(j + 1) % 2 {
            multiply(&mut p, -1, 2);
        }
        for (i, v) in step.flux.iter().enumerate() {
            if i != 0 {
                multiply(&mut p, -1, 2);
                multiply(&mut p, -1, 2);
            }
            if let Some(c) = p.get((4 * m + 1) as usize) {
                constant += v * c;
            }
        }
    }
    let leading = (1..=m).fold(
        q(j).pow(j as i32) * q(2).pow((2 * m + 3 - j) as i32),
        |a, i| a * q(-j * j * i * i),
    );
    Some(-constant / leading)
}
pub fn normalized(factor: u8, count: u8) -> Option<(Task, Vec<Step>)> {
    let task = Task {
        factor,
        count,
        free: coefficient(factor, count)?,
    };
    let steps = generate(&task)?;
    Some((task, steps))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn upper_boundary() -> Result<(), &'static str> {
        for j in 2..=7 {
            let (task, steps) = normalized(j, 8).ok_or("normalization")?;
            verify::shifted_wz::centered::check_sum(&task, &steps).ok_or("upper limit")?;
            let changed = Task {
                free: &task.free + q(1),
                ..task
            };
            let other = generate(&changed).ok_or("other solution")?;
            changed.check(&other).ok_or("finite identity")?;
            assert!(verify::shifted_wz::centered::check_sum(&changed, &other).is_none());
        }
        Ok(())
    }
    #[test]
    fn singular_step() -> Result<(), &'static str> {
        for factor in [2, 3, 4, 7, 10] {
            let mut task = Task {
                factor,
                count: 8,
                free: q(2) / q(3),
            };
            let mut steps = generate(&task).ok_or("generation")?;
            task.check(&steps).ok_or("difference")?;
            task.free = q(0);
            assert!(task.check(&steps).is_none());
            task.free = q(2) / q(3);
            steps[1].weight[0] += q(1);
            assert!(task.check(&steps).is_none());
        }
        Ok(())
    }
}
