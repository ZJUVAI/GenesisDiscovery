//! Compare every pair directly after fixing the only possible reflection.
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::io::{self, BufRead};
use verify::UniPoly as P;
type Step = [P; 2];
type Hit = (usize, usize, Q, Q, Q);
fn check((steps, proposed): (Vec<Step>, Vec<Hit>)) -> Option<bool> {
    if steps.len() > 256 {
        return None;
    }
    for pair in &steps {
        let d = pair[0].degree();
        if !(1..=12).contains(&d)
            || pair.iter().any(|p| {
                p.degree() != d
                    || p.coeffs[d].is_zero()
                    || p.coeffs
                        .iter()
                        .any(|v| v.numer().bits() > 256 || v.denom().bits() > 256)
            })
        {
            return None;
        }
    }
    let mut claims = proposed.into_iter();
    for (j, b) in steps.iter().enumerate() {
        for (i, a) in steps[..=j].iter().enumerate() {
            let d = a[0].degree();
            if b[0].degree() != d {
                continue;
            }
            let scalar = |k: usize| {
                let v = &a[k].coeffs[d] / &b[k].coeffs[d];
                if d.is_multiple_of(2) { v } else { -v }
            };
            let h = -(&a[0].coeffs[d - 1] / &a[0].coeffs[d]
                + &b[0].coeffs[d - 1] / &b[0].coeffs[d])
                / Q::from_integer(d.into());
            let factors = [scalar(0), scalar(1)];
            if (0..2).all(|k| {
                (0..=d as i64).all(|x| {
                    a[k].eval_i64(x)
                        == &factors[k] * b[k].eval(&(&h - Q::from_integer((x + k as i64).into())))
                })
            }) {
                let [u, v] = factors;
                if claims.next()? != (i, j, h, u, v) {
                    return None;
                }
            }
        }
    }
    claims.next().is_none().then_some(true)
}
// Check divisibility in the actual convolution indices, including the previous step.
fn partner((a, (b, h)): (Step, (Step, i64))) -> Option<i64> {
    let d = a[0].degree();
    if !(1..=12).contains(&d)
        || !(-24..=-1).contains(&h)
        || a.iter().chain(&b).any(|p| {
            p.degree() != d
                || p.coeffs[d].is_zero()
                || p.coeffs
                    .iter()
                    .any(|x| x.numer().bits() > 512 || x.denom().bits() > 512)
        })
    {
        return None;
    }
    let scale = if d.is_multiple_of(2) {
        Q::from_integer(1.into())
    } else {
        Q::from_integer((-1).into())
    };
    for p in &b {
        let positive = p.scale(&p.coeffs[d].recip());
        if !positive.is_positive_from(1) {
            return None;
        }
    }
    for i in 0..=d as i64 {
        let j = h + 1 - i;
        if a[1].eval_i64(i - 1) != &scale * b[1].eval_i64(j - 1)
            || a[0].eval_i64(i) != &scale * b[0].eval_i64(j - 1)
        {
            return None;
        }
    }
    let bound = (1..=32).find(|&n| {
        a.iter()
            .all(|p| p.scale(&p.coeffs[d].recip()).is_positive_from(n))
    })?;
    Some(
        (1..bound)
            .rev()
            .find(|&j| a.iter().any(|p| p.eval_i64(j).is_zero()))
            .map_or(1, |j| j + 1),
    )
}
// Evaluate the cleared identity at negative indices. For a failed fit,
// the two zeros of the requested denominator must force inconsistent scales.
fn cancel((task, cert): ([i64; 4], Option<(Q, P)>)) -> Option<bool> {
    let [d, s, a, b] = task;
    if !(2..=12).contains(&d)
        || !(2..=20).contains(&s)
        || !(1..=24).contains(&a)
        || !(1..=24).contains(&b)
    {
        return None;
    }
    let num = |n: i64| Q::from_integer(n.into());
    let Some((scale, p)) = cert else {
        let left = num(a - s * b).pow(d as i32);
        let right = num(-b).pow(d as i32);
        return (left != right || left.is_zero()).then_some(true);
    };
    if p.coeffs.len() > d as usize
        || p.coeffs
            .iter()
            .chain([&scale])
            .any(|v| v.numer().bits() > 512 || v.denom().bits() > 512)
    {
        return None;
    }
    for n in -d - 2..0 {
        let x = num(a * n + b);
        let y = num(a * (n + 1) + b);
        if &scale * num(s * n + 1).pow(d as i32) * &y
            != num(1) + p.eval_i64(n) * &x * &y + &scale * num(n + 1).pow(d as i32) * x
        {
            return None;
        }
    }
    Some(true)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--cancel") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(cancel))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--partner") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(partner))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        );
    }
    Ok(())
}
