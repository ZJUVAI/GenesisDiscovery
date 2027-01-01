//! Compare the first two rational differences by division at each pole.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
use verify::{shifted_wz as sw, wz};
type Record = (i32, i32, Vec<i32>, i32, String);
fn times(p: &mut Vec<Z>, a: i32, b: i32) {
    p.push(Z::zero());
    for i in (1..p.len()).rev() {
        p[i] = &p[i] * a + &p[i - 1] * b;
    }
    p[0] *= a;
}
fn shift(p: &[Z], x: i32) -> Vec<Z> {
    let mut out = vec![Z::zero()];
    for c in p.iter().rev() {
        times(&mut out, x, 1);
        out[0] += c;
    }
    out
}
fn compatible(a: i32, b: i32, js: &[i32], s: i32, n: i32) -> bool {
    // Work in y=2x. Constants multiplying the whole fraction have no effect.
    let mut p = vec![Z::one()];
    let mut q = vec![Z::zero(); 3];
    q.push(Z::one());
    for i in 1..=n {
        for t in [-2 * i, 2 * i] {
            for &j in js {
                times(&mut p, t, j);
            }
            for _ in 0..a {
                times(&mut q, t, 1);
            }
            for _ in 0..b {
                times(&mut q, t, 2);
            }
        }
    }
    let mut sums = BTreeMap::<(i32, usize), Q>::new();
    for x in [-4i32, -2, -1, 0, 1, 2, 4] {
        let den = shift(&q, x);
        let Some(r) = den.iter().position(|v| !v.is_zero()) else {
            return false;
        };
        if r == 0 {
            continue;
        }
        let num = shift(&p, x);
        let mut c = Vec::<Q>::new();
        for i in 0..r {
            let mut v = Q::from_integer(num.get(i).cloned().unwrap_or_default());
            for (j, y) in c.iter().enumerate() {
                if let Some(u) = den.get(r + i - j) {
                    v -= y * u;
                }
            }
            v /= &den[r];
            if x != 0 || r - i != 3 {
                let t = if x.div_euclid(2) % 2 == 0 { 1 } else { s };
                *sums.entry((x.rem_euclid(2), r - i)).or_default() += &v * Z::from(t);
            }
            c.push(v);
        }
    }
    sums.values().all(Zero::is_zero)
}
fn visit(a: i32, b: i32, js: &mut Vec<i32>, out: &mut Vec<Record>) {
    for s in [1, -1] {
        let status = if js.iter().map(|i| i * i).sum::<i32>() == a + 4 * b {
            "regular"
        } else if !compatible(a, b, js, s, 1) {
            "first"
        } else if !compatible(a, b, js, s, 2) {
            "second"
        } else if js.is_empty() {
            "parent"
        } else if a == 2 && b == 0 && js.len() == 1 && s == 1 {
            "joint"
        } else {
            "unclassified"
        };
        out.push((a, b, js.clone(), s, status.into()));
    }
    if js.len() < 3 && (js.len() as i32) < a + b - 1 {
        for j in js.last().copied().unwrap_or(if b == 0 { 2 } else { 3 })..=6 {
            js.push(j);
            visit(a, b, js, out);
            js.pop();
        }
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut expected = vec![];
    for a in 1..=5 {
        for b in 0..=4 {
            visit(a, b, &mut vec![], &mut expected);
        }
    }
    expected.sort();
    for line in io::stdin().lock().lines() {
        let (g, p, h, w, mut rows): (wz::Goal, wz::Proof, sw::Goal, sw::Proof, Vec<Record>) =
            serde_json::from_str(&line?)?;
        rows.sort();
        println!(
            "{}",
            rows == expected
                && p.check(&g).is_some()
                && w.check(&h).is_some()
                && w.kernel == sw::Kernel::Square
                && matches!(
                    p.pairs.as_slice(),
                    [wz::Pair {
                        kernel: wz::Kernel::Factorial {
                            n: -1,
                            k: 1,
                            linear: false
                        },
                        ..
                    }]
                )
        );
    }
    Ok(())
}
