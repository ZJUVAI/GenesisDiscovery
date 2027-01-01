//! Exhaust the reduced first-step tests from tools/v9/ORIGIN_POLES.md.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
use verify::wz::{Goal, Kernel, Proof};

fn q(n: i32) -> Q {
    Q::from_integer(n.into())
}

fn classify(a: i32, b: i32, ns: &[i32]) -> &'static str {
    if ns.len() > (2 * a + 2 * b) as usize {
        return "growth";
    }
    for (d, h, t, other) in [(a, 1, b, 2), (b, 2, a, 1)] {
        if d == 0 {
            continue;
        }
        // Remove the pole factor. Compute the value and first Taylor coefficient.
        let expand = |s: i32| {
            let x = q(s) / q(h);
            let mut f = Q::one();
            let mut g = Q::zero();
            for (&s, e) in
                ns.iter()
                    .map(|v| (v, 1))
                    .chain([(&(s * h), -d), (&other, -t), (&(-other), -t)])
            {
                let v = Q::one() + q(s) * &x;
                let u = v.pow(e);
                g = u.clone() * g + q(s * e) * v.pow(e - 1) * &f;
                f *= u;
            }
            (f.clone() / x.pow(3), g / x.pow(3) - q(3) * f / x.pow(4))
        };
        let (u, v) = expand(1);
        let (w, y) = expand(-1);
        if u.abs() != w.abs() {
            return "value";
        }
        if d >= 2 && v * w != y * u {
            return "derivative";
        }
    }
    "pass"
}
type Record = (i32, i32, Vec<i32>, String);
fn visit(a: i32, b: i32, remaining: i32, ns: &mut Vec<i32>, out: &mut Vec<Record>) {
    if remaining == 0 {
        if ns.iter().sum::<i32>() == 0 {
            out.push((a, b, ns.clone(), classify(a, b, ns).into()));
        }
        return;
    }
    for s in -6i32..=6 {
        if s == 0
            || s * s > remaining
            || (a > 0 && s.abs() == 1)
            || (b > 0 && s.abs() == 2)
            || ns.last().is_some_and(|&t| (s.abs(), s) < (t.abs(), t))
        {
            continue;
        }
        ns.push(s);
        visit(a, b, remaining - s * s, ns, out);
        ns.pop();
    }
}
fn check(goal: Goal, proof: Proof, mut claims: Vec<Record>) -> Option<()> {
    proof.check(&goal)?;
    let [pair] = proof.pairs.as_slice() else {
        return None;
    };
    if !matches!(
        pair.kernel,
        Kernel::Factorial {
            n: -1,
            k: 1,
            linear: false
        }
    ) {
        return None;
    }
    let mut expected = vec![];
    for b in 0..=5 {
        for a in 0..=if b == 0 { 3 } else { 1 } {
            if a + b > 0 {
                visit(a, b, 2 * a + 8 * b, &mut vec![], &mut expected);
            }
        }
    }
    expected.sort();
    claims.sort();
    (expected == claims).then_some(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (g, p, claims) = serde_json::from_str(&line?)?;
        println!("{}", check(g, p, claims).is_some());
    }
    Ok(())
}
