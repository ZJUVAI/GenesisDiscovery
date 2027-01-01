//! Enumerate independent initial terms, then fold them into the target matrix.
use super::*;
use std::collections::BTreeSet;

fn fold(x: i64, y: i64, z: i64, [c, u, v]: [i64; 3], [a, b, d, e]: Mat) -> Mat {
    // Given F'=c+u/(v+tail), recover F=x+y/(z+tail).
    let (p, q) = (a - c * d, b - c * e);
    let (r, s) = (u * d + (z - v) * p, u * e + (z - v) * q);
    let m = [x * r + y * p, x * s + y * q, r, s];
    let g = m.into_iter().fold(0, gcd);
    let sign = if m.iter().copied().find(|&t| t != 0).is_some_and(|t| t < 0) {
        -1
    } else {
        1
    };
    m.map(|t| sign * t / g)
}

pub fn run(name: &str) -> Vec<Hit> {
    let (aa, bb, _) = domain("d0", name);
    let t = Target::new(name, 550);
    let table = Lookup::build(&t, 6);
    let mut rows = BTreeSet::new();
    let mut tested = 0;
    let mut poles = 0;
    for a in &aa {
        for b in &bb {
            if (1..=31).any(|n| poly(b, n) == 0) {
                continue;
            }
            let (mut p, mut q) = (I::zero(), I::from(1));
            for n in (2..=31).rev() {
                (p, q) = (&q * poly(b, n), p + q * poly(a, n));
            }
            // p/q is the tail B(2)/(A(2)+...).
            let mut candidates = BTreeSet::new();
            for v in -2..=2i64 {
                let denom = &q * v + &p;
                for u in [-2i64, -1, 1, 2] {
                    for c in -2..=2i64 {
                        tested += 1;
                        if denom.is_zero() {
                            poles += 1;
                            continue;
                        }
                        let key = ((&denom * c + &q * u) * KEY / &denom)
                            .to_i64()
                            .unwrap_or_default();
                        table.visit(key, |m| {
                            let result = fold(poly(a, 0), poly(b, 1), poly(a, 1), [c, u, v], m);
                            candidates.insert((result, [c, u, v], m));
                        });
                    }
                }
            }
            if !candidates.is_empty() {
                let (x, y) = exact(a, b, 1000);
                for (m, initial, original) in candidates {
                    let [c, u, v] = initial;
                    let diff = &x - &y * poly(a, 0);
                    let den = &diff * (v - poly(a, 1)) + &y * poly(b, 1);
                    let num = &den * c + diff * u;
                    if t.matches(m, &x, &y, 100) && t.matches(original, &num, &den, 100) {
                        eprintln!(
                            "{}",
                            serde_json::json!({"A":a,"B":b,"initial":initial,"original":original,"folded":m})
                        );
                        rows.insert((name.to_string(), a.clone(), b.clone(), m));
                    }
                }
            }
        }
    }
    eprintln!(
        "{}",
        serde_json::json!({"tested":tested,"poles":poles,"unique":rows.len()})
    );
    rows.into_iter().collect()
}
