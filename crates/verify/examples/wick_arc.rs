//! Check the orders of polynomial coordinates and every Wick identity.
use std::io::{self, BufRead};
type P = [i128; 4];
fn pf(nodes: &[usize], w: &[P; 64]) -> P {
    let Some((&last, rest)) = nodes.split_last() else {
        return [1, 0, 0, 0];
    };
    let mut out = [0; 4];
    for (j, &k) in rest.iter().enumerate() {
        let mut left = rest.to_vec();
        left.remove(j);
        let minor = pf(&left, w);
        for (d, &v) in minor[..3].iter().enumerate() {
            for h in 0..2 {
                out[d + h] += if j % 2 == 0 { 1 } else { -1 } * v * w[k | last][h];
            }
        }
    }
    out
}
type Arc = (usize, Vec<(i64, i64)>);
fn check((high, (t, entries)): (Vec<usize>, Arc), mod_two: bool) -> Option<usize> {
    if t >= 64
        || t.count_ones() % 2 != 0
        || entries.len() != 15
        || entries
            .iter()
            .any(|&(a, b)| a.unsigned_abs().max(b.unsigned_abs()) > 1000)
    {
        return None;
    }
    let mut want = [0; 64];
    for m in high {
        if m >= 64 || m.count_ones() % 2 != 0 || want[m] != 0 {
            return None;
        }
        want[m] = 1;
    }
    let mut weights = [[0; 4]; 64];
    for (m, (a, b)) in (0usize..64).filter(|m| m.count_ones() == 2).zip(entries) {
        weights[m] = [a.into(), b.into(), 0, 0];
    }
    let mut coord = [[0; 4]; 64];
    for i in (0usize..64).filter(|m| m.count_ones() % 2 == 0) {
        let nodes: Vec<_> = [1, 2, 4, 8, 16, 32]
            .into_iter()
            .filter(|&bit| bit & (t ^ i) != 0)
            .collect();
        coord[i] = pf(&nodes, &weights);
        if mod_two {
            for c in &mut coord[i] {
                *c = c.rem_euclid(2);
            }
        }
        if coord[i].iter().position(|&x| x != 0)? != want[i] {
            return None;
        }
    }
    let mut count = 0;
    for a in (0usize..64).filter(|m| m.count_ones() % 2 == 1) {
        for b in (0..a).filter(|m| m.count_ones() % 2 == 1 && (a ^ m).count_ones() >= 4) {
            let mut out = [0; 7];
            let mut sign = 1;
            for bit in [1, 2, 4, 8, 16, 32] {
                if (a ^ b) & bit == 0 {
                    continue;
                }
                for (j, &x) in coord[a ^ bit].iter().enumerate() {
                    for (k, &y) in coord[b ^ bit].iter().enumerate() {
                        out[j + k] += sign * x * y;
                    }
                }
                sign = -sign;
            }
            if mod_two {
                for c in &mut out {
                    *c = c.rem_euclid(2);
                }
            }
            if out != [0; 7] {
                return None;
            }
            count += 1;
        }
    }
    Some(count)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mod_two = std::env::args().nth(1).as_deref() == Some("--mod-two");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?, mod_two))?
        );
    }
    Ok(())
}
