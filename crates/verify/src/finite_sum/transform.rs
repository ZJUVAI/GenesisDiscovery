//! Compare two checked families after a fractional linear substitution.
use super::*;

/// M^n S(n,z) = D^n T(n,N/D), with N=az+b and D=cz+d.
/// At a zero of D use the homogeneous polynomial on the right.
pub type Map = [i32; 5];
pub type Source = ([u32; 3], Family);

fn initial([a, b, c]: [u32; 3], n: usize, x: i64, y: i64) -> Z {
    (0..=n)
        .map(|k| {
            choose(n, k).pow(a)
                * choose(n + k, k).pow(b)
                * choose(2 * k, k).pow(c)
                * Z::from(x).pow(k as u32)
                * Z::from(y).pow((n - k) as u32)
        })
        .sum()
}

// Lagrange weights with the common denominator removed. The same
// nonzero factor occurs in every column at a given regular point.
fn at(f: &Family, x: i64, y: i64) -> Vec<Vec<Z>> {
    let count = f.nodes.len();
    let mut rows = f.nodes[0].0.coefficients.clone();
    for v in rows.iter_mut().flatten() {
        *v = Z::zero();
    }
    for (i, (l, _)) in f.nodes.iter().enumerate() {
        let mut weight = choose(count - 1, i);
        for j in 0..count {
            if i != j {
                weight *= x - y * (j as i64 + 2);
            }
        }
        if (count - 1 - i) % 2 == 1 {
            weight = -weight;
        }
        for (v, u) in rows
            .iter_mut()
            .flatten()
            .zip(l.coefficients.iter().flatten())
        {
            *v += u * &weight;
        }
    }
    rows
}

pub fn check((g, f): &Source, (h, hf): &Source, m: Map) -> Option<()> {
    if m.iter().any(|v| v.unsigned_abs() > 64) {
        return None;
    }
    let [a, b, c, d, scale] = m.map(i64::from);
    if scale <= 0 || a * d == b * c {
        return None;
    }
    f.check(*g)?;
    hf.check(*h)?;
    let l = &f.nodes[0].0;
    let r = l.initial.len();
    let q = &hf.nodes[0].0;
    if r != q.initial.len() {
        return None;
    }
    let width = |u: &Law| u.coefficients.iter().map(Vec::len).max().unwrap_or(1);
    let points = f.nodes.len() + hf.nodes.len() + r - 1;
    for z in (0i64..).filter(|v| c * v + d != 0).take(points) {
        let x = a * z + b;
        let y = c * z + d;
        for n in 0..r {
            if initial(*g, n, z, 1) * Z::from(scale).pow(n as u32) != initial(*h, n, x, y) {
                return None;
            }
        }
        let left = at(f, z, 1);
        let right = at(hf, x, y);
        for t in 0..width(l) + width(q) - 1 {
            let lead = eval(&left[0], t);
            let other = eval(&right[0], t);
            if lead.is_zero() || other.is_zero() {
                return None;
            }
            for s in 1..=r {
                if eval(&left[s], t) * &other * Z::from(scale).pow(s as u32)
                    != eval(&right[s], t) * &lead * Z::from(y).pow(s as u32)
                {
                    return None;
                }
            }
        }
    }
    Some(())
}
