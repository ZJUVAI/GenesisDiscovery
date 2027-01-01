//! A polynomial leading coefficient can stay positive on a half-line.
use super::*;

/// Prove an identity for every real weight, with a forward recurrence for z >= 2.
pub fn check(g: [u32; 3], family: &Family) -> Option<()> {
    let [a, b, c] = g;
    let l = family.nodes.len();
    if !(2..=12).contains(&l) {
        return None;
    }
    let (law, proof) = family.nodes.first()?;
    if law.initial.len() > l {
        return None;
    }
    let shape = |v: &[Vec<Z>]| v.iter().map(Vec::len).collect::<Vec<_>>();
    for (i, (w, p)) in family.nodes.iter().enumerate() {
        Goal {
            a,
            b,
            c,
            z: 2 + i as i32,
        }
        .check(w, p)?;
        if shape(&w.coefficients) != shape(&law.coefficients)
            || shape(&p.boundary) != shape(&proof.boundary)
        {
            return None;
        }
    }
    let mut leading = vec![vec![Z::zero(); l]; law.coefficients[0].len()];
    let mut top = proof.boundary.clone();
    for x in top.iter_mut().flatten() {
        *x = Z::zero();
    }
    for (i, (w, p)) in family.nodes.iter().enumerate() {
        // Expand (l-1)! times the cardinal polynomial in y = z-2.
        let mut basis = vec![choose(l - 1, i)];
        for j in 0..l {
            if j == i {
                continue;
            }
            basis.push(Z::zero());
            for k in (1..basis.len()).rev() {
                basis[k] = &basis[k - 1] - &basis[k] * j;
            }
            basis[0] *= -(j as i64);
        }
        if (l - 1 - i) % 2 == 1 {
            for x in &mut basis {
                *x = -&*x;
            }
        }
        for (row, value) in leading.iter_mut().zip(&w.coefficients[0]) {
            for (x, v) in row.iter_mut().zip(&basis) {
                *x += v * value;
            }
        }
        for (x, v) in top.iter_mut().flatten().zip(p.boundary.iter().flatten()) {
            *x += v * &basis[l - 1];
        }
    }
    if top.iter().flatten().any(|x| !x.is_zero())
        || leading[0][0] <= Z::zero()
        || leading.iter().flatten().any(Signed::is_negative)
    {
        return None;
    }
    Some(())
}
