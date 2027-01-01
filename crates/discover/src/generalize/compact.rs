//! Reduce denominators of polynomial coefficients in a two-parameter family.
//! Only exact linear combinations of the supplied solutions are used.
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};

fn dot(a: &[Z], b: &[Z]) -> Z {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
fn combine(a: &[Z], x: &Z, b: &[Z], y: &Z) -> Vec<Z> {
    a.iter().zip(b).map(|(p, q)| p * x + q * y).collect()
}
fn subtract(a: &mut [Z], b: &[Z]) -> bool {
    let d = dot(b, b);
    let n = dot(a, b);
    if d.is_zero() || (&n + &n).magnitude() <= d.magnitude() {
        return false;
    }
    let q = (n + (&d >> 1usize)).div_floor(&d);
    for (x, y) in a.iter_mut().zip(b) {
        *x -= &q * y;
    }
    true
}

pub(super) fn compact(base: &[Q], directions: &[Vec<Q>]) -> Option<(Vec<Q>, Vec<Vec<Q>>)> {
    let [first, second] = directions else {
        return None;
    };
    let den = base
        .iter()
        .chain(first)
        .chain(second)
        .fold(Z::one(), |s, q| s.lcm(q.denom()));
    if den.bits() > 8192 {
        return None;
    }
    let integers = |v: &[Q]| {
        v.iter()
            .map(|q| q.numer() * (&den / q.denom()))
            .collect::<Vec<_>>()
    };
    let (mut a, mut b, mut c) = (integers(first), integers(second), integers(base));
    for i in 0..base.len() {
        // Make entry i divisible by the common denominator in all three
        // rows. Entries already cleared stay integral under row operations.
        let (x, y, z) = (&a[i] % &den, &b[i] % &den, &c[i] % &den);
        if x.is_zero() && y.is_zero() {
            if !z.is_zero() {
                let factor = &den / z.gcd(&den);
                for p in &mut c {
                    *p *= &factor;
                }
            }
            continue;
        }
        let g = x.extended_gcd(&y);
        let u = combine(&a, &g.x, &b, &g.y);
        b = combine(&a, &(-y / &g.gcd), &b, &(x / &g.gcd));
        let h = g.gcd.extended_gcd(&den);
        let mult = &h.gcd / z.gcd(&h.gcd);
        let offset = (-&z * &mult / &h.gcd * h.x) % &den;
        c = combine(&c, &mult, &u, &offset);
        let step = &den / &h.gcd;
        a = u.into_iter().map(|x| x * &step).collect();
        for _ in 0..8192 {
            if dot(&a, &a) > dot(&b, &b) {
                std::mem::swap(&mut a, &mut b);
            }
            if !subtract(&mut b, &a) {
                break;
            }
        }
        // Project onto both directions together. Repeated one-row
        // corrections can leave large coefficients after a bounded loop.
        let aa = dot(&a, &a);
        let bb = dot(&b, &b);
        let ab = dot(&a, &b);
        let ca = dot(&c, &a);
        let cb = dot(&c, &b);
        let det = &aa * &bb - &ab * &ab;
        if det.is_zero() {
            return None;
        }
        let round = |q: Z| (q + (&det >> 1usize)).div_floor(&det);
        let u = round(&bb * &ca - &ab * &cb);
        let v = round(&aa * &cb - &ab * &ca);
        for ((z, x), y) in c.iter_mut().zip(&a).zip(&b) {
            *z -= &u * x + &v * y;
        }
    }
    let scale = c.last()?;
    if scale.is_zero() {
        return None;
    }
    let rational = |v: &[Z]| {
        v.iter()
            .map(|x| Q::new(x.clone(), scale.clone()))
            .collect::<Vec<_>>()
    };
    Some((rational(&c), vec![rational(&a), rational(&b)]))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn small_solution_preserves_constraints() -> crate::Result<()> {
        // 101x + 100y + 2z = 1 has an integral solution.
        let row = [101, 100, 2, -1]
            .map(|v| Q::from_integer(v.into()))
            .to_vec();
        let free =
            algebra::rational_nullspace_basis(vec![row.clone()], 4).ok_or("missing basis")?;
        let (base, dirs) = compact(&free[2], &free[..2]).ok_or("failed reduction")?;
        assert!(base.iter().all(Q::is_integer));
        assert!(base[3].is_one());
        for v in dirs.iter().chain([&base]) {
            assert!(v.iter().zip(&row).map(|(x, y)| x * y).sum::<Q>().is_zero());
        }
        assert_eq!(algebra::rank(dirs), Some(2));
        Ok(())
    }
}
