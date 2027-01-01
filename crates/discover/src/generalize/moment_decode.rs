//! Decode a promised squared norm of moments. This is not a membership test.
use num_bigint::BigInt as Z;
use num_traits::{One, Signed, Zero};

fn below(mut n: Z, odd: bool) -> Z {
    if n.bit(0) != odd {
        n -= 1;
    }
    n
}

fn feasible(x: &Z, y: &Z, z: &Z, e: u32) -> bool {
    if x.is_zero() {
        return y.is_zero() && z.is_zero();
    }
    if x * x > 4u32 * y + 2u32 * x {
        return false;
    }
    if e == 1 {
        return y == z;
    }
    let t4 = y * 4u32 - (x - 1u32) * (x - 3u32);
    !t4.is_negative()
        && z * Z::from(4).pow(e - 1) <= y * t4.pow(e - 1)
        && y.pow(e) <= z * x.pow(e - 1)
}

/// Return the three moments if the input comes from entries 0 through 2.
/// A caller must verify the source or the proposed answer independently.
pub fn decode(r: &Z, e: u32) -> Option<[Z; 3]> {
    if e == 2 || !(1..=32).contains(&e) || r.is_negative() || r.bits() > 4096 {
        return None;
    }
    let odd = r.bit(1);
    let z = if e == 1 {
        below((r / 2u32).sqrt(), odd)
    } else if r < &Z::from(64) {
        if odd {
            Z::one()
        } else if r >= &Z::from(8) {
            Z::from(2)
        } else {
            Z::zero()
        }
    } else {
        below(r.sqrt(), odd)
    };
    let rest = r - &z * &z;
    if z.is_negative() || rest.is_negative() {
        return None;
    }
    let top = below(rest.sqrt(), odd);
    let mut found = None;
    for y in [top.clone(), top - 2u32] {
        if y.is_negative() {
            continue;
        }
        let square = &rest - &y * &y;
        let x = square.sqrt();
        if &x * &x == square && feasible(&x, &y, &z, e) {
            if found.is_some() {
                return None;
            }
            found = Some([x, y, z.clone()]);
        }
    }
    found
}

/// Width three for odd exponents of at least five. The source is a promise.
pub fn wide(r: &Z, e: u32) -> Option<[Z; 3]> {
    if !(5..=31).contains(&e) || e.is_multiple_of(2) || r.is_negative() || r.bits() > 4096 {
        return None;
    }
    if r < &Z::from(1024) {
        for y in 0..=3 {
            for a in 0..=3 {
                let x = a + y;
                if &Z::from(x * x + 2 * y * y) == r {
                    return Some([x.into(), y.into(), y.into()]);
                }
            }
        }
        return None;
    }
    let z = below(r.sqrt(), r.bit(1));
    let rest = r - &z * &z;
    let top = rest.sqrt();
    let y = &top - ((&top % 6u32 + 6u32 - &z % 6u32) % 6u32);
    if y.is_negative() {
        return None;
    }
    let s = &rest - &y * &y;
    let x = s.sqrt();
    if &x * &x != s || &x * &x > 6u32 * &y + 3u32 * &x || y.pow(e) > &z * x.pow(e - 1) {
        return None;
    }
    Some([x, y, z])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn small_moments() {
        for e in [1, 3, 4, 9, 32] {
            for x in 0..=4 {
                for y in 0..=2 {
                    if y > x || x - y > 2 {
                        continue;
                    }
                    assert_eq!(
                        decode(&Z::from(x * x + 2 * y * y), e),
                        Some([Z::from(x), Z::from(y), Z::from(y)])
                    );
                }
            }
        }
        assert_eq!(decode(&Z::from(4), 2), None);
        assert_eq!(decode(&Z::from(-1), 3), None);
        assert_eq!(decode(&Z::from(5), 4), None);
    }
}
