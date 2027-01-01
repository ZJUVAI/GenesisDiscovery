//! Finite separation by a residue and exact extrema of the high moment.
use super::{Goal, gap};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn check(g: Goal, modulus: u8) -> bool {
    if !(1..=21).contains(&g.length)
        || !(1..=3).contains(&g.width)
        || !(3..=10).contains(&g.exponent)
        || !(2..=12).contains(&modulus)
        || !modulus.is_multiple_of(2)
    {
        return false;
    }
    let b = i64::from(g.width);
    let mut table = BTreeMap::from([((0i64, 0i64), 0i64)]);
    for i in 0..g.length as i64 {
        let high = i.pow(g.exponent);
        if (high - i) % i64::from(modulus) != 0 {
            return false;
        }
        // For each mass and first moment, retain the smallest high moment.
        // Adding another coordinate preserves ordering in the third entry.
        let mut next = BTreeMap::<(i64, i64), i64>::new();
        for ((x, y), z) in table {
            for a in 0..=b {
                let value = z + a * high;
                let cell = next.entry((x + a, y + a * i)).or_insert(value);
                *cell = (*cell).min(value);
            }
        }
        table = next;
    }
    // If any index >= 2 is occupied then z >= 2^e. Otherwise enumerate
    // all readings (x,y,z)=(a+c,c,c). Separate the two ranges first.
    let cutoff = 2i64.pow(g.exponent);
    let mut low = BTreeSet::new();
    for a in 0..=b {
        for c in 0..=b {
            let score = (a + c).pow(2) + 2 * c * c;
            if score >= cutoff * cutoff || !low.insert(score) {
                return false;
            }
        }
    }
    let mut need_gap = false;
    let step = i64::from(modulus);
    for ((x, y), z) in table {
        // y and z have equal parity. Modulo four the reading determines
        // that parity. A larger z raises its square by at least 4z+4.
        if x * x + y * y >= 4 * z.max(cutoff) + 4 {
            return false;
        }
        // At fixed z, y is determined modulo the specified modulus.
        // Exclude every positive gap except possibly two.
        if x * x >= step * (2 * y + step) {
            if step != 2 || x * x >= 4 * (2 * y + 4) {
                return false;
            }
            need_gap = true;
        }
    }
    // A width-three exclusion also covers its subboxes.
    !need_gap || gap::check((g.length, g.exponent, 2), true).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_wrong_modulus_and_actual_collisions() {
        let g = Goal {
            length: 6,
            width: 3,
            exponent: 5,
        };
        assert!(check(g, 6));
        assert!(!check(g, 4));
        assert!(!check(Goal { exponent: 4, ..g }, 2));
        assert!(!check(Goal { length: 22, ..g }, 6));
    }
}
