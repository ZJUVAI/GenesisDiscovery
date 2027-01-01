//! Compare two replayed statements. Replay establishes that each monic
//! trace equation has exactly one simple root above two.
use super::Q;
use algebra::field::{Polynomial, Ring};
use num_traits::{One, Signed};
use verify::modular_series::simple::SimpleGoal;

type P = Polynomial<Q>;

fn equation(g: &SimpleGoal) -> Option<P> {
    let n = g.coefficients.len();
    if !(1..=6).contains(&n) || g.offset.len() != n || g.square.len() != n {
        return None;
    }
    let mut v: Vec<_> = g
        .coefficients
        .iter()
        .map(|&x| -Q::from_integer(x.into()))
        .collect();
    v.push(Q::one());
    let p = P::new(v)?;
    p.eval(&Q::integer(2)?)?.is_negative().then_some(p)
}

fn gcd(mut a: P, mut b: P) -> Option<P> {
    while !b.zero_test()? {
        let (_, r) = a.div_rem(&b)?;
        a = b;
        b = r;
    }
    Some(a)
}

/// Only use after independent replay. None means the comparison failed.
/// Common factors at other roots do not determine the series.
pub fn same_series((a, b): (SimpleGoal, SimpleGoal)) -> Option<bool> {
    let mut common = gcd(equation(&a)?, equation(&b)?)?;
    if a.signature != b.signature {
        return Some(false);
    }
    for (x, y) in [(a.offset, b.offset), (a.square, b.square)] {
        common = gcd(common, P::new(x)?.minus(&P::new(y)?)?)?;
    }
    // A sign change from 2 to positive infinity selects the common root.
    let at_two = common.eval(&Q::integer(2)?)?;
    Some(at_two.is_negative() != common.coefficients().last()?.is_negative())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn goal(c: [i64; 2], a: [i64; 2], s: [i64; 2]) -> SimpleGoal {
        let vector = |v: [i64; 2]| v.map(|x| Q::from_integer(x.into())).to_vec();
        SimpleGoal {
            signature: 3,
            coefficients: c.to_vec(),
            offset: vector(a),
            square: vector(s),
        }
    }
    #[test]
    fn compare_at_the_selected_root() {
        // (T-3)(T+1) and (T-3)(T+2). Neither divides the other.
        let a = goal([3, 2], [1, 0], [2, 0]);
        let b = goal([6, 1], [-2, 1], [8, -2]);
        assert_eq!(same_series((a.clone(), b.clone())), Some(true));
        assert_eq!(same_series((b.clone(), a.clone())), Some(true));
        for other in [
            goal([4, 3], [1, 0], [2, 0]), // Only -1 is shared.
            goal([3, 2], [2, 1], [2, 0]), // Offset agrees only at -1.
            goal([3, 2], [1, 0], [3, 1]),
            SimpleGoal { signature: 4, ..b },
        ] {
            assert_eq!(same_series((a.clone(), other)), Some(false));
        }
        assert_eq!(same_series((a, goal([2, 1], [1, 0], [2, 0]))), None);
    }
}
