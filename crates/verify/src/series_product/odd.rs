//! Replay a recurrence for odd powers of z=x+sqrt(1+x²).
//! L(x) is log V(x) for x<1 and log U(1/x) for x>1.
//! The two defining binomial sums and their domains are in CENTRAL.md.
use super::{P, Q, small, valid};
use num_traits::{One, Signed};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Law {
    pub first: P,
    pub third: P,
    pub multiplier: P,
    pub back: Q,
}

impl Law {
    pub fn check(&self) -> Option<()> {
        if ![&self.first, &self.third, &self.multiplier]
            .iter()
            .all(|p| valid(p))
            || self.first.degree() > 1
            || self.third.degree() > 3
            || self.multiplier.degree() > 2
            || self.back != -Q::one()
        {
            return None;
        }
        // Substitute x=(z-z^-1)/2. Multiplication by z³ clears all
        // negative powers and gives degree at most six.
        for j in 2..=8 {
            let z = Q::from_integer(j.into());
            let real = |n: i32| (z.pow(n) - z.pow(-n)) / Q::from_integer(2.into());
            let x = real(1);
            if self.first.eval(&x) != x
                || self.third.eval(&x) != real(3)
                || self.multiplier.eval(&x) != z.pow(2) + z.pow(-2)
            {
                return None;
            }
        }
        Some(())
    }
    pub fn value(&self, x: &Q, n: u8) -> Option<Q> {
        if n == 0 || n > 63 || n.is_multiple_of(2) || !small(x) || !x.is_positive() {
            return None;
        }
        if n == 1 {
            return Some(self.first.eval(x));
        }
        let (mut a, mut b) = (self.first.eval(x), self.third.eval(x));
        let r = self.multiplier.eval(x);
        for _ in 1..n / 2 {
            (a, b) = (b.clone(), &r * b + &self.back * a);
        }
        Some(b)
    }
}

/// m L(x) - n L(y) = log(target), for x,y > 0 different from 1.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub args: [Q; 2],
    pub powers: [u8; 2],
    pub target: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub law: Law,
    pub root: Q,
}
impl Proof {
    pub fn check(&self, g: &Goal) -> Option<()> {
        self.law.check()?;
        if !small(&g.target)
            || !g.target.is_positive()
            || g.args[0] == g.args[1]
            || g.args
                .iter()
                .any(|x| !small(x) || !x.is_positive() || x.is_one())
        {
            return None;
        }
        let [m, n] = g.powers;
        if self.law.value(&self.root, n)? != g.args[0]
            || self.law.value(&self.root, m)? != g.args[1]
        {
            return None;
        }
        let scale = |x: &Q| if x > &Q::one() { x + x } else { Q::one() };
        (g.target.clone() * scale(&g.args[0]).pow(m.into()) == scale(&g.args[1]).pow(n.into()))
            .then_some(())
    }
}

/// A complete list for a height limit. Compare with an independent
/// integer recurrence for the numerator of z^j + (-1/z)^j.
#[derive(Serialize, Deserialize)]
#[serde(transparent)]
pub struct Cover(pub Vec<(Goal, Proof)>);

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Cover {
    pub fn check(&self, limit: &u32) -> Option<()> {
        use std::collections::BTreeSet;
        if !(2..=1_000_000).contains(limit) {
            return None;
        }
        let h = u64::from(*limit);
        let mut remaining = BTreeSet::new();
        for (g, w) in &self.0 {
            w.check(g)?;
            if !remaining.insert((g.args.clone(), g.powers)) {
                return None;
            }
        }
        // For 2r=u/v, S_j = A_j/v^j with A_j = u^j modulo v.
        // A_j and v^j are nondecreasing. At least one odd index is >=3.
        for u in (1u64..).take_while(|x| x.pow(3) <= 2 * h) {
            for v in (1u64..).take_while(|x| x.pow(3) <= 2 * h) {
                let d = u * u + 4 * v * v;
                if gcd(u, v) != 1 || d.isqrt().pow(2) == d {
                    continue;
                }
                let (mut prev, mut a, mut b) = (2, u, v);
                let mut prior = Vec::<(u8, Q)>::new();
                let mut j = 1u8;
                while a <= 2 * h && b <= 2 * h {
                    if j % 2 == 1 {
                        let scale = gcd(a, 2 * b);
                        if a != 2 * b && a.max(2 * b) <= h * scale {
                            let x = Q::new(a.into(), (2 * b).into());
                            for (k, y) in &prior {
                                if gcd(j.into(), (*k).into()) == 1
                                    && x != y.recip()
                                    && !remaining.remove(&([y.clone(), x.clone()], [j, *k]))
                                {
                                    return None;
                                }
                            }
                            prior.push((j, x));
                        }
                    }
                    // u,v <= 125 and prev,a,b <= 2,000,000 in the loop.
                    (prev, a, b) = (a, u * a + v * v * prev, b * v);
                    j = j.checked_add(1)?;
                }
            }
        }
        remaining.is_empty().then_some(())
    }
}
