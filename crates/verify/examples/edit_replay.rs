//! Check learned correction terms against local identities. The caller must
//! bind the deletion in local mode. Chain mode checks the objects too.
#[path = "edit_replay/chain.rs"]
mod chain;
#[path = "edit_replay/points.rs"]
mod points;
use expr::{Poly as P, PolyLimits};
use num_rational::BigRational as Q;
use std::io::{self, BufRead};

type Term = (usize, usize, i64);

fn value(terms: &[Term], flags: [bool; 4], determinant: bool) -> Option<P> {
    if !(1..=2).contains(&terms.len()) {
        return None;
    }
    let cap = PolyLimits::default();
    let delta = if determinant {
        P::var("increment")
    } else {
        P::one()
    };
    let mut columns = vec![
        P::one(),
        delta.clone(),
        P::var("i"),
        P::var("j"),
        P::from_i64(flags[2].into()),
        P::from_i64(flags[3].into()),
        P::var("parent"),
        P::var("other_a"),
        P::var("other_b"),
        P::var("deleted"),
    ];
    let signs: [i64; 4] = flags.map(|b| if b { -1 } else { 1 });
    for sign in signs {
        columns.push(delta.scale(&Q::from_integer(sign.into())));
    }
    for (i, a) in signs.iter().enumerate() {
        for b in &signs[..i] {
            columns.push(delta.scale(&Q::from_integer((a * b).into())));
        }
    }
    let mut total = P::zero();
    for &(i, j, c) in terms {
        if c.unsigned_abs() > 8 {
            return None;
        }
        let product = columns.get(i)?.mul(columns.get(j)?, cap).ok()?;
        total = total
            .add(&product.scale(&Q::from_integer(c.into())), cap)
            .ok()?;
    }
    Some(total)
}

fn determinant(terms: &[Term]) -> Option<()> {
    let cap = PolyLimits::default();
    // For a permutation containing the edited entry, partition the
    // remaining matches into NW, NE, SW and SE. Each NE or SW match
    // contributes one inversion with the entry. All other inversions
    // stay unchanged on deletion. Only parities affect each sign.
    for nw in 0..2 {
        for ne in 0..2 {
            for sw in 0..2 {
                let odd = |x: i32| x % 2 == 1;
                let row = odd(nw + ne);
                let col = odd(nw + sw);
                let inversions = odd(ne + sw);
                let term = P::var("increment").mul(&P::var("deleted"), cap).ok()?;
                let expected = if inversions { term.neg() } else { term };
                if value(terms, [row, col, false, false], true)? != expected {
                    return None;
                }
            }
        }
    }
    Some(())
}

fn operators(terms: &[Term]) -> Option<()> {
    let cap = PolyLimits::default();
    // Apply two operators to an arbitrary input f. Each scalar weight
    // is independent of x. The variables f and df represent f and f'.
    let f = P::var("f");
    let df = P::var("df");
    let x = P::var("x");
    let dx = |a: P, b: P| -> Option<P> {
        // D+a first, X+b second.
        df.add(&a.mul(&f, cap).ok()?, cap)
            .ok()?
            .mul(&x.add(&b, cap).ok()?, cap)
            .ok()
    };
    let xd = |a: P, b: P| -> Option<P> {
        // X+b first, D+a second. Differentiate (x+b)f by the product rule.
        let h = x.add(&b, cap).ok()?;
        let derivative = f.add(&h.mul(&df, cap).ok()?, cap).ok()?;
        derivative
            .add(&a.mul(&h.mul(&f, cap).ok()?, cap).ok()?, cap)
            .ok()
    };
    for first in [true, false] {
        let left = dx(P::var("a"), P::var("b"))?;
        let right = xd(P::var("a"), P::var("b"))?;
        let change = if first {
            right.sub(&left, cap)
        } else {
            left.sub(&right, cap)
        }
        .ok()?;
        let sign: i64 = if change == f {
            1
        } else if change == f.neg() {
            -1
        } else {
            return None;
        };
        // Any linear suffix carries the difference to the deleted value.
        for index in [true, false] {
            let v = value(terms, [index, !index, first, !first], false)?;
            if v != P::var("deleted").scale(&Q::from_integer(sign.into())) {
                return None;
            }
        }
    }
    Some(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mode = std::env::args().nth(1);
    let points = mode.as_deref() == Some("points");
    let chains = points || mode.as_deref() == Some("chain");
    for line in io::stdin().lock().lines() {
        if chains {
            let nodes: Vec<chain::Node> = serde_json::from_str(&line?)?;
            println!("{}", serde_json::to_string(&chain::check(&nodes, points))?);
            continue;
        }
        let (op, terms): (String, Vec<Term>) = serde_json::from_str(&line?)?;
        let decision = match op.as_str() {
            "Determinant" => determinant(&terms),
            "Operators" => operators(&terms),
            _ => None,
        };
        println!("{}", decision.is_some());
    }
    Ok(())
}
