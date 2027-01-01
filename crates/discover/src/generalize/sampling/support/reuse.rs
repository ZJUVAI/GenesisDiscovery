//! Compile a symbolic proof once. Substitution is untrusted. Each concrete
//! law must pass replay against the supplied system.
use super::{Law, Pencil};
use expr::{Expr, Poly};
use num_bigint::BigInt;
use num_traits::Zero;

struct Term {
    shift: usize,
    n: usize,
    x: usize,
    factor: BigInt,
    slots: Vec<usize>,
    needed: u16,
}

fn compile(mask: u16, law: &[Expr; 3]) -> Option<Vec<Term>> {
    let mut out = vec![];
    for (shift, e) in law.iter().enumerate() {
        let p = Poly::from_expr(e, Default::default()).ok()?;
        for (m, c) in p.terms() {
            if !c.is_integer() {
                return None;
            }
            let mut t = Term {
                shift,
                n: 0,
                x: 0,
                factor: c.to_integer(),
                slots: vec![],
                needed: 0,
            };
            for (name, &d) in m.powers() {
                match name.as_str() {
                    "n" if d <= 3 => t.n = d as usize,
                    "x" if d <= 3 => t.x = d as usize,
                    _ => {
                        let i = name.strip_prefix('v')?.parse::<usize>().ok()?;
                        if i >= 16 || mask & (1 << i) == 0 {
                            return None;
                        }
                        t.needed |= 1 << i;
                        t.slots.extend(std::iter::repeat_n(i, d as usize));
                    }
                }
            }
            out.push(t);
        }
    }
    Some(out)
}

fn specialize(programs: &[(u16, Vec<Term>)], p: &Pencil, skip: bool) -> Option<(u16, Law)> {
    if !p.valid() || p.constant.len() != 2 {
        return None;
    }
    let values: [i64; 16] = std::array::from_fn(|i| {
        let m = if i % 4 < 2 { &p.constant } else { &p.linear };
        m[i / 8][(i / 4) % 2][i % 2]
    });
    let used = values
        .iter()
        .enumerate()
        .fold(0u16, |m, (i, &a)| m | (u16::from(a != 0) << i));
    let (mask, terms) = programs.iter().find(|(m, _)| used & m == used)?;
    let mut coefficients = vec![vec![vec![BigInt::zero(); 4]; 4]; 3];
    for t in terms {
        if skip && used & t.needed != t.needed {
            continue;
        }
        let mut v = t.factor.clone();
        for &i in &t.slots {
            v *= values[i];
        }
        coefficients[t.shift][t.n][t.x] += v;
    }
    for a in &mut coefficients {
        for row in a.iter_mut() {
            while row.last().is_some_and(Zero::is_zero) {
                row.pop();
            }
        }
        while a.last().is_some_and(Vec::is_empty) {
            a.pop();
        }
    }
    let law = Law { coefficients };
    law.check(p)?;
    Some((*mask, law))
}

pub type Family = (u16, [Expr; 3]);
pub fn apply(laws: &[Family], inputs: &[Pencil], skip: bool) -> Option<Vec<Option<(u16, Law)>>> {
    if !(1..=256).contains(&laws.len()) {
        return None;
    }
    let programs = laws
        .iter()
        .map(|(mask, w)| Some((*mask, compile(*mask, w)?)))
        .collect::<Option<Vec<_>>>()?;
    Some(
        inputs
            .iter()
            .map(|p| specialize(&programs, p, skip))
            .collect(),
    )
}
