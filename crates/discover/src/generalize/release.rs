//! Search for the first output difference, or prove loss of all information
//! about the hidden direction by exact elimination.
use super::reverse_state::hidden;
use expr::{Expr, Monomial, Poly};
use num_traits::Zero;
use verify::{
    delay::{Step, Trace},
    observation_tree::{System, limits},
};

fn replace(p: &Poly, key: &str, value: Expr) -> Option<Poly> {
    Poly::from_expr(
        &p.to_expr().substitute(&[(key.into(), value)].into()),
        limits(),
    )
    .ok()
}

fn print(p: &Poly) -> String {
    p.to_expr().to_string()
}

fn divide(p: &Poly, q: &Poly) -> Option<Poly> {
    if p.is_zero() {
        return Some(Poly::zero());
    }
    let (a, b) = algebra::divide(p, q, limits())?;
    b.is_zero().then_some(a)
}

pub fn search(s: &System) -> Option<Trace> {
    if s.transition.len() != 4 {
        return None;
    }
    let m = s.matrices(4)?.into_iter().next()?;
    let base = m
        .iter()
        .map(|row| {
            row.iter()
                .map(|p| replace(p, "h", Expr::int(0)))
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    let v = hidden(&base)?;
    let j = v.iter().position(|q| !q.is_zero())?;
    let lambda = base[j].iter().zip(&v).try_fold(Poly::zero(), |p, (a, c)| {
        p.add(&a.scale(&(c / &v[j])), limits()).ok()
    })?;
    let mut trace = Trace {
        direction: v.iter().map(ToString::to_string).collect(),
        omitted: j,
        multiplier: print(&lambda),
        steps: vec![],
        terminal: vec![],
    };
    let mut x: Vec<_> = v.into_iter().map(Poly::constant).collect();
    let mut subs: Vec<(String, Expr)> = vec![];
    let mut vars = s.parameters.clone();
    for name in ["h", "u", "v", "w", "z"] {
        if name != "h" {
            vars.push(name.into());
        }
        let mut next = vec![Poly::zero(); 4];
        for (i, row) in m.iter().enumerate() {
            for (p, a) in row.iter().zip(&x) {
                let mut b = replace(p, "h", Expr::var(name))?;
                for (key, e) in &subs {
                    b = replace(&b, key, e.clone())?;
                }
                next[i] = next[i].add(&b.mul(a, limits()).ok()?, limits()).ok()?;
            }
        }
        x = next;
        let common = algebra::common_factor([&x[0]]);
        let mut powers = common.terms().keys().next()?.powers().clone();
        powers.retain(|key, _| key == "h" || s.nonzero.contains(key));
        let mut scale =
            Poly::from_terms([(Monomial::from_powers(powers), num_traits::One::one())].into());
        let mut test = divide(&x[0], &scale)?;
        let terminal = x
            .iter()
            .map(|p| divide(p, &test).map(|q| print(&q)))
            .collect::<Option<Vec<_>>>();
        let mut eliminate = None;
        if terminal.is_none() && !test.is_zero() {
            let (key, c) = vars
                .iter()
                .rev()
                .filter(|key| key.as_str() != "h")
                .find_map(|key| {
                    let d = algebra::derivative(&test, key);
                    if d.degree() != 0 {
                        return None;
                    }
                    Some((key.clone(), d.terms().values().next()?.clone()))
                })?;
            test = test.scale(&c.recip());
            scale = scale.scale(&c);
            let rhs = Poly::var(&key).sub(&test, limits()).ok()?.to_expr();
            for p in &mut x {
                *p = replace(p, &key, rhs.clone())?;
            }
            vars.retain(|v| v != &key);
            subs.push((key.clone(), rhs));
            eliminate = Some(key);
        }
        trace.steps.push(Step {
            unit: print(&scale),
            test: print(&test),
            eliminate,
        });
        if let Some(q) = terminal {
            trace.terminal = q;
            return trace.check(s).map(|()| trace);
        }
    }
    None
}
