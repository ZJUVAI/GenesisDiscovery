//! Transfer the same two-coordinate sampling interface to sharp bounds.
use super::{Q, q};
use crate::{
    evidence::Evidence,
    generalize::{quadratic, sphere},
    knowledge::Library,
};
use expr::{Expr as E, Poly, parse};
use verify::logic::Certificate;

pub(super) type Answer = (E, [Certificate; 2]);
type Form = [[i32; 3]; 3];

fn collect(lib: Library, endpoint: E) -> Option<Answer> {
    let certs = lib
        .records
        .into_iter()
        .map(|r| match r.evidence {
            Evidence::Proof(c) => Some(c),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((endpoint, certs.try_into().ok()?))
}
fn sum(terms: &[&str], values: &[Q]) -> Option<E> {
    if terms.len() != values.len() {
        return None;
    }
    let mut out = E::int(0);
    for (term, v) in terms.iter().zip(values) {
        out = E::mk_add(out, E::mk_mul(E::Num(v.clone()), parse(term).ok()?));
    }
    Some(Poly::from_expr(&out, Default::default()).ok()?.to_expr())
}

pub(super) fn minimum_row(form: &Form, x: i64, y: i64) -> Vec<Q> {
    let [a, b, c] = form.map(|[i, j, k]| q(i64::from(i) + i64::from(j) * x + i64::from(k) * y));
    // Interpolate the minimum from the vertex of this single specialization.
    let z = -&b / (q(2) * &a);
    let value = (a * &z + b) * z + c;
    vec![
        q(1),
        q(x),
        q(y),
        q(x * x),
        q(x * y),
        q(y * y),
        -&value * q(x),
        -&value * q(y),
        -value,
    ]
}

pub(super) fn minimum(form: &Form, v: &[Q]) -> Option<Answer> {
    let endpoint = E::mk_div(
        sum(&["1", "p", "q", "p^2", "p*q", "q^2"], &v[..6])?,
        sum(&["p", "q", "1"], &v[6..])?,
    );
    let affine = |[a, b, c]: [i32; 3]| {
        E::mk_add(
            E::mk_add(E::int(a.into()), E::mk_mul(E::int(b.into()), E::var("p"))),
            E::mk_mul(E::int(c.into()), E::var("q")),
        )
    };
    let [a, b, c] = form.map(affine);
    let x = E::var("x");
    let objective = E::mk_add(E::mk_mul(E::mk_add(E::mk_mul(a, x.clone()), b), x), c);
    let mut lib = Library::default();
    quadratic::prove(&mut lib, &objective, &endpoint, &["p", "q"]).ok()?;
    collect(lib, endpoint)
}

pub(super) fn sphere_row(n: u8, mass: u8, x: i64, y: i64) -> Vec<Q> {
    // Probe the closure at a coordinate vertex. Prove sharpness separately.
    let value: Q = (0..n)
        .map(|i| q(1) / q(x + if i == 0 { y * i64::from(mass) } else { 0 }))
        .sum();
    vec![
        q(x),
        q(y),
        -&value * q(y * y),
        -&value * q(x * y),
        -value * q(x * x),
    ]
}
pub(super) fn supremum(n: u8, mass: u8, v: &[Q]) -> Option<Answer> {
    let endpoint = E::mk_div(
        sum(&["p", "q"], &v[..2])?,
        sum(&["q^2", "p*q", "p^2"], &v[2..])?,
    );
    let objective = (0..n)
        .map(|i| parse(&format!("1/(p+q*x{i}^2)")).ok())
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .reduce(E::mk_add)?;
    let lib = sphere::prove(n.into(), mass.into(), &objective, &endpoint).ok()?;
    collect(lib, endpoint)
}
