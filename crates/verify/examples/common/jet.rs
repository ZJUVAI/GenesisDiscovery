//! Keep exactly the constant and linear terms in a formal perturbation.
use expr::{Expr, Poly, PolyLimits};
use std::collections::BTreeMap;
pub fn linear(p: &Poly, velocities: &BTreeMap<String, Poly>) -> Option<Expr> {
    let lim = PolyLimits::default();
    let mut terms = vec![];
    for (m, c) in p.terms() {
        let (mut a, mut b) = (Poly::constant(c.clone()), Poly::zero());
        for (name, k) in m.powers() {
            let x = Poly::var(name);
            for _ in 0..*k {
                b = b
                    .mul(&x, lim)
                    .ok()?
                    .add(&a.mul(velocities.get(name)?, lim).ok()?, lim)
                    .ok()?;
                a = a.mul(&x, lim).ok()?;
            }
        }
        terms.push(b.to_expr());
    }
    terms.into_iter().reduce(Expr::mk_add)
}
