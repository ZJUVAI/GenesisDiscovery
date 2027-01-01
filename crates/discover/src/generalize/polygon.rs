//! Find a positive combination of rays bounded by linear forms in three coordinates.
use expr::{Expr as E, Poly, PolyLimits};
type V = [E; 3];

fn mul(a: &E, b: &E) -> E {
    E::mk_mul(a.clone(), b.clone())
}
fn plus(a: &E, b: &E) -> E {
    E::mk_add(a.clone(), b.clone())
}
fn sub(a: &E, b: &E) -> E {
    E::mk_sub(a.clone(), b.clone())
}
fn prod(v: &[E]) -> E {
    v.iter().fold(E::int(1), |p, x| mul(&p, x))
}
fn dot(x: &V, y: &V) -> E {
    (0..3).fold(E::int(0), |s, i| plus(&s, &mul(&x[i], &y[i])))
}
fn poly(x: &E) -> Option<Poly> {
    Poly::from_expr(x, PolyLimits::default()).ok()
}

use num_traits::Signed;
pub struct Ray {
    pub active: [usize; 2],
    pub other: Vec<usize>,
}
impl Ray {
    pub fn vector(&self, n: &[V]) -> V {
        let [a, b] = self.active;
        std::array::from_fn(|i| {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            sub(&mul(&n[a][j], &n[b][k]), &mul(&n[a][k], &n[b][j]))
        })
    }
}
fn positive(x: &E) -> bool {
    poly(x).is_some_and(|p| !p.is_zero() && p.terms().values().all(|v| v.is_positive()))
}
pub fn split(n: &[V], axis: usize) -> Option<Vec<Ray>> {
    if !(3..=10).contains(&n.len()) || axis >= 3 {
        return None;
    }
    let mut rays = vec![];
    for a in 0..n.len() {
        for b in 0..n.len() {
            if a == b {
                continue;
            }
            let ray = Ray {
                active: [a, b],
                other: (0..n.len()).filter(|&j| j != a && j != b).collect(),
            };
            let v = ray.vector(n);
            if positive(&v[axis]) && ray.other.iter().all(|&i| positive(&dot(&n[i], &v))) {
                rays.push(ray);
            }
        }
    }
    if rays.len() < 3 {
        return None;
    }
    let x: V = std::array::from_fn(|j| E::var(format!("coord{j}")));
    if n.iter()
        .flatten()
        .any(|v| v.free_vars().iter().any(|s| s.starts_with("coord")))
    {
        return None;
    }
    let mut sum: V = std::array::from_fn(|_| E::int(0));
    for r in &rays {
        let v = r.vector(n);
        let w = prod(&r.other.iter().map(|&i| dot(&n[i], &x)).collect::<Vec<_>>());
        for j in 0..3 {
            sum[j] = plus(&sum[j], &mul(&w, &v[j]));
        }
    }
    for j in 0..3 {
        if !poly(&sub(&mul(&x[axis], &sum[j]), &mul(&x[j], &sum[axis])))?.is_zero() {
            return None;
        }
    }
    Some(rays)
}
