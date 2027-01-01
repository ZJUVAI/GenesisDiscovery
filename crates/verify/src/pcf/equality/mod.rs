//! Named PCF equations. A proof needs an analytic anchor and exact transport.
//! Neither an enclosing interval nor a cycle of transformations is an anchor.
mod modular;
mod moment;
pub use modular::Modular;
mod quadratic;
mod series;
use super::{Pcf, PcfGoal, PcfProofCert, UniPoly, tail, verify_pcf_proof};
pub use moment::Moment;
use num_bigint::BigInt as I;
use num_rational::BigRational as R;
use num_traits::{One, Signed, Zero};
pub use quadratic::Quadratic;
use serde::{Deserialize, Serialize};
pub use series::{Kernel, Sum};

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Constant {
    E,
    Pi,
    Ln2,
    Zeta2,
    Zeta3,
    Catalan,
}

/// Descending denominator and numerator coefficients, then the Möbius matrix.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct Formula(pub Constant, pub Vec<i64>, pub Vec<i64>, pub [i64; 4]);

fn rat(v: i64) -> R {
    R::from_integer(v.into())
}
fn nz(v: &[i64; 4]) -> bool {
    i128::from(v[0]) * i128::from(v[3]) != i128::from(v[1]) * i128::from(v[2])
}
fn proportional(a: [R; 4], b: [R; 4]) -> bool {
    let Some(k) = a.iter().position(|v| !v.is_zero()) else {
        return false;
    };
    !b[k].is_zero() && (0..4).all(|i| &a[i] * &b[k] == &b[i] * &a[k])
}

impl Formula {
    fn fraction(&self) -> Option<Pcf> {
        if !(1..=5).contains(&self.1.len())
            || !(1..=9).contains(&self.2.len())
            || !nz(&self.3)
            || self
                .1
                .iter()
                .chain(&self.2)
                .chain(&self.3)
                .any(|v| v.unsigned_abs() > 1_u64 << 61)
        {
            return None;
        }
        let poly = |x: &[i64]| UniPoly::from_i64(&x.iter().rev().copied().collect::<Vec<_>>());
        let b = poly(&self.1);
        let a = poly(&self.2);
        if a.is_zero() || b.is_zero() {
            return None;
        }
        Some(Pcf {
            b0: b.eval_i64(0),
            a1: None,
            b1: None,
            a,
            b,
        })
    }
    // Exact diagonal changes of coordinates. The common ratio can vary with n.
    fn rescales(&self, other: &Self) -> Option<()> {
        if self.0 != other.0 {
            return None;
        }
        let (x, y) = (self.fraction()?, other.fraction()?);
        let (h, k) = (x.b.coeffs.last()?, y.b.coeffs.last()?);
        let [a, b, c, d] = self.3.map(rat);
        if x.b.scale(k) == y.b.scale(h) && x.a.scale(&(k * k)) == y.a.scale(&(h * h)) {
            return proportional([a * k, b * k, c * h, d * h], other.3.map(rat)).then_some(());
        }
        if !x.b.is_nonzero_from(0) || !y.b.is_nonzero_from(0) {
            return None;
        }
        let product = |p: &Pcf, q: &Pcf| p.a.mul(&q.b).ok()?.mul(&q.b.shift(-1).ok()?).ok();
        if product(&x, &y)? != product(&y, &x)? {
            return None;
        }
        proportional(
            [a * &y.b0, b * &y.b0, c * &x.b0, d * &x.b0],
            other.3.map(rat),
        )
        .then_some(())
    }
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Link(
    pub usize,
    pub usize,
    pub Formula,
    pub Formula,
    pub [Vec<i64>; 4],
    pub Vec<i64>,
);

impl Link {
    fn check(&self, claims: &[Formula]) -> Option<()> {
        let Link(i, j, x, y, coeff, factor) = self;
        claims.get(*i)?.rescales(x)?;
        claims.get(*j)?.rescales(y)?;
        if x.0 != y.0 || factor.len() > 5 || coeff.iter().any(|v| v.len() > 8) {
            return None;
        }
        let [a, b, c, d] = x.3.map(I::from);
        let [e, f, g, h] = y.3.map(I::from);
        let [alpha, beta, gamma, delta] = [
            &a * &h - &b * &g,
            &b * &e - &a * &f,
            &c * &h - &d * &g,
            &d * &e - &c * &f,
        ]
        .map(R::from_integer);
        let [u, v, w, z] = coeff.each_ref().map(|v| UniPoly::from_i64(v));
        let f = UniPoly::from_i64(factor);
        if f.eval_i64(0).is_zero() {
            return None;
        }
        let (p, q) = (x.fraction()?, y.fraction()?);
        let scale = if !gamma.is_zero() {
            w.eval_i64(0) / &gamma
        } else if !alpha.is_zero() {
            (u.eval_i64(0) + w.eval_i64(0) * &p.b0) / &alpha
        } else {
            return None;
        };
        let cert = PcfProofCert::MatrixGauge {
            u: [[u, v], [w, z]],
            start_n: 12,
            shift: 0,
            lambda1: f.shift(-1).ok()?,
            lambda2: f.clone(),
            boundary_scale: scale * f.eval_i64(11) / f.eval_i64(0),
        };
        let goal = PcfGoal::MobiusEquiv {
            pcf1: p,
            pcf2: q,
            alpha,
            beta,
            gamma,
            delta,
        };
        verify_pcf_proof(&goal, &cert).ok()
    }
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Batch {
    pub bounds: Vec<Option<tail::TailBound>>,
    pub anchors: Vec<(usize, Formula, Moment)>,
    pub links: Vec<Link>,
    #[serde(default)]
    pub sums: Vec<(usize, Formula, Sum)>,
    #[serde(default)]
    pub quadratic: Vec<(usize, Formula, Quadratic)>,
    #[serde(default)]
    pub modular: Vec<(usize, Modular)>,
}

/// Return a bit per externally supplied claim. All transport endpoints must
/// have geometric convergence. Unanchored components stay false.
pub fn replay(claims: &[Formula], proof: &Batch) -> Option<Vec<bool>> {
    let n = claims.len();
    if n > 1024 || proof.bounds.len() != n || proof.anchors.len() > n || proof.links.len() > 4096 {
        return None;
    }
    for (row, bound) in claims.iter().zip(&proof.bounds) {
        let p = row.fraction()?;
        if let Some(bound) = bound {
            tail::enclose(&p, bound)?;
        }
    }
    let mut marked = vec![false; n];
    for (i, base, witness) in &proof.anchors {
        claims.get(*i)?.rescales(base)?;
        witness.check(base)?;
        marked[*i] = true;
    }
    if proof.sums.len() > n {
        return None;
    }
    for (i, base, witness) in &proof.sums {
        claims.get(*i)?.rescales(base)?;
        witness.check(base)?;
        marked[*i] = true;
    }
    if proof.quadratic.len() > n {
        return None;
    }
    for (i, base, witness) in &proof.quadratic {
        claims.get(*i)?.rescales(base)?;
        witness.check(base)?;
        marked[*i] = true;
    }
    if proof.modular.len() > n {
        return None;
    }
    for (i, witness) in &proof.modular {
        witness.check(claims.get(*i)?)?;
        marked[*i] = true;
    }
    let mut adj = vec![vec![]; n];
    for link in &proof.links {
        link.check(claims)?;
        if proof.bounds[link.0].is_none() || proof.bounds[link.1].is_none() {
            return None;
        }
        adj[link.0].push(link.1);
        adj[link.1].push(link.0);
    }
    let mut stack: Vec<_> = (0..n).filter(|&i| marked[i]).collect();
    while let Some(i) = stack.pop() {
        for &j in &adj[i] {
            if !marked[j] {
                marked[j] = true;
                stack.push(j)
            }
        }
    }
    Some(marked)
}

/// Replace b0, a1, b1 on an independently supplied, proved base equation.
/// The general numerator and denominator polynomials apply from index two.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Prefix {
    pub base: usize,
    pub initial: [i64; 3],
    pub target: [i64; 4],
}

pub fn replay_prefixes(claims: &[Formula], proof: &Batch, goals: &[Prefix]) -> Option<()> {
    if goals.is_empty() || goals.len() > 4096 {
        return None;
    }
    let marked = replay(claims, proof)?;
    for goal in goals {
        let i = goal.base;
        if !*marked.get(i)? || !nz(&goal.target) || goal.initial[1] == 0 {
            return None;
        }
        let row = &claims[i];
        let p = row.fraction()?;
        let interval = tail::enclose(&p, proof.bounds.get(i)?.as_ref()?)?;
        let [c, u, v] = goal.initial.map(rat);
        let h = p.eval_a(1);
        if h.is_zero() {
            return None;
        }
        let delta = v - p.eval_b(1);
        let bottom = |x: &R| &h + &delta * (x - &p.b0);
        if bottom(interval.lo()) * bottom(interval.hi()) <= rat(0) {
            return None;
        }
        let [a, b, r, s] = row.3.map(rat);
        let (x, y) = (a - &p.b0 * &r, b - &p.b0 * &s);
        let (m, n) = (&h * r + &delta * &x, &h * s + &delta * &y);
        if !proportional(
            [&c * &m + &u * x, &c * &n + &u * y, m, n],
            goal.target.map(rat),
        ) {
            return None;
        }
    }
    Some(())
}
