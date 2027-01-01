//! For j >= 1, check W(j) = R(j) + z B(j+1) - B(j).
//! Thus sum z^(j-1) W(j) = sum z^(j-1) R(j) - B(1).
use super::{P, Q, small, valid};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

pub type Goal = (Q, [P; 2]);
pub type Atom = (i8, u8, Q);

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub residual: Vec<Atom>,
    pub boundary: Vec<Atom>,
    pub polynomial: P,
    pub endpoint: Q,
}

fn eval(terms: &[Atom], n: i64) -> Q {
    terms
        .iter()
        .map(|(r, m, c)| c * Q::new(12.into(), (12 * n + i64::from(*r)).into()).pow(i32::from(*m)))
        .sum()
}

fn degree(terms: &[Atom], max: i8) -> Option<usize> {
    let mut last = None;
    let mut degree = 0;
    for (r, m, v) in terms {
        if !(-11..=max).contains(r)
            || !(1..=8).contains(m)
            || !small(v)
            || v.is_zero()
            || last.is_some_and(|p| p >= (*r, *m))
        {
            return None;
        }
        last = Some((*r, *m));
        degree += usize::from(*m);
    }
    Some(degree)
}

impl Proof {
    pub fn check(&self, (z, [u, v]): &Goal) -> Option<()> {
        if !small(z)
            || z.is_zero()
            || z.abs() >= Q::one()
            || !valid(u)
            || !valid(v)
            || !v.is_nonzero_from(1)
            || !small(&self.endpoint)
            || self.polynomial.coeffs.len() > 17
            || !self.polynomial.coeffs.iter().all(small)
            || self.residual.len() + self.boundary.len() > 32
        {
            return None;
        }
        let total = degree(&self.residual, 0)? + 2 * degree(&self.boundary, 24)?;
        if total > 64 {
            return None;
        }
        let b = |n| self.polynomial.eval_i64(n) + eval(&self.boundary, n);
        if self.endpoint != -b(1) {
            return None;
        }
        // Clear v and the denominators of R, B and shifted B.
        let bound = u.degree().max(v.degree() + self.polynomial.degree()) + total;
        for n in 1..=1 + bound as i64 {
            if u.eval_i64(n) != v.eval_i64(n) * (eval(&self.residual, n) + z * b(n + 1) - b(n)) {
                return None;
            }
        }
        Some(())
    }
}

/// Each vector gives coefficients of a combination with sum zero.
/// The final entry is the constant term.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Group {
    pub proofs: Vec<Proof>,
    pub relations: Vec<Vec<Q>>,
}

impl Group {
    pub fn check(&self, goals: &[Goal]) -> Option<()> {
        if goals.is_empty() || goals.len() > 64 || goals.iter().any(|g| g.0 != goals[0].0) {
            return None;
        }
        self.check_steps(goals, &vec![1; goals.len()], false)
    }

    fn check_steps(&self, goals: &[Goal], steps: &[u8], separate: bool) -> Option<()> {
        let n = goals.len();
        if n == 0
            || n > 64
            || self.proofs.len() != n
            || self.relations.len() > n
            || steps.len() != n
            || steps.iter().any(|s| !(1..=16).contains(s))
        {
            return None;
        }
        let mut columns = Vec::new();
        for ((proof, g), &d) in self.proofs.iter().zip(goals).zip(steps) {
            proof.check(g)?;
            let rate = g.0.pow(i32::from(d));
            let mut col = Vec::new();
            // Original index d*(j-1)+t, with t running from 1 through d.
            for t in 1..=d {
                let weight = g.0.pow(i32::from(t) - 1);
                for (r, m, c) in &proof.residual {
                    let offset = Q::new(
                        (i32::from(*r) + 12 * (i32::from(t) - i32::from(d))).into(),
                        (12 * i32::from(d)).into(),
                    );
                    let scale = Q::from_integer(d.into()).pow(i32::from(*m));
                    col.push(((rate.clone(), offset, *m), c * &weight / scale));
                }
            }
            columns.push(col);
        }
        if separate {
            if n != 2
                || !self.relations.is_empty()
                || columns.iter().any(Vec::is_empty)
                || goals[0].0.pow(i32::from(steps[0])) != goals[1].0.pow(i32::from(steps[1]))
            {
                return None;
            }
            // Each residual pole is in [0,1). Grouping d terms sends
            // it to d distinct poles in this interval. A later common
            // grouping is injective, so it preserves column rank.
            let mut rows = std::collections::BTreeMap::new();
            for (i, col) in columns.iter().enumerate() {
                for (key, c) in col {
                    rows.entry(key).or_insert_with(|| [Q::zero(), Q::zero()])[i] += c;
                }
            }
            let mut values = rows.values();
            let [a, b] = values.next()?;
            return values.any(|[c, d]| a * d != b * c).then_some(());
        }
        let mut pivots = std::collections::BTreeSet::new();
        for r in &self.relations {
            if r.len() != n + 1 || !r.iter().all(small) {
                return None;
            }
            let pivot = r[..n].iter().rposition(|x| !x.is_zero())?;
            if !pivots.insert(pivot) || !r[pivot].is_one() {
                return None;
            }
            let mut constant = r[n].clone();
            let mut terms = std::collections::BTreeMap::new();
            for ((a, w), col) in r.iter().zip(&self.proofs).zip(&columns) {
                if a.is_zero() {
                    continue;
                }
                constant += a * &w.endpoint;
                for (key, c) in col {
                    *terms.entry(key).or_insert_with(Q::zero) += a * c;
                }
            }
            if !constant.is_zero() || !terms.values().all(Zero::is_zero) {
                return None;
            }
        }
        Some(())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Blocks {
    pub steps: Vec<u8>,
    pub group: Group,
}
impl Blocks {
    pub fn check(&self, goals: &[Goal]) -> Option<()> {
        self.group.check_steps(goals, &self.steps, false)
    }

    /// Exclude a rational difference after any positive grouping.
    /// An empty relation list on its own gives no such proof.
    pub fn separated(&self, goals: &[Goal]) -> Option<()> {
        self.group.check_steps(goals, &self.steps, true)
    }
}
