//! Learn a finite difference up to scale from verified transfers.
use super::ranking::same_terms;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::{
    UniPoly as P,
    series::{BaseProof, Series, Transport},
};

#[derive(Default)]
pub struct Library {
    items: Vec<(Series, Series, [P; 2])>,
}
impl Library {
    pub fn observe(&mut self, goal: &Series, witness: &Transport) -> Option<()> {
        witness.check(goal)?;
        let [p, q] = &witness.boundary;
        if witness.correction.is_some() || p.eval_i64(1).is_zero() {
            return Some(());
        }
        let shape = [
            p.scale(&(Q::one() / p.eval_i64(1))),
            q.scale(&(Q::one() / q.eval_i64(1))),
        ];
        self.items.push((witness.base.clone(), goal.clone(), shape));
        Some(())
    }
    pub fn predict(&self, goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
        let mut tried = vec![];
        for (source, child, shape) in &self.items {
            if tried.contains(&shape)
                || same_terms(source, base)
                || same_terms(child, goal)
                || same_terms(child, base)
                || same_terms(source, goal)
            {
                continue;
            }
            tried.push(shape);
            if let Some(hit) = propose(goal, base, proof, shape) {
                return Some(hit);
            }
        }
        None
    }
}

pub fn linear(goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
    propose(goal, base, proof, &[P::from_i64(&[0, 1]), P::one()])
}

// For a normalized shape B(0)=0, B(1)=1, only the scale is unknown.
// Check the second term before paying the full verification cost.
fn propose(goal: &Series, base: &Series, proof: &BaseProof, [p, q]: &[P; 2]) -> Option<Transport> {
    if goal.kind != base.kind || goal.target != base.target || goal == base {
        return None;
    }
    let next = |s: &Series, m: i64| {
        let denominator = s.step[1].eval_i64(m);
        (!denominator.is_zero()).then(|| s.step[0].eval_i64(m) / denominator)
    };
    let second = &base.first * next(base, 0)?;
    if second.is_zero() || q.eval_i64(2).is_zero() {
        return None;
    }
    let scale = (&goal.first - &base.first) / &second;
    let third = &second * next(base, 1)?;
    if &goal.first * next(goal, 0)?
        != &second + &scale * (p.eval_i64(2) * third / q.eval_i64(2) - &second)
    {
        return None;
    }
    let witness = Transport {
        base: base.clone(),
        proof: proof.clone(),
        boundary: [p.scale(&scale), q.clone()],
        correction: None,
    };
    witness.check(goal)?;
    Some(witness)
}

/// If a rational function P/Q with both degrees at most six fits, then
/// the seventh differences of Q(i)y_i vanish. Each row is an exact
/// integer equation on the seven coefficients of Q.
pub fn possible(samples: &[(Q, Q)]) -> bool {
    use num_bigint::BigInt as Z;
    use num_integer::Integer;
    if samples.len() != 15
        || samples
            .iter()
            .enumerate()
            .any(|(j, (x, _))| *x != Q::from_integer(j.into()))
    {
        return true;
    }
    let mut rows = vec![];
    for window in samples.windows(8) {
        let common = window.iter().fold(Z::one(), |d, (_, y)| d.lcm(y.denom()));
        let mut row: [Z; 7] = std::array::from_fn(|_| Z::zero());
        for ((x, y), coef) in window.iter().zip([-1, 7, -21, 35, -35, 21, -7, 1]) {
            let mut term = y.numer() * (&common / y.denom()) * coef;
            for cell in &mut row {
                *cell += &term;
                term *= x.numer();
            }
        }
        rows.push(row);
    }
    // Fraction-free elimination. Full column rank excludes every
    // nonzero denominator, including all lower degree candidates.
    let mut prev = Z::one();
    for j in 0..7 {
        let Some(i) = (j..8).find(|&i| !rows[i][j].is_zero()) else {
            return true;
        };
        rows.swap(i, j);
        let pivot = rows[j].clone();
        for row in rows.iter_mut().skip(j + 1) {
            for k in j + 1..7 {
                row[k] = (&pivot[j] * &row[k] - &row[j] * &pivot[k]) / &prev;
            }
        }
        prev = pivot[j].clone();
    }
    false
}

/// Add a monomial with zero constant term. The correction is unchanged.
/// For T/S=A/V the new term ratio is U(m) A(m+1)/(V(m+1) A(m)).
pub fn extend(
    goal: &Series,
    w: &Transport,
    degree: usize,
    sign: i64,
) -> Option<(Series, Transport)> {
    w.check(goal)?;
    let c = w.correction.as_ref()?;
    if !(1..=6).contains(&degree) || !matches!(sign, -1 | 1) || w.boundary[1] != P::one() {
        return None;
    }
    let mut delta = vec![0; degree + 1];
    delta[degree] = sign;
    let b = w.boundary[0].add(&P::from_i64(&delta));
    let [u, v] = &w.base.step;
    let a = P::one()
        .add(c)
        .sub(&b)
        .mul(v)
        .ok()?
        .add(&b.shift(1).ok()?.mul(u).ok()?);
    let series = Series {
        first: &w.base.first * a.eval_i64(0) / v.eval_i64(0),
        step: [
            u.mul(&a.shift(1).ok()?).ok()?,
            v.shift(1).ok()?.mul(&a).ok()?,
        ],
        ..w.base.clone()
    };
    let proof = Transport {
        boundary: [b, P::one()],
        ..w.clone()
    };
    proof.check(&series)?;
    Some((series, proof))
}

// For R=T/S, the coefficient of 1/m in R(m+1)/R(m) is its
// numerator degree minus its denominator degree.
fn inferred_degree(goal: &Series, base: &Series) -> Option<usize> {
    use super::moment_filter::second;
    let exponent = |s: &Series| Some(second(&s.step[0])? - second(&s.step[1])?);
    let gap = exponent(goal)? - exponent(base)?;
    (0..=6).find(|&d| gap == Q::from_integer(d.into()))
}

/// A corrected proof gives the degree of B and the shape C(m)/C(0).
/// Recompute the scale and all coefficients of B for the next parent.
#[derive(Default)]
pub struct Corrections(Vec<(Series, Series, usize, P)>);

impl Corrections {
    pub fn observe(&mut self, goal: &Series, w: &Transport) -> Option<()> {
        w.check(goal)?;
        if let Some(c) = &w.correction
            && w.boundary[1].degree() == 0
        {
            self.0.push((
                w.base.clone(),
                goal.clone(),
                w.boundary[0].degree(),
                c.scale(&(Q::one() / c.eval_i64(0))),
            ));
        }
        Some(())
    }
    pub fn predict(&self, goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
        self.predict_degree(goal, base, proof, false)
    }
    pub fn predict_degree(
        &self,
        goal: &Series,
        base: &Series,
        proof: &BaseProof,
        infer: bool,
    ) -> Option<Transport> {
        let mut tried = vec![];
        for (source, child, degree, shape) in &self.0 {
            if tried.contains(&(degree, shape))
                || [source, child]
                    .iter()
                    .any(|s| same_terms(s, base) || same_terms(s, goal))
            {
                continue;
            }
            tried.push((degree, shape));
            let d = if infer {
                inferred_degree(goal, base).unwrap_or(*degree)
            } else {
                *degree
            };
            if let Some(w) = corrected(goal, base, proof, d, shape) {
                return Some(w);
            }
        }
        None
    }
}

/// Infer H(0)=1 from H(m+1) U(m) (2m+2) = H(m) V(m) z (2m+1).
/// A normalized polynomial of degree at most six is fixed by seven values.
fn correction_shape([u, v]: &[P; 2], z: &Q) -> Option<P> {
    let mut value = Q::one();
    let mut h = P::one();
    let mut basis = P::one();
    for m in 0..6 {
        let den = u.eval_i64(m) * Q::from_integer((2 * m + 2).into());
        if den.is_zero() {
            return None;
        }
        value *= z * v.eval_i64(m) * Q::from_integer((2 * m + 1).into()) / den;
        basis = basis.mul(&P::from_i64(&[-m, 1])).ok()?;
        h = h.add(&basis.scale(&((&value - h.eval_i64(m + 1)) / basis.eval_i64(m + 1))));
    }
    let lhs = h
        .shift(1)
        .ok()?
        .mul(u)
        .ok()?
        .mul(&P::from_i64(&[2, 2]))
        .ok()?;
    let rhs = h.mul(v).ok()?.mul(&P::from_i64(&[1, 2])).ok()?.scale(z);
    (lhs == rhs).then_some(h)
}

pub fn from_recurrence(goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
    let BaseProof::Moment(w) = proof else {
        return None;
    };
    if !w.half_power {
        return None;
    }
    let shape = correction_shape(&base.step, &w.scale)?;
    let degree = inferred_degree(goal, base)?.max(shape.degree());
    corrected(goal, base, proof, degree, &shape)
}

pub fn fixed_degree(goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
    corrected(
        goal,
        base,
        proof,
        inferred_degree(goal, base)?,
        &P::from_i64(&[1, 2]),
    )
}

pub fn fixed_correction(goal: &Series, base: &Series, proof: &BaseProof) -> Option<Transport> {
    corrected(goal, base, proof, 1, &P::from_i64(&[1, 2]))
}

fn corrected(
    goal: &Series,
    base: &Series,
    proof: &BaseProof,
    degree: usize,
    shape: &P,
) -> Option<Transport> {
    let BaseProof::Moment(w) = proof else {
        return None;
    };
    if !w.half_power
        || goal.kind != base.kind
        || goal.target != base.target
        || goal == base
        || w.scale >= Q::one()
        || base.first.is_zero()
    {
        return None;
    }
    let rad = Q::one() - &w.scale;
    let root = Q::new(rad.numer().sqrt(), rad.denom().sqrt());
    if root.pow(2) != rad {
        return None;
    }
    let factor = shape.scale(&root);
    let mut ratio = &goal.first / &base.first;
    let mut mat = vec![];
    for m in 0..=degree as i64 {
        let [u, v] = base.step.each_ref().map(|p| p.eval_i64(m));
        let [a, b] = goal.step.each_ref().map(|p| p.eval_i64(m));
        if u.is_zero() || v.is_zero() || b.is_zero() {
            return None;
        }
        let step = u / v;
        let x = Q::from_integer(m.into());
        let next = &x + Q::one();
        let mut row: Vec<_> = (0..=degree as i32)
            .map(|i| next.pow(i) * &step - x.pow(i))
            .collect();
        row[0] += factor.eval_i64(m);
        row.push(Q::one() - &ratio);
        mat.push(row);
        ratio *= a / (b * step);
    }
    let sol = super::series::unique(mat, degree + 2, degree + 1)?;
    let result = Transport {
        base: base.clone(),
        proof: proof.clone(),
        boundary: [P::from_coeffs(sol[..=degree].to_vec()), P::one()],
        correction: Some(factor.scale(&sol[0])),
    };
    result.check(goal)?;
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use verify::series::{Moment, TargetKind};
    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }
    #[test]
    fn shape_requires_the_full_recurrence() -> crate::Result<()> {
        let z = q(1) / q(4);
        for d in 0..=6 {
            let mut c = vec![1; d + 1];
            c[d] = 2;
            c[0] = 1;
            let h = P::from_i64(&c);
            let u = h.mul(&P::from_i64(&[1, 2]))?.scale(&z);
            let v = h.shift(1)?.mul(&P::from_i64(&[2, 2]))?;
            assert_eq!(correction_shape(&[u.clone(), v.clone()], &z), Some(h));
            let mut delta = P::one();
            for i in 0..6 {
                delta = delta.mul(&P::from_i64(&[-i, 1]))?;
            }
            assert!(correction_shape(&[u.add(&delta), v], &z).is_none());
        }
        Ok(())
    }
    #[test]
    fn rank_test_all_degrees() {
        for a in 0..=6 {
            for b in 0..=6 {
                let samples = (0..15)
                    .map(|j| (q(j), (q(j).pow(a) + q(3)) / (q(j).pow(b) + q(7))))
                    .collect::<Vec<_>>();
                assert!(possible(&samples));
            }
        }
        let samples = (0..15).map(|j| (q(j), q(j).pow(7))).collect::<Vec<_>>();
        assert!(!possible(&samples));
        assert!(possible(&samples[1..]));
    }
    #[test]
    fn transfer_requires_distinct_parents_and_valid_evidence() -> crate::Result<()> {
        let half = q(1) / q(2);
        let parent = Series {
            kind: TargetKind::PiOverRoot,
            first: q(2),
            target: q(1),
            step: [P::from_i64(&[1, 1]), P::from_i64(&[3, 2])],
        };
        let angle = BaseProof::Moment(Box::new(Moment {
            half_power: false,
            a: 0,
            b: 1,
            d: 2,
            scale: half.clone(),
            radius: half.clone(),
            weight: P::constant(q(2)),
            power: 4,
            primitive: [P::from_i64(&[0, 1]), P::one()],
        }));
        let child = Series {
            first: q(4) / q(3),
            step: [P::from_i64(&[3, 1]), P::from_i64(&[5, 2])],
            ..parent.clone()
        };
        let transfer = linear(&child, &parent, &angle).ok_or("angle transfer")?;
        let mut memory = Library::default();
        let mut bad = transfer.clone();
        bad.boundary[1] = P::zero();
        assert!(memory.observe(&child, &bad).is_none());
        assert!(memory.items.is_empty());
        memory.observe(&child, &transfer).ok_or("learn")?;
        assert!(memory.predict(&child, &parent, &angle).is_none());
        let log = Series {
            kind: TargetKind::Log,
            first: half.clone(),
            target: q(2),
            step: [P::from_i64(&[1, 1]), P::from_i64(&[4, 2])],
        };
        let proof = BaseProof::Moment(Box::new(Moment {
            half_power: false,
            a: 1,
            b: 0,
            d: 1,
            scale: half.clone(),
            radius: half.clone(),
            weight: P::constant(half.clone()),
            primitive: [P::one(), P::from_i64(&[2, -1]).scale(&half)],
            power: 1,
        }));
        let mut goal = Series {
            first: q(3) / q(8),
            step: [P::from_i64(&[8, 6, 1]), P::from_i64(&[18, 12, 2])],
            ..log.clone()
        };
        let found = memory.predict(&goal, &log, &proof).ok_or("log transfer")?;
        found.check(&goal).ok_or("replay")?;
        goal.step[0].coeffs[2] += q(1);
        assert!(memory.predict(&goal, &log, &proof).is_none());
        Ok(())
    }
}
