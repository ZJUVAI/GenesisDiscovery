//! Small exact leaves for the transformation planner.
mod centers;
mod sections;
use crate::{sos, sparse_sos};
use algebra::BoxAxis;
use expr::{Expr, Monomial, Poly, PolyLimits};
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use proof::{CertBuilder, Sign};
pub use sections::SectionHistory;
use verify::{L0Rule as R, Problem, ProofCert};

/// Read the tightest coordinate bounds from proved affine facts.
pub(crate) fn bounds(b: &CertBuilder, x: &str) -> Option<(Q, Q)> {
    let mut lo = None;
    let mut hi = None;
    for p in b.nonneg_steps.keys() {
        if p.degree() != 1 || p.num_terms() > 2 {
            continue;
        }
        let Some(a) = p.terms().get(&Monomial::var(x)) else {
            continue;
        };
        if p.num_terms() == 2 && !p.terms().contains_key(&Monomial::one()) {
            continue;
        }
        let v = -p.terms().get(&Monomial::one()).cloned().unwrap_or_default() / a;
        if a.is_positive() {
            lo = Some(lo.map_or(v.clone(), |l: Q| l.max(v)))
        } else {
            hi = Some(hi.map_or(v.clone(), |h: Q| h.min(v)))
        }
    }
    Some((lo?, hi?))
}

fn bernstein(b: &mut CertBuilder, p: &Poly, axes: &[BoxAxis]) -> Option<usize> {
    let coeff = algebra::bernstein(p, axes)?;
    if coeff.iter().any(|(q, _)| q.is_negative()) {
        return None;
    }
    let mut sides = Vec::new();
    for (x, l, h) in axes {
        let left = Expr::mk_sub(Expr::var(x), Expr::Num(l.clone()));
        let right = Expr::mk_sub(Expr::Num(h.clone()), Expr::var(x));
        let n = p
            .terms()
            .keys()
            .filter_map(|m| m.powers().get(x))
            .max()
            .copied()?;
        sides.push((
            b.sign(&left, Sign::Nonnegative)?,
            b.sign(&right, Sign::Nonnegative)?,
            n,
        ));
    }
    let mut sum = None;
    for (q, index) in coeff {
        if q.is_zero() {
            continue;
        }
        let mut id = b.push_step(R::ConstPos(q));
        for ((l, r, n), k) in sides.iter().zip(index) {
            for j in 0..*n {
                id = b.push_step(R::MulNonNeg(id, if j < k { *l } else { *r }))
            }
        }
        sum = Some(match sum {
            None => id,
            Some(i) => b.push_step(R::AddNonNeg(i, id)),
        });
    }
    sum
}

/// Complete squares in the original variables. Lifted constants remain
/// polynomial coefficients. Each reduction retains its equality multipliers.
fn complete(b: &mut CertBuilder, p: &Poly, vars: &[String]) -> Option<usize> {
    let lim = b.limits;
    let mut residual = p.clone();
    let mut terms = Vec::new();
    let mut ideal = Vec::new();
    for _ in 0..vars.len() {
        let mut found = false;
        for v in vars {
            let x = Poly::var(v);
            let sq = x.pow(2, lim).ok()?;
            let a = residual
                .terms()
                .get(sq.terms().keys().next()?)
                .cloned()
                .unwrap_or_default();
            if !a.is_positive() {
                continue;
            }
            let dx = algebra::derivative(&residual, v);
            let linear = dx.scale(&(Q::new(1.into(), 2.into()) / &a));
            if algebra::derivative(&linear, v) != Poly::one() {
                continue;
            }
            let next = residual
                .sub(&linear.pow(2, lim).ok()?.scale(&a), lim)
                .ok()?;
            if next.degree() > 12 || next.num_terms() > 100 {
                return None;
            }
            residual = next;
            terms.push((a, linear));
            if let Some(red) = b.reduce_ideal(&residual, false) {
                residual = red.remainder;
                ideal.extend(red.terms);
            }
            found = true;
            break;
        }
        if !found || residual.is_zero() {
            break;
        }
    }
    let c = residual.as_constant()?;
    if c.is_negative() {
        return None;
    }
    if c.is_positive() {
        terms.push((c, Poly::one()))
    }
    let base = sos::emit_sos_steps(
        &mut b.steps,
        p,
        vec![(None, terms)],
        ideal
            .into_iter()
            .map(|(e, i)| Some((Poly::from_expr(&e, lim).ok()?, i)))
            .collect::<Option<_>>()?,
        &Default::default(),
    );
    Some(base)
}

/// Expand around the unique center that removes the next-to-leading
/// power. Accept only nonnegative multiples of even powers.
fn centered_squares(b: &mut CertBuilder, p: &Poly, x: &str) -> Option<usize> {
    let d = p.degree();
    if !(4..=16).contains(&d) || !d.is_multiple_of(2) {
        return None;
    }
    let coeff = |k| {
        p.terms()
            .iter()
            .find(|(m, _)| m.degree() == k)
            .map(|(_, c)| c.clone())
            .unwrap_or_default()
    };
    let leading = coeff(d);
    if !leading.is_positive() {
        return None;
    }
    let center = -coeff(d - 1) / (Q::from_integer(d.into()) * leading);
    let linear = Poly::var(x)
        .sub(&Poly::constant(center.clone()), b.limits)
        .ok()?;
    let env = [(x.to_owned(), center)].into();
    let mut derivative = p.clone();
    let mut factorial = Q::from_integer(1.into());
    let mut terms = vec![];
    for k in 0..=d {
        let value = derivative.eval_rational(&env)?;
        if !value.is_zero() {
            if k % 2 == 1 || value.is_negative() {
                return None;
            }
            terms.push((value / &factorial, linear.pow(k / 2, b.limits).ok()?));
        }
        derivative = algebra::derivative(&derivative, x);
        factorial *= Q::from_integer((k + 1).into());
    }
    Some(sos::emit_sos_steps(
        &mut b.steps,
        p,
        vec![(None, terms)],
        vec![],
        &Default::default(),
    ))
}

fn nonnegative(b: &mut CertBuilder, p: &Poly, vars: &[String], boxes: bool) -> Option<usize> {
    if let Some(i) = b.sign(&p.to_expr(), Sign::Nonnegative) {
        return Some(i);
    }
    if p.degree() == 2 {
        let basis = sos::gen_monomials(vars, 0, 1);
        if let Some(q) = sparse_sos::quadratic_gram_matrix(p, &basis)
            && let Some(terms) = sos::rational_ldlt(&q, &basis, b.limits)
        {
            return Some(sos::emit_sos_steps(
                &mut b.steps,
                p,
                vec![(None, terms)],
                vec![],
                &Default::default(),
            ));
        }
    }
    if !b.radical_lifts.is_empty()
        && p.degree() <= 4
        && p.num_terms() <= 32
        && let Some(id) = complete(b, p, vars)
    {
        return Some(id);
    }
    if let Some((q, f)) = algebra::binomial_square(p, b.limits) {
        let c = b.push_step(R::ConstPos(q));
        let sq = b.push_step(R::SquareNonNeg(f.to_expr()));
        return Some(b.push_step(R::MulNonNeg(c, sq)));
    }
    let actual = p.to_expr().free_vars();
    if actual.len() > 1 {
        let factor = algebra::common_factor([p]);
        if factor.degree() > 0
            && let Some((q, r)) = algebra::divide(p, &factor, b.limits)
            && r.is_zero()
            && let Some(i) = b.sign(&factor.to_expr(), Sign::Nonnegative)
            && let Some(j) = nonnegative(b, &q, vars, boxes)
        {
            return Some(b.push_step(R::MulNonNeg(i, j)));
        }
    }
    if actual.len() == 1
        && p.degree() <= 16
        && let Some((factor, rem)) = algebra::square_factor(p, actual.first()?, b.limits)
        && let Some(id) = nonnegative(b, &rem, vars, boxes)
    {
        let sq = b.push_step(R::SquareNonNeg(factor.to_expr()));
        return Some(b.push_step(R::MulNonNeg(sq, id)));
    }
    if actual.len() == 1
        && let Some(id) = centered_squares(b, p, actual.first()?)
    {
        return Some(id);
    }
    if (2..=4).contains(&actual.len()) && p.degree() <= 16 && p.num_terms() <= 96 {
        for x in &actual {
            let start = b.steps.len();
            if let Some(id) = centers::prove_shift(b, p, x, boxes) {
                return Some(id);
            }
            if b.steps.len() > start + 256 {
                break;
            }
        }
    }
    if !boxes || actual.is_empty() || actual.len() > 4 {
        return None;
    }
    let axes = actual
        .into_iter()
        .map(|x| {
            let (l, h) = bounds(b, &x)?;
            Some((x, l, h))
        })
        .collect::<Option<Vec<_>>>()?;
    bernstein(b, p, &axes)
}

pub(crate) fn prove(p: &Problem, boxes: bool, ideal: bool, separate: bool) -> Option<ProofCert> {
    let lim = PolyLimits::default();
    let (mut b, target, vars, strict) = sparse_sos::lower_poly_target(p, lim)?;
    if strict || target.num_terms() > 96 || target.degree() > 16 {
        return None;
    }
    if let Some(id) = nonnegative(&mut b, &target, &p.variables, boxes) {
        let cert = b.finish(id);
        if p.check_proof(&cert, lim).is_ok() {
            return Some(cert);
        }
    }
    if boxes
        && separate
        && let Some(c) = sections::propose(p, &target, &b)
    {
        return Some(c);
    }
    if !ideal || b.eq_steps.is_empty() {
        return None;
    }
    let red = b.reduce_ideal(&target, true)?;
    if red.terms.is_empty()
        || (red.remainder.degree(), red.remainder.num_terms())
            >= (target.degree(), target.num_terms())
    {
        return None;
    }
    let id = nonnegative(&mut b, &red.remainder, &p.variables, boxes)
        .or_else(|| newton(&mut b, &red.remainder))
        .or_else(|| quotient_sos(&mut b, &red.remainder, &vars))?;
    let id = b.push_step(R::PolyIdentity {
        target: target.to_expr(),
        base: Some(id),
        ideal_terms: red.terms,
    });
    let cert = b.finish(id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}

/// Keep standard monomials in the Gram basis and retain explicit equality multipliers.
fn quotient_sos(b: &mut CertBuilder, p: &Poly, vars: &[String]) -> Option<usize> {
    if vars.len() > 4
        || b.eq_steps.len() > 4
        || p.degree() > 6
        || p.degree() < 2
        || p.num_terms() > 32
    {
        return None;
    }
    let degree = p.degree().next_multiple_of(2);
    let basis = sos::gen_monomials(vars, 0, degree / 2);
    let mut kept = Vec::new();
    for m in &basis {
        let t = Poly::from_terms([(m.clone(), Q::from_integer(1.into()))].into());
        if b.reduce_ideal(&t, false)?.remainder == t {
            kept.push(m.clone())
        }
    }
    if kept.len() >= basis.len() || kept.len() > 18 || kept.is_empty() {
        return None;
    }
    let block = sos::WeightBlock {
        poly: Poly::one(),
        step_id: None,
        basis: kept,
    };
    let eqs: Vec<_> = b.eq_steps.iter().map(|(q, i)| (q.clone(), *i)).collect();
    let (blocks, terms) = sos::solve_weighted_sos(p, degree, &[block], &eqs, vars, b.limits)?;
    Some(sos::emit_sos_steps(
        &mut b.steps,
        p,
        blocks,
        terms,
        &Default::default(),
    ))
}

fn newton(b: &mut CertBuilder, target: &Poly) -> Option<usize> {
    let vars: Vec<_> = target.to_expr().free_vars().into_iter().collect();
    if vars.is_empty()
        || vars.len() > 5
        || target.degree() > 8
        || !target.degree().is_multiple_of(2)
    {
        return None;
    }
    let basis = sos::gen_monomials(&vars, 0, target.degree() / 2);
    let reduced = algebra::newton_basis(target, &basis, &vars);
    if reduced.is_empty() || reduced.len() > 24 || reduced.len() >= basis.len() {
        return None;
    }
    let block = sos::WeightBlock {
        poly: Poly::one(),
        step_id: None,
        basis: reduced,
    };
    let (blocks, eq) =
        sos::solve_weighted_sos(target, target.degree(), &[block], &[], &vars, b.limits)?;
    Some(sos::emit_sos_steps(
        &mut b.steps,
        target,
        blocks,
        eq,
        &Default::default(),
    ))
}

pub(crate) fn support(p: &Problem, target: &Poly) -> Option<ProofCert> {
    let mut b = CertBuilder::new(PolyLimits::default());
    let id = newton(&mut b, target)?;
    let c = b.finish(id);
    p.check_proof(&c, b.limits).ok()?;
    Some(c)
}

/// Compare nonnegative polynomials by squaring. Split the reduced
/// difference by coefficient sign and prove both new sides nonnegative.
fn compare(b: &mut CertBuilder, l: &Poly, r: &Poly, fuel: u8) -> Option<usize> {
    if fuel == 0 || l.num_terms() + r.num_terms() > 16 {
        return None;
    }
    let lim = b.limits;
    let lhs_nonneg = b.sign(&l.to_expr(), Sign::Nonnegative)?;
    let rhs_nonneg = b.sign(&r.to_expr(), Sign::Nonnegative)?;
    let diff = l.pow(2, lim).ok()?.sub(&r.pow(2, lim).ok()?, lim).ok()?;
    if diff.degree() > 12 || diff.num_terms() > 64 {
        return None;
    }
    let red = b.reduce_ideal(&diff, false)?;
    if red.terms.is_empty() {
        return None;
    }
    let t = &red.remainder;
    let base = if let Some(i) = b.sign(&t.to_expr(), Sign::Nonnegative) {
        i
    } else if let Some((weight, factor)) = algebra::binomial_square(t, lim) {
        let sq = b.push_step(R::SquareNonNeg(factor.to_expr()));
        let c = b.push_step(R::ConstPos(weight));
        b.push_step(R::MulNonNeg(c, sq))
    } else {
        let positive = Poly::from_terms(
            t.terms()
                .iter()
                .filter(|(_, q)| q.is_positive())
                .map(|(m, q)| (m.clone(), q.clone()))
                .collect(),
        );
        let negative = positive.sub(t, lim).ok()?;
        compare(b, &positive, &negative, fuel - 1)?
    };
    let sq_diff = b.push_step(R::PolyIdentity {
        target: diff.to_expr(),
        base: Some(base),
        ideal_terms: red.terms,
    });
    Some(b.push_step(R::NonNegSquareDiff {
        lhs_nonneg,
        rhs_nonneg,
        sq_diff,
    }))
}

pub(crate) fn radical_comparison(p: &Problem) -> Option<ProofCert> {
    let lim = PolyLimits::default();
    let (mut b, l, r) = proof::lift_roots(p, lim, true)?;
    if b.radical_lifts.is_empty() || b.radical_lifts.len() > 8 {
        return None;
    }
    let (l, r) = if p.goal.op == expr::RelOp::Le {
        (r, l)
    } else {
        (l, r)
    };
    let i = compare(
        &mut b,
        &Poly::from_expr(&l, lim).ok()?,
        &Poly::from_expr(&r, lim).ok()?,
        3,
    )?;
    let c = b.finish(i);
    p.check_proof(&c, lim).ok()?;
    Some(c)
}

/// Fraction-free symmetric elimination on lifted quadratic forms.
/// For P = a*x^2 + b*x + c, prove 4*a*P = (2*a*x+b)^2 + R.
/// Each pivot must have a strict L0 proof. Restore all ideal multipliers.
fn eliminate(b: &mut CertBuilder, p: &Poly, vars: &[String]) -> Option<usize> {
    let lim = b.limits;
    if p.is_zero() {
        return Some(b.push_step(R::SquareNonNeg(Expr::int(0))));
    }
    if let Some(i) = b.sign(&p.to_expr(), Sign::Nonnegative) {
        return Some(i);
    }
    if p.num_terms() > 96 || p.degree() > 16 {
        return None;
    }
    for (i, x) in vars.iter().enumerate() {
        let linear = algebra::derivative(p, x);
        let twice = algebra::derivative(&linear, x);
        if twice.is_zero()
            || vars
                .iter()
                .any(|v| !algebra::derivative(&twice, v).is_zero())
        {
            continue;
        }
        let m = twice.scale(&Q::from_integer(2.into()));
        let Some(pos) = b.sign(&m.to_expr(), Sign::Positive) else {
            continue;
        };
        let product = m.mul(p, lim).ok()?;
        let residual = product.sub(&linear.pow(2, lim).ok()?, lim).ok()?;
        let (r, terms) = match b.reduce_ideal(&residual, false) {
            Some(red) => (red.remainder, red.terms),
            None => (residual, vec![]),
        };
        let mut rest = vars.to_vec();
        rest.remove(i);
        let child = eliminate(b, &r, &rest)?;
        let square = b.push_step(R::SquareNonNeg(linear.to_expr()));
        let sum = b.push_step(R::AddNonNeg(square, child));
        let id = b.push_step(R::PolyIdentity {
            target: product.to_expr(),
            base: Some(sum),
            ideal_terms: terms,
        });
        return Some(b.push_step(R::DivPosFactor {
            product_step: id,
            pos_factor_step: pos,
            quotient: p.to_expr(),
        }));
    }
    None
}
pub fn quadratic(p: &Problem, lim: PolyLimits) -> Option<ProofCert> {
    if p.variables.len() > 8 || !(p.goal.lhs.has_radicals() || p.goal.rhs.has_radicals()) {
        return None;
    }
    let (mut b, target, _, strict) = sparse_sos::lower_poly_target(p, lim)?;
    if strict
        || b.radical_lifts
            .iter()
            .any(|r| !r.radicand.free_vars().is_empty())
    {
        return None;
    }
    let id = eliminate(&mut b, &target, &p.variables)?;
    let cert = b.finish(id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}
