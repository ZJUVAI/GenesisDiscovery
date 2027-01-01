//! Cancel common factors symbolically before trying to prove positivity.
//! Never cancel a factor in a proof unless the verifier knows its sign.
use super::{R, Sign, nonnegative, sparse_sos};
use crate::exact::Q;
use expr::{Poly, PolyLimits};
use num_traits::Signed;
use verify::{Problem, ProofCert};

pub(super) type Bound<'a> = ((&'a Poly, Q), Poly);

fn paths(rows: &[Bound<'_>], cols: &[Bound<'_>]) -> Option<Poly> {
    let cap = PolyLimits::default();
    if rows.len() == 1 || cols.len() == 1 {
        return Some(Poly::one());
    }
    let mut a = paths(&rows[1..], cols)?;
    for (_, u) in &cols[1..] {
        a = a.mul(&u.sub(&rows[0].1, cap).ok()?, cap).ok()?;
    }
    let mut b = paths(rows, &cols[1..])?;
    for (_, l) in &rows[1..] {
        b = b.mul(&cols[0].1.sub(l, cap).ok()?, cap).ok()?;
    }
    a.add(&b, cap).ok()
}

fn quotient(p: &Poly, q: &Poly) -> Option<Poly> {
    let (v, r) = algebra::divide(p, q, PolyLimits::default())?;
    r.is_zero().then_some(v)
}

fn fraction(rows: &[Bound<'_>], cols: &[Bound<'_>]) -> Option<(Poly, Poly)> {
    let cap = PolyLimits::default();
    for (_, l) in rows {
        if cols.iter().any(|(_, u)| u == l) {
            return Some((l.clone(), Poly::one()));
        }
    }
    let d = paths(rows, cols)?;
    if d.is_zero() {
        return None;
    }
    let mut a = paths(&rows[1..], cols)?;
    for (_, u) in cols {
        a = a.mul(&u.sub(&rows[0].1, cap).ok()?, cap).ok()?;
    }
    let g = algebra::univariate_gcd(&d, &a, cap)?;
    let d = quotient(&d, &g)?;
    let numerator = rows[0]
        .1
        .mul(&d, cap)
        .ok()?
        .add(&quotient(&a, &g)?, cap)
        .ok()?;
    Some((numerator, d))
}

fn positive(b: &mut proof::CertBuilder, p: &Poly, x: &str) -> Option<usize> {
    if let Some(id) = b.prove_pos(&p.to_expr()) {
        return Some(id);
    }
    // Each basis monomial is nonnegative. Its binomial multiplier
    // in the expansion of the constant one is at most 2^degree / width^degree.
    let (lo, hi) = crate::exact::bounds(b, x)?;
    let width = &hi - &lo;
    let least = algebra::bernstein(p, &[(x.into(), lo, hi)])?
        .into_iter()
        .map(|v| v.0)
        .min()?;
    if !least.is_positive() {
        return None;
    }
    let q = least * (width / Q::from_integer(2.into())).pow(p.degree() as i32)
        / Q::from_integer(2.into());
    let rest = p.sub(&Poly::constant(q.clone()), b.limits).ok()?;
    let id = nonnegative(b, &rest, &[x.to_owned()], true)?;
    let c = b.push_step(R::ConstPos(q));
    Some(b.push_step(R::AddNonNeg(id, c)))
}

pub(super) fn propose(
    p: &Problem,
    x: &str,
    rows: &[Bound<'_>],
    cols: &[Bound<'_>],
) -> Option<ProofCert> {
    let cap = PolyLimits::default();
    let (mut b, target, _, strict) = sparse_sos::lower_poly_target(p, cap)?;
    if strict {
        return None;
    }
    let (mut num, mut den) = fraction(rows, cols)?;
    let (lo, _) = crate::exact::bounds(&b, x)?;
    if den
        .eval_rational(&[(x.to_owned(), lo)].into())?
        .is_negative()
    {
        num = num.neg();
        den = den.neg();
    }
    let pos = positive(&mut b, &den, x)?;
    let mut sum = None;
    for (side, bounds) in [rows, cols].into_iter().enumerate() {
        for ((weight, scale), bound) in bounds {
            let mut c = num.sub(&bound.mul(&den, cap).ok()?, cap).ok()?;
            if side == 1 {
                c = c.neg();
            }
            if c.is_zero() {
                continue;
            }
            let coeff = nonnegative(&mut b, &c.scale(scale), &[x.to_owned()], true)?;
            let w = b.sign(&weight.to_expr(), Sign::Nonnegative)?;
            let term = b.push_step(R::MulNonNeg(w, coeff));
            sum = Some(match sum {
                None => term,
                Some(prev) => b.push_step(R::AddNonNeg(prev, term)),
            });
        }
    }
    let id = b.push_step(R::DivPosFactor {
        product_step: sum?,
        pos_factor_step: pos,
        quotient: target.to_expr(),
    });
    let cert = b.finish(id);
    p.check_proof(&cert, cap).ok()?;
    Some(cert)
}

#[test]
fn touching_bounds() -> Result<(), Box<dyn std::error::Error>> {
    use expr::parse_relation;
    let cap = PolyLimits::default();
    let mut stats = [0; 4];
    for t in ["x", "1-x", "2*x-1"] {
        for k in 4..=7 {
            for (group, (a, c)) in [(1, 2), (0, 0), (1, -2)].into_iter().enumerate() {
                let goal = format!("({a}*a+{k}*b+({c})*c+3*d)*({t})^2+(a+b-c-d)*(1+({t})^2)>=0");
                let p = Problem {
                    variables: ["x", "a", "b", "c", "d"].map(String::from).to_vec(),
                    assumptions: [
                        "x>=0",
                        "1-x>=0",
                        "a>=0",
                        "b>=0",
                        "c>=0",
                        "d>=0",
                        "a+b-c-d>=0",
                    ]
                    .into_iter()
                    .map(parse_relation)
                    .collect::<Result<_, _>>()?,
                    goal: parse_relation(&goal)?,
                };
                let (b, f, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                let blocks = super::super::sections(&f, "x").ok_or("blocks")?;
                let weights = b
                    .nonneg_steps
                    .keys()
                    .filter(|v| !v.to_expr().free_vars().contains("x"))
                    .collect::<Vec<_>>();
                let result = super::propose(&p, "x", &blocks, &weights);
                if group == 2 {
                    assert!(result.is_none());
                    let assignment = [
                        ("x", if t == "x" { 1 } else { 0 }),
                        ("a", 1),
                        ("b", 0),
                        ("c", 1),
                        ("d", 0),
                    ]
                    .into_iter()
                    .map(|(v, k)| (v.to_owned(), Q::from_integer(k.into())))
                    .collect();
                    verify::verify_counterexample(
                        &p,
                        &verify::CounterexampleCert {
                            assignment,
                            precision_bits: 128,
                        },
                    )?;
                    stats[2] += 1;
                } else {
                    if let Some(cert) = result {
                        verify::verify_proof(&p, &cert, cap)?;
                        stats[group] += 1;
                    }
                    if let Some(cert) = super::super::propose(&p, &f, &b) {
                        verify::verify_proof(&p, &cert, cap)?;
                        stats[3] += 1;
                    }
                }
            }
        }
    }
    println!("touch, identical, counterexample, planner {stats:?}");
    assert_eq!(stats, [12, 12, 12, 24]);
    Ok(())
}
