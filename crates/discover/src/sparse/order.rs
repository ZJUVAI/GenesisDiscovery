//! Prove a polynomial by splitting on coordinate order. In each cone,
//! expand in the minimum coordinate and successive nonnegative differences.
use super::*;
use proof::CertBuilder;
use verify::{CaseSplitCert, L0Rule as L, ProofCert};

fn homogeneous(p: &Poly) -> Option<Poly> {
    let lim = Default::default();
    let avg = poly(&sum()).ok()?.scale(&q(1, 3));
    let degree = |m: &expr::Monomial| m.degree() - m.powers().get("k").copied().unwrap_or(0);
    let d = p.terms().keys().map(degree).max()?;
    let mut h = Poly::zero();
    for (m, c) in p.terms() {
        let t = Poly::from_terms([(m.clone(), c.clone())].into());
        h = h
            .add(&t.mul(&avg.pow(d - degree(m), lim).ok()?, lim).ok()?, lim)
            .ok()?;
    }
    Some(h)
}

fn inline_delta_cert(
    b: &mut CertBuilder,
    cert: &ProofCert,
    back: &BTreeMap<String, E>,
    delta_steps: &[usize; 3],
) -> Option<usize> {
    if cert.case_split.is_some()
        || cert.homogenization.is_some()
        || !cert.radical_lifts.is_empty()
        || !cert.denom_guards.is_empty()
    {
        return None;
    }
    let mut map = Vec::with_capacity(cert.steps.len());
    for rule in &cert.steps {
        let translated = match rule {
            L::Assume(i) => {
                map.push(*delta_steps.get(*i)?);
                continue;
            }
            L::ConstPos(q) => L::ConstPos(q.clone()),
            L::ConstZero => L::ConstZero,
            L::SquareNonNeg(x) => L::SquareNonNeg(x.substitute(back)),
            L::AddNonNeg(x, y) => L::AddNonNeg(*map.get(*x)?, *map.get(*y)?),
            L::MulNonNeg(x, y) => L::MulNonNeg(*map.get(*x)?, *map.get(*y)?),
            L::MulPos(x, y) => L::MulPos(*map.get(*x)?, *map.get(*y)?),
            L::WeakenGtToGe(x) => L::WeakenGtToGe(*map.get(*x)?),
            L::InvertPos(x) => L::InvertPos(*map.get(*x)?),
            L::InvertNeg(x) => L::InvertNeg(*map.get(*x)?),
            L::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => L::DivPosFactor {
                product_step: *map.get(*product_step)?,
                pos_factor_step: *map.get(*pos_factor_step)?,
                quotient: quotient.substitute(back),
            },
            L::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => L::NonNegSquareDiff {
                lhs_nonneg: *map.get(*lhs_nonneg)?,
                rhs_nonneg: *map.get(*rhs_nonneg)?,
                sq_diff: *map.get(*sq_diff)?,
            },
            L::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => L::PolyIdentity {
                target: target.substitute(back),
                base: match base {
                    Some(x) => Some(*map.get(*x)?),
                    None => None,
                },
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(e, idx)| Some((e.substitute(back), *map.get(*idx)?)))
                    .collect::<Option<Vec<_>>>()?,
            },
            L::RadicalNonNeg(_) | L::RadicalEq(_) | L::HomogUnit => return None,
        };
        map.push(b.push_step(translated));
    }
    map.get(cert.conclusion).copied()
}

fn prove_cone_poly(
    b: &mut CertBuilder,
    poly_delta: &Poly,
    back: &BTreeMap<String, E>,
    use_sos: bool,
) -> Option<usize> {
    if !poly_delta.terms().values().any(Signed::is_negative) {
        return b.prove_nonneg(&poly_delta.to_expr().substitute(back));
    }
    if !use_sos {
        return None;
    }
    let delta_steps = [
        b.prove_nonneg(back.get("delta0")?)?,
        b.prove_nonneg(back.get("delta1")?)?,
        b.prove_nonneg(back.get("delta2")?)?,
    ];
    let delta_prob = Problem {
        variables: vec!["delta0".into(), "delta1".into(), "delta2".into()],
        assumptions: vec![
            ge(E::var("delta0"), E::int(0)),
            ge(E::var("delta1"), E::int(0)),
            ge(E::var("delta2"), E::int(0)),
        ],
        goal: ge(poly_delta.to_expr(), E::int(0)),
    };
    let deg = poly_delta
        .terms()
        .keys()
        .map(expr::Monomial::degree)
        .max()
        .unwrap_or(0);
    let sos_deg = deg.clamp(4, 8);
    let cert =
        prover::sos::prove_inequality_sos_no_homog(&delta_prob, 2, sos_deg, 3, Default::default())?;
    inline_delta_cert(b, &cert, back, &delta_steps)
}

fn leaf(
    p: &Problem,
    order: &[usize],
    h: &Poly,
    target: &Poly,
    eq: Option<(usize, &Poly)>,
    use_sos: bool,
) -> Option<ProofCert> {
    let lim = Default::default();
    let mut forward = BTreeMap::new();
    let mut back = BTreeMap::new();
    let mut acc = E::int(0);
    for (i, &j) in order.iter().enumerate() {
        let name = format!("delta{i}");
        let x = E::var(V[j]);
        acc = E::mk_add(acc, E::var(&name));
        forward.insert(V[j].to_owned(), acc.clone());
        back.insert(
            name,
            if i == 0 {
                x
            } else {
                E::mk_sub(x, E::var(V[order[i - 1]]))
            },
        );
    }
    let pos = poly(&h.to_expr().substitute(&forward)).ok()?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(p);
    if !b.guard_all_denominators(&p.goal.lhs) || !b.guard_all_denominators(&p.goal.rhs) {
        return None;
    }
    // A coefficient affine in k is nonnegative on a finite interval
    // if both endpoint values are nonnegative. On a ray check the slope.
    let base = if p.variables.iter().any(|x| x == "k") {
        let k = E::var("k");
        let lo = p.assumptions.iter().find_map(|a| match (&a.lhs, &a.rhs) {
            (x, E::Num(t)) if x == &k && a.op == RelOp::Ge => Some(t.clone()),
            _ => None,
        })?;
        let hi = p.assumptions.iter().find_map(|a| match (&a.lhs, &a.rhs) {
            (E::Num(t), x) if x == &k && a.op == RelOp::Ge => Some(t.clone()),
            _ => None,
        });
        let at = |v: Q| poly(&pos.to_expr().substitute(&[("k".into(), E::Num(v))].into())).ok();
        let l = at(lo.clone())?;
        let l_step = prove_cone_poly(&mut b, &l, &back, use_sos)?;
        let right_step = b.prove_nonneg(&E::mk_sub(k.clone(), E::Num(lo.clone())))?;
        if let Some(u) = hi {
            if lo >= u {
                return None;
            }
            let u_step = prove_cone_poly(&mut b, &at(u.clone())?, &back, use_sos)?;
            let left_w = b.prove_nonneg(&E::mk_sub(E::Num(u.clone()), k))?;
            let t1 = b.push_step(L::MulNonNeg(l_step, left_w));
            let t2 = b.push_step(L::MulNonNeg(u_step, right_step));
            let sum_step = b.push_step(L::AddNonNeg(t1, t2));
            let scale = b.push_step(L::ConstPos((&u - &lo).recip()));
            b.push_step(L::MulNonNeg(scale, sum_step))
        } else {
            let slope = at(lo + Q::one())?.sub(&l, lim).ok()?;
            let slope_step = prove_cone_poly(&mut b, &slope, &back, use_sos)?;
            let t2 = b.push_step(L::MulNonNeg(slope_step, right_step));
            b.push_step(L::AddNonNeg(l_step, t2))
        }
    } else {
        prove_cone_poly(&mut b, &pos, &back, use_sos)?
    };
    let mut ideal_terms = vec![];
    if let Some((idx, d)) = eq {
        let (quotient, rem) = algebra::divide(&target.sub(h, lim).ok()?, d, lim)?;
        if !rem.is_zero() {
            return None;
        }
        ideal_terms.push((quotient.to_expr(), b.push_step(L::Assume(idx))));
    }
    let end = b.push_step(L::PolyIdentity {
        target: target.to_expr(),
        base: Some(base),
        ideal_terms,
    });
    Some(b.finish(end))
}

fn tree(
    p: &Problem,
    orders: &[Vec<usize>],
    h: &Poly,
    target: &Poly,
    eq: Option<(usize, &Poly)>,
    use_sos: bool,
) -> Option<ProofCert> {
    if let [order] = orders {
        return leaf(p, order, h, target, eq, use_sos);
    }
    for (i, x) in V.iter().enumerate() {
        for (j, y) in V.iter().enumerate().skip(i + 1) {
            let (left, right): (Vec<_>, Vec<_>) = orders
                .iter()
                .cloned()
                .partition(|o| o.iter().position(|&v| v == i) > o.iter().position(|&v| v == j));
            if left.is_empty() || right.is_empty() {
                continue;
            }
            let split = E::mk_sub(E::var(*x), E::var(*y));
            let branch = |subset: &[Vec<usize>], x: E| {
                let mut sub = p.clone();
                sub.assumptions.push(ge(x, E::int(0)));
                tree(&sub, subset, h, target, eq, use_sos).map(Box::new)
            };
            let cases = CaseSplitCert {
                nonneg_branch: branch(&left, split.clone())?,
                nonpos_branch: branch(&right, E::mk_neg(split.clone()))?,
                split_expr: split,
            };
            let mut c = CertBuilder::new(Default::default()).finish(0);
            c.case_split = Some(Box::new(cases));
            return Some(c);
        }
    }
    None
}

fn prove_inner(p: &Problem, use_sos: bool) -> Option<ProofCert> {
    let lim = Default::default();
    let (target, den) =
        Poly::rational_from_expr(&E::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone()), lim).ok()?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(p);
    b.prove_pos(&den.to_expr())?;
    let d = poly(&E::mk_sub(sum(), E::int(3))).ok()?;
    let eq = p
        .assumptions
        .iter()
        .position(|r| *r == constraint())
        .map(|idx| (idx, &d));
    let h = if eq.is_some() {
        homogeneous(&target)?
    } else {
        target.clone()
    };
    let orders = vec![
        vec![0, 1, 2],
        vec![0, 2, 1],
        vec![1, 0, 2],
        vec![1, 2, 0],
        vec![2, 0, 1],
        vec![2, 1, 0],
    ];
    let c = tree(p, &orders, &h, &target, eq, use_sos)?;
    p.check_proof(&c, lim).ok()?;
    Some(c)
}

pub(super) fn prove(p: &Problem) -> Option<ProofCert> {
    prove_inner(p, false)
}

pub(super) fn prove_with_sos(p: &Problem) -> Option<ProofCert> {
    prove_inner(p, true)
}
