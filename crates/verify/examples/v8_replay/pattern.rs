//! Rebuild the state equation from the mask. Use L0 polynomial identities
//! for the three signed minors and for the law applied to arbitrary data.
use expr::{Expr as E, Poly, RelOp, Relation};
use verify::{L0Rule, Problem, ProofCert, verify_proof};

fn identity(left: E, right: E) -> Option<()> {
    let target = E::mk_sub(left, right);
    let problem = Problem {
        variables: target.free_vars().into_iter().collect(),
        assumptions: vec![],
        goal: Relation {
            lhs: target.clone(),
            op: RelOp::Eq,
            rhs: E::int(0),
        },
    };
    let proof = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
        steps: vec![L0Rule::PolyIdentity {
            target,
            base: None,
            ideal_terms: vec![],
        }],
        conclusion: 0,
    };
    verify_proof(&problem, &proof, Default::default()).ok()?;
    Some(())
}

pub fn check(law: &[E; 3], (mask, terms): &(u16, Vec<usize>)) -> Option<()> {
    if mask & 240 == 0 || terms.is_empty() || terms.len() > 16 || terms.iter().any(|&i| i >= 16) {
        return None;
    }
    for coefficient in law {
        let p = Poly::from_expr(coefficient, Default::default()).ok()?;
        for m in p.terms().keys() {
            let n = *m.powers().get("n").unwrap_or(&0);
            let x = *m.powers().get("x").unwrap_or(&0);
            if n > 3 || x > 3 || !terms.contains(&((4 * n + x) as usize)) {
                return None;
            }
        }
    }
    let add = E::mk_add;
    let mul = E::mk_mul;
    let entry = |i: usize, step: i64| {
        let v = |j: usize| {
            if mask & (1 << (4 * i + j)) != 0 {
                E::var(format!("v{}", 4 * i + j))
            } else {
                E::int(0)
            }
        };
        let n = add(E::var("n"), E::int(step));
        add(
            add(v(0), mul(n.clone(), v(1))),
            mul(E::var("x"), add(v(2), mul(n, v(3)))),
        )
    };
    let [a, b, c, d] = [0, 1, 2, 3].map(|i| entry(i, 0));
    let e = entry(0, 1);
    let f = entry(1, 1);
    let det = E::mk_sub(mul(a.clone(), d.clone()), mul(b.clone(), c.clone()));
    identity(law[0].clone(), mul(det, f.clone()))?;
    identity(
        law[1].clone(),
        E::mk_neg(add(mul(e.clone(), b.clone()), mul(f.clone(), d.clone()))),
    )?;
    identity(law[2].clone(), b.clone())?;
    let u = E::var("u");
    let v = E::var("v");
    let next = add(mul(a, u.clone()), mul(b, v.clone()));
    let second = add(
        mul(e, next.clone()),
        mul(f, add(mul(c, u.clone()), mul(d, v))),
    );
    identity(
        add(
            add(mul(law[0].clone(), u), mul(law[1].clone(), next)),
            mul(law[2].clone(), second),
        ),
        E::int(0),
    )
}

// A nonzero coefficient outside the proposed set prevents universal
// containment. Verify the entire polynomial identity before inspecting it.
pub fn exclusion(law: &[E; 3], (mask, terms): &(u16, Vec<usize>)) -> Option<()> {
    if terms.is_empty() || terms.len() > 16 || terms.iter().any(|&i| i >= 16) {
        return None;
    }
    check(law, &(*mask, (0..16).collect()))?;
    for coefficient in law {
        let p = Poly::from_expr(coefficient, Default::default()).ok()?;
        for m in p.terms().keys() {
            let n = *m.powers().get("n").unwrap_or(&0);
            let x = *m.powers().get("x").unwrap_or(&0);
            if !terms.contains(&((4 * n + x) as usize)) {
                return Some(());
            }
        }
    }
    None
}
