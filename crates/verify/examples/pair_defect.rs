//! Replay the five positions of a neighboring minor after a positive change.
use expr::{Expr as E, PolyLimits, RelOp, Relation, parse};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
fn replay(kind: usize, delta: i64) -> Result<usize, Box<dyn std::error::Error>> {
    let a = parse("g+1+h")?;
    let den = parse("g^2*(g+1+h)")?;
    let u = E::mk_mul(den.clone(), a);
    let v = parse("g*(g+1+h)*(g+h)")?;
    let w = E::mk_add(parse("h*(2*g+h)")?, E::int(delta));
    let entry = |p: E, q: E, inside: bool| {
        let sum = E::mk_add(p.clone(), q.clone());
        if inside {
            E::mk_add(
                u.clone(),
                E::mk_add(
                    E::mk_mul(v.clone(), sum),
                    E::mk_mul(w.clone(), E::mk_mul(p, q)),
                ),
            )
        } else {
            E::mk_mul(
                den.clone(),
                E::mk_add(E::mk_add(E::var("g"), E::int(1)), sum),
            )
        }
    };
    let p = if matches!(kind, 1 | 3) {
        E::int(0)
    } else {
        E::var("p")
    };
    let q = if matches!(kind, 2 | 3) {
        E::int(0)
    } else {
        E::var("q")
    };
    let at = |i: i64, j: i64| {
        let inside =
            kind != 4 && (!matches!(kind, 1 | 3) || i == 0) && (!matches!(kind, 2 | 3) || j == 0);
        entry(
            E::mk_sub(p.clone(), E::int(i)),
            E::mk_sub(q.clone(), E::int(j)),
            inside,
        )
    };
    let det = E::mk_sub(E::mk_mul(at(0, 1), at(1, 0)), E::mk_mul(at(0, 0), at(1, 1)));
    let target = E::mk_sub(E::mk_mul(den.clone(), den), det);
    let goal = Relation {
        lhs: target.clone(),
        rhs: E::int(0),
        op: if kind == 3 { RelOp::Gt } else { RelOp::Eq },
    };
    let mut assumptions = vec![];
    let mut steps = vec![];
    let base = if kind == 3 {
        for name in ["g-1", "h"] {
            assumptions.push(Relation {
                lhs: parse(name)?,
                op: RelOp::Gt,
                rhs: E::int(0),
            });
        }
        steps.extend([
            R::Assume(0),
            R::Assume(1),
            R::ConstPos(num_rational::BigRational::from_integer(1.into())),
            R::AddNonNeg(0, 2),
            R::AddNonNeg(3, 2),
            R::AddNonNeg(4, 1),
            R::MulPos(3, 3),
            R::MulPos(6, 5),
            R::MulPos(7, 7),
            R::MulPos(0, 1),
            R::MulPos(8, 9),
        ]);
        Some(10)
    } else {
        None
    };
    steps.push(R::PolyIdentity {
        target,
        base,
        ideal_terms: vec![],
    });
    let p = Problem {
        variables: ["g", "h", "p", "q"].map(String::from).to_vec(),
        assumptions,
        goal,
    };
    let cert = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default())?;
    Ok(cert.step_count())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for kind in 0..5 {
        println!("{kind} {}", replay(kind, 0)?);
    }
    for delta in [-1, 1] {
        if replay(0, delta).is_ok() {
            return Err("wrong cross term".into());
        }
    }
    Ok(())
}
