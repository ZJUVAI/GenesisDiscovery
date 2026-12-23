use expr::{
    Expr,
    analysis::{Approach, Limit, Map, Target},
    logic::{Formula as F, Lower, Sort, Statement},
    objects::{Identity, Object as O},
    parse, parse_relation,
};
use prover::{
    engine::{Standard, derive, sharp},
    theory::limit,
};
use verify::{
    Problem,
    logic::{Goal, Rule},
    optimum::Status,
};
type Test = Result<(), Box<dyn std::error::Error>>;

#[test]
fn coordinate_semantics() -> Test {
    let id = |sort, lhs, rhs| Identity {
        variables: vec![("z".into(), sort)],
        assumptions: vec![],
        lhs,
        rhs,
    };
    let z = O::Symbol("z".into());
    let transpose = |x| O::Transpose(Box::new(x));
    let conj = |x| O::Conjugate(Box::new(x));
    let mul = |a, b| O::Mul(Box::new(a), Box::new(b));
    let m = transpose(mul(transpose(z.clone()), z.clone()));
    let i = O::Complex(Expr::int(0), Expr::int(1));
    for statement in [
        id(Sort::Complex, conj(conj(z.clone())), z.clone()),
        id(
            Sort::Complex,
            mul(i.clone(), i),
            O::Complex(Expr::int(-1), Expr::int(0)),
        ),
        id(Sort::Matrix(2, 3), m, mul(transpose(z.clone()), z.clone())),
        id(
            Sort::Vector(2),
            mul(
                O::Matrix(vec![
                    vec![Expr::int(1), Expr::int(0)],
                    vec![Expr::int(0), Expr::int(1)],
                ]),
                z.clone(),
            ),
            z.clone(),
        ),
    ] {
        let proof = derive(
            &statement,
            &Standard::default(),
            &Default::default(),
            &Default::default(),
        )
        .ok_or("coordinate proof")?;
        assert_eq!(proof.check_source(&statement), Some(()));
    }
    assert!(
        id(Sort::Matrix(2, 3), mul(z.clone(), z.clone()), z.clone())
            .statement()
            .is_none()
    );
    assert!(
        id(Sort::Complex, transpose(z.clone()), z)
            .statement()
            .is_none()
    );
    Ok(())
}
#[test]
fn application_preserves_domain_and_sort() -> Test {
    let f = Map {
        parameter: "n".into(),
        domain: Sort::Nat,
        body: Expr::int(1),
    };
    assert!(f.apply(&Default::default(), &Expr::int(-1)).is_none());
    let s = Identity {
        variables: vec![],
        assumptions: vec![],
        lhs: O::Apply(
            Map {
                domain: Sort::Real,
                ..f
            },
            parse("1/0")?,
        ),
        rhs: O::Scalar(Expr::int(1)),
    };
    assert!(
        derive(
            &s,
            &Standard::default(),
            &Default::default(),
            &Default::default()
        )
        .is_none()
    );
    Ok(())
}
#[test]
fn elimination_generates_sharp_bound_without_a_supplied_point() -> Test {
    for (a, g, status) in [
        ("x>0", "x>=0", Status::Unattained),
        ("x>=0", "x>=0", Status::Attained),
        ("x<1", "x<=1", Status::Unattained),
        ("x^2=2", "x^2>=2", Status::Attained),
    ] {
        let p = Problem {
            variables: vec!["x".into()],
            assumptions: vec![parse_relation(a)?],
            goal: parse_relation(g)?,
        };
        let proof = sharp(&p, &Default::default(), &Default::default()).ok_or(g.to_string())?;
        assert_eq!(proof.check(&p), Some(status));
    }
    Ok(())
}
#[test]
fn induction_requires_a_fresh_natural_and_both_premises() -> Test {
    let s = Statement {
        variables: vec![("y".into(), Sort::Int)],
        assumptions: vec![],
        goal: F::Forall(
            Sort::Nat,
            Box::new(F::atom(Expr::var("#0"), expr::RelOp::Ge, Expr::int(0))),
        ),
    };
    let g = Goal::new(&s).ok_or("scope")?;
    assert!(g.expand(&Rule::Induct("y".into())).is_none());
    let sub = g.expand(&Rule::Induct("n".into())).ok_or("induction")?;
    assert_eq!(sub.len(), 2);
    assert_eq!(sub[1].context.facts().len(), 1);
    assert!(sub[0].context.lookup("n").is_none());
    Ok(())
}
#[test]
fn limits_and_sequence_tails() -> Test {
    for (body, domain, at, target) in [
        (
            "x",
            Sort::Real,
            Approach::Both(Expr::int(2)),
            Target::Finite(Expr::int(2)),
        ),
        (
            "1/x",
            Sort::Nat,
            Approach::PositiveInfinity,
            Target::Finite(Expr::int(0)),
        ),
        (
            "1/x",
            Sort::Real,
            Approach::Right(Expr::int(0)),
            Target::PositiveInfinity,
        ),
    ] {
        let mut s = Limit {
            map: Map {
                parameter: "x".into(),
                domain,
                body: parse(body)?,
            },
            at,
            target,
        };
        let c = limit(&s, &Default::default(), &Default::default())
            .ok_or_else(|| format!("missing {s:?}"))?;
        assert_eq!(c.check(&s), Some(()));
        s.target = Target::Finite(Expr::int(-7));
        assert!(c.check(&s).is_none());
    }
    Ok(())
}
