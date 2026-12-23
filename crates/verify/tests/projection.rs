//! Compare quantifier elimination with the discriminant, including degree drops.
use expr::{
    Expr, RelOp,
    logic::{Formula, Sort, Statement},
};
use num_rational::BigRational;
use proptest::prelude::*;
use std::collections::BTreeMap;
use verify::{logic::Goal, real::eliminate};

fn holds(f: &Formula, x: i64) -> Option<bool> {
    match f {
        Formula::True => Some(true),
        Formula::False => Some(false),
        Formula::And(l, r) => Some(holds(l, x)? && holds(r, x)?),
        Formula::Or(l, r) => Some(holds(l, x)? || holds(r, x)?),
        Formula::Atom(r) => {
            let env = BTreeMap::from([("x".into(), BigRational::from_integer(x.into()))]);
            let a = r.lhs.eval_rational(&env).ok()?;
            let b = r.rhs.eval_rational(&env).ok()?;
            Some(match r.op {
                RelOp::Eq => a == b,
                RelOp::Lt => a < b,
                RelOp::Gt => a > b,
                RelOp::Le => a <= b,
                RelOp::Ge => a >= b,
                RelOp::Ne => a != b,
            })
        }
        _ => None,
    }
}

fn projection(a: i64, b: i64, c: i64) -> Option<Formula> {
    let x = Expr::var("x");
    let y = Expr::var("#0");
    let poly = Expr::mk_add(
        Expr::mk_mul(
            Expr::mk_add(x, Expr::int(a)),
            Expr::mk_mul(y.clone(), y.clone()),
        ),
        Expr::mk_add(Expr::mk_mul(Expr::int(b), y), Expr::int(c)),
    );
    let s = Statement {
        variables: vec![("x".into(), Sort::Real)],
        assumptions: vec![],
        goal: Formula::Exists(
            Sort::Real,
            Box::new(Formula::atom(poly, RelOp::Eq, Expr::int(0))),
        ),
    };
    eliminate(&Goal::new(&s)?)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]
    #[test]
    fn quadratic_over_a_parameter(a in -4i64..=4,b in -5i64..=5,c in -5i64..=5){
        let f=projection(a,b,c).ok_or_else(|| TestCaseError::fail("projection failed"))?;
        for x in -8..=8 {
            let expected=if a+x==0 { b!=0 || c==0 } else { b*b>=4*(a+x)*c };
            prop_assert_eq!(holds(&f,x),Some(expected));
        }
    }
}

// For a fixed x, (y-c)^2 does not change the sign on any open interval.
// A cubic with a nonzero leading coefficient changes sign. A quartic with
// two linear factors is nonnegative iff their roots coincide and it opens up.
fn nonnegative(a: i64, b: i64, c: i64, d: Option<i64>) -> Option<Formula> {
    let y = Expr::var("#0");
    let factor = |k| Expr::mk_sub(y.clone(), Expr::int(k));
    let lead = Expr::mk_sub(Expr::var("x"), Expr::int(a));
    let line = Expr::mk_add(Expr::mk_mul(lead, y.clone()), Expr::int(b));
    let mut p = Expr::mk_mul(line, Expr::mk_pow(factor(c), Expr::int(2)));
    if let Some(k) = d {
        p = Expr::mk_mul(p, factor(k));
    }
    let s = Statement {
        variables: vec![("x".into(), Sort::Real)],
        assumptions: vec![],
        goal: Formula::Forall(
            Sort::Real,
            Box::new(Formula::atom(p, RelOp::Ge, Expr::int(0))),
        ),
    };
    eliminate(&Goal::new(&s)?)
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn degree_drops_and_multiple_roots(a in -3i64..=3, b in -3i64..=3, c in -2i64..=2, d in -2i64..=2){
        let cubic=nonnegative(a,b,c,None).ok_or_else(||TestCaseError::fail("cubic projection"))?;
        let quartic=nonnegative(a,b,c,Some(d)).ok_or_else(||TestCaseError::fail("quartic projection"))?;
        for x in -8..=8 {
            prop_assert_eq!(holds(&cubic,x),Some(x==a && b>=0));
            prop_assert_eq!(holds(&quartic,x),Some(x>=a && (x-a)*d+b==0));
        }
    }
}

// No explicit factorization. Both degrees drop to a constant on x=a.
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn unfactored_cubic_and_quartic(a in -3i64..=3,b in -3i64..=3){
        for degree in [3,4] {
            let p=Expr::mk_add(
                Expr::mk_mul(Expr::mk_sub(Expr::var("x"),Expr::int(a)),Expr::mk_pow(Expr::var("#0"),Expr::int(degree))),
                Expr::int(b));
            let s=Statement{
                variables:vec![("x".into(),Sort::Real)],
                assumptions:vec![],
                goal:Formula::Forall(Sort::Real,Box::new(Formula::atom(p,RelOp::Ge,Expr::int(0)))),
            };
            let f=Goal::new(&s).and_then(|g| eliminate(&g)).ok_or_else(||TestCaseError::fail("projection failed"))?;
            for x in -8..=8 {
                let expected=b>=0 && if degree==3 {x==a} else {x>=a};
                prop_assert_eq!(holds(&f,x),Some(expected));
            }
        }
    }
}
