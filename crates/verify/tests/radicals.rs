//! An undefined atom is false. Its negation need not assert definedness.
use expr::{
    Expr,
    logic::{Formula as F, Sort, Statement},
    parse_relation,
};
use verify::{
    logic::{Goal, Rule},
    real::evaluate,
};

type Test = Result<(), Box<dyn std::error::Error>>;
fn check(assumptions: &[&str], goal: F, expected: bool) -> Test {
    let s = Statement {
        variables: vec![("x".into(), Sort::Real)],
        assumptions: assumptions
            .iter()
            .map(|f| parse_relation(f).map(F::Atom))
            .collect::<Result<_, _>>()?,
        goal,
    };
    let g = Goal::new(&s).ok_or("scope")?;
    let (_, truth) = evaluate(&g).ok_or_else(|| format!("unsupported {s:?}"))?;
    assert_eq!(truth, expected, "{s:?}");
    assert_eq!(g.expand(&Rule::Real).is_some(), expected);
    Ok(())
}
#[test]
fn principal_square_root_and_domain() -> Test {
    for (assumptions, goal, expected) in [
        (&[][..], "sqrt(x)^2=x", false),
        (&["x>=0"], "sqrt(x)^2=x", true),
        (&["x>=0"], "sqrt(x)>=0", true),
        (&["x>0"], "sqrt(x)<0", false),
        (&["x<0"], "sqrt(x)=sqrt(x)", false),
        (&["sqrt(x)>=0"], "x>=0", true),
        (&[], "sqrt(x^2)>=x", true),
        (&[], "sqrt(1/x)^2=1/x", false),
        (&["x>0"], "sqrt(1/x)^2=1/x", true),
        (&["x>=0"], "sqrt(sqrt(x))>=0", true),
    ] {
        check(assumptions, F::Atom(parse_relation(goal)?), expected)?;
    }
    Ok(())
}
#[test]
fn scopes_and_polarity() -> Test {
    let sign = F::Atom(parse_relation("sqrt(x)>=0")?);
    check(&["x<0"], F::Not(Box::new(sign.clone())), true)?;
    check(&[], F::Not(Box::new(sign.clone())), false)?;
    check(&[], sign.implies(F::Atom(parse_relation("x>=0")?)), true)?;
    let y = Expr::var("#0");
    let sqrt_y = Expr::Call("sqrt".into(), vec![y]);
    let square = F::atom(sqrt_y, expr::RelOp::Eq, Expr::var("x"));
    let exists = F::Exists(Sort::Real, Box::new(square));
    check(&["x>=0"], exists.clone(), true)?;
    check(&["x<0"], F::Not(Box::new(exists)), true)?;
    Ok(())
}
#[test]
fn product_reduction_never_erases_a_pole() -> Test {
    for atom in ["0*(1/x)=0", "(x/x)*x=x", "(1/(1/x))*0=0", "(1/x)*x=1"] {
        let f = F::Atom(parse_relation(atom)?);
        check(&[], f.clone(), false)?;
        check(&["x!=0"], f.clone(), true)?;
        check(&["x=0"], F::Not(Box::new(f)), true)?;
    }
    Ok(())
}

#[test]
fn independent_scopes_in_a_sequent() -> Test {
    let bound = Expr::var("#0");
    let x = Expr::var("qe0");
    let admits_root = F::Exists(
        Sort::Real,
        Box::new(F::atom(
            Expr::mk_mul(bound.clone(), bound.clone()),
            expr::RelOp::Eq,
            x.clone(),
        )),
    );
    let principal = F::atom(
        Expr::Call("sqrt".into(), vec![x.clone()]),
        expr::RelOp::Ge,
        Expr::int(0),
    );
    let mut s = Statement {
        variables: vec![("qe0".into(), Sort::Real)],
        assumptions: vec![admits_root.clone()],
        goal: principal.clone(),
    };
    for (assumption, goal, want) in [
        (admits_root.clone(), principal.clone(), true),
        (principal.clone(), admits_root.clone(), true),
        (
            F::Not(Box::new(principal.clone())),
            admits_root.clone(),
            false,
        ),
        (
            F::Not(Box::new(admits_root)),
            F::Not(Box::new(principal)),
            true,
        ),
    ] {
        s.assumptions[0] = assumption;
        s.goal = goal;
        let g = Goal::new(&s).ok_or("sequent")?;
        assert_eq!(evaluate(&g).ok_or("projection")?.1, want);
    }
    Ok(())
}
