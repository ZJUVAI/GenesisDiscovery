use expr::{
    Expr, RelOp, Relation,
    logic::{Formula as F, Sort, Statement},
    parse_relation,
};
use prover::{
    engine::{Registry, Standard, prove},
    theory::RealClosedField,
};
use verify::{
    logic::{Goal, Rule},
    real::evaluate,
};
type Test = Result<(), Box<dyn std::error::Error>>;
fn stmt(f: F) -> Statement {
    Statement {
        variables: vec![],
        assumptions: vec![],
        goal: f,
    }
}
fn check(s: &Statement, want: bool) -> Test {
    let g = Goal::new(s).ok_or("scope")?;
    let (_, result) = evaluate(&g).ok_or_else(|| format!("incomplete {s:?}"))?;
    assert_eq!(result, want, "{s:?}");
    assert_eq!(g.expand(&Rule::Real).is_some(), want);
    Ok(())
}
fn quantified(r: &str, outer: bool, inner: bool) -> Result<Statement, expr::ParseError> {
    let mut r = parse_relation(r)?;
    let m = std::collections::BTreeMap::from([
        ("x".into(), Expr::var("#1")),
        ("y".into(), Expr::var("#0")),
    ]);
    r.lhs = r.lhs.substitute(&m);
    r.rhs = r.rhs.substitute(&m);
    let quantify = |all, f| {
        if all {
            F::Forall(Sort::Real, Box::new(f))
        } else {
            F::Exists(Sort::Real, Box::new(f))
        }
    };
    Ok(stmt(quantify(outer, quantify(inner, F::Atom(r)))))
}
#[test]
fn real_quantifiers_and_degree_drops() -> Test {
    for (r, a, b, v) in [
        ("x*y=1", true, false, false),
        ("x*y=x", true, false, true),
        ("y^2=x", true, false, false),
        ("y^2=x^2+1", true, false, true),
        ("y^2+x*y+1>0", true, true, false),
        ("x^2+y^2>=2*x*y", true, true, true),
        ("(y-x)^2>0", true, true, false),
        ("x*y^2+1>0", false, true, true),
        ("(x-y)^2+1=0", false, false, false),
        ("x^2+y^2=2", false, false, true),
        ("y>x", true, false, true),
        ("y>x", false, true, false),
    ] {
        check(&quantified(r, a, b)?, v)?
    }
    Ok(())
}
#[test]
fn branches_poles_and_projection_replay() -> Test {
    let mut s = quantified("y^2=x", true, false)?;
    s.goal = F::Not(Box::new(s.goal));
    check(&s, true)?;
    let mut q = stmt(F::Atom(parse_relation("x/y*x*y>=0")?));
    q.variables = vec![("x".into(), Sort::Real), ("y".into(), Sort::Real)];
    check(&q, false)?;
    q.assumptions.push(F::Atom(parse_relation("y!=0")?));
    check(&q, true)?;
    let reg = Registry {
        modules: vec![&RealClosedField],
        fallback: &Standard::default(),
    };
    let mut c = prove(&q, &reg, &Default::default(), &Default::default())
        .0
        .ok_or("no proof")?;
    assert!(matches!(c.nodes[0].rule, Rule::Real));
    assert_eq!(
        c.check_profile(&q),
        Some(verify::logic::KernelProfile::RealClosedField)
    );
    // A certificate must not inject a sign tree or bypass a missing guard.
    let mut wire = serde_json::to_value(&c)?;
    wire["nodes"][0]["rule"] = serde_json::json!({"Real":{"Stack":[]}});
    assert!(serde_json::from_value::<verify::logic::Certificate>(wire).is_err());
    let mut without_guard = q.clone();
    without_guard.assumptions.clear();
    assert!(c.check(&without_guard).is_none());
    c.nodes[0].children.push(0);
    assert!(c.check(&q).is_none());
    Ok(())
}
#[test]
fn alternating_three_dimensions() -> Test {
    let r = F::Atom(Relation {
        lhs: Expr::var("#1"),
        op: RelOp::Ge,
        rhs: Expr::mk_sub(Expr::var("#2"), Expr::mk_pow(Expr::var("#0"), Expr::int(2))),
    });
    let s = stmt(F::Forall(
        Sort::Real,
        Box::new(F::Exists(
            Sort::Real,
            Box::new(F::Forall(Sort::Real, Box::new(r))),
        )),
    ));
    check(&s, true)
}

#[test]
fn elimination_returns_a_formula_over_the_free_parameters() -> Test {
    for (r, expected) in [
        ("y^2=x", "x>=0"),
        ("x*y=1", "x!=0"),
        ("y^2+x*y+1=0", "x^2>=4"),
    ] {
        let relation = parse_relation(r)?;
        let bind = |a: Expr| a.replace_subtree(&Expr::var("y"), &Expr::var("#0"));
        let mut s = stmt(F::Exists(
            Sort::Real,
            Box::new(F::atom(bind(relation.lhs), relation.op, bind(relation.rhs))),
        ));
        s.variables.push(("x".into(), Sort::Real));
        let out = verify::real::eliminate(&Goal::new(&s).ok_or("input")?).ok_or("projection")?;
        let e = F::Atom(parse_relation(expected)?);
        s.goal = F::conjunction(vec![out.clone().implies(e.clone()), e.implies(out)]);
        check(&s, true)?;
    }
    Ok(())
}
