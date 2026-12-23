//! Kernel metadata comes from replay of the source and the actual rules.
use expr::{
    Expr, RelOp,
    logic::{Formula as F, Sort, Statement},
    parse, parse_relation,
};
use verify::{
    L0Rule, Problem, ProofCert,
    logic::{Certificate, Goal, KernelProfile as Profile, Node, Rule},
};
type Test = Result<(), Box<dyn std::error::Error>>;

#[test]
fn profiles_and_source_scope() -> Test {
    let p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x>=0")?],
        goal: parse_relation("x>=0")?,
    };
    let c = Certificate::from(ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![L0Rule::Assume(0)],
        denom_guards: vec![],
        conclusion: 0,
    });
    let mut s = Statement::from(&p);
    assert_eq!(Goal::from_problem(&p), Goal::new(&s));
    assert_eq!(c.check_profile(&s), Some(Profile::MinimalL0));
    s.variables[0].1 = Sort::Nat;
    assert_eq!(c.check_profile(&s), Some(Profile::ScopedLogic));
    s.variables[0].1 = Sort::Real;
    let mut logic = Certificate {
        version: Certificate::VERSION,
        nodes: vec![Node {
            rule: Rule::Assume(0),
            children: vec![],
        }],
    };
    assert_eq!(logic.check_profile(&s), Some(Profile::ScopedLogic));
    logic.nodes[0].rule = Rule::Real;
    assert_eq!(logic.check_profile(&s), Some(Profile::RealClosedField));
    s.assumptions.clear();
    assert_eq!(logic.check_profile(&s), None);
    logic.version -= 1;
    assert_eq!(logic.check_profile(&Statement::from(&p)), None);
    let mut bad = p.clone();
    bad.variables.clear();
    assert!(Goal::from_problem(&bad).is_none());
    Ok(())
}

#[test]
fn strict_bridge_obligations() -> Test {
    for (op, weak) in [(RelOp::Lt, RelOp::Le), (RelOp::Gt, RelOp::Ge)] {
        for strict_left in [true, false] {
            let s = Statement {
                variables: vec![],
                assumptions: vec![],
                goal: F::atom(Expr::int(1), op, Expr::int(2)),
            };
            let g = Goal::new(&s).ok_or("goal")?;
            let m = Expr::int(0);
            let children = g
                .expand(&Rule::Bridge {
                    middle: m.clone(),
                    strict_left,
                })
                .ok_or("bridge")?;
            assert_eq!(children.len(), 2);
            assert_eq!(
                children[0].target,
                F::atom(Expr::int(1), if strict_left { op } else { weak }, m.clone())
            );
            assert_eq!(
                children[1].target,
                F::atom(m, if strict_left { weak } else { op }, Expr::int(2))
            );
        }
    }
    Ok(())
}

#[test]
fn unused_map_argument_has_explicit_guards() -> Test {
    let c = expr::logic::Context::default()
        .declare("x", Sort::Real)
        .ok_or("context")?;
    let f = expr::analysis::Map {
        parameter: "y".into(),
        domain: Sort::Real,
        body: Expr::int(7),
    };
    let application = f.apply(&c, &parse("sqrt(x)/x")?).ok_or("map")?;
    assert_eq!(application.value, Expr::int(7));
    assert_eq!(
        application.obligations,
        vec![
            F::Atom(parse_relation("x!=0")?),
            F::Atom(parse_relation("x>=0")?)
        ]
    );
    Ok(())
}
