//! A negative result can close only its own real arithmetic goal.
use expr::{
    logic::{Formula as F, Sort, Statement},
    parse_relation,
};
use prover::{
    engine::{Action, Outcome, Policy, Registry, evaluate},
    search::THEORIES,
};
use verify::{
    Problem,
    logic::{Goal, KernelProfile, Rule},
    partition::Verdict,
};

type Test = Result<(), Box<dyn std::error::Error>>;

struct Refute;
impl Policy for Refute {
    fn actions(&self, goal: &Goal) -> Vec<Action> {
        match goal.target {
            F::Or(..) => vec![
                Action::Logic(Rule::Choose(true)),
                Action::Logic(Rule::Choose(false)),
            ],
            F::True => vec![Action::Logic(Rule::Truth)],
            _ => vec![Action::Refute, Action::Partition],
        }
    }
}

fn run(s: &Statement, policy: &dyn Policy) -> Outcome {
    evaluate(s, policy, &Default::default(), &Default::default()).0
}

#[test]
fn scoped_refutation_never_escapes_a_branch() -> Test {
    let p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: parse_relation("x^2 < 0")?,
    };
    let mut s = Statement::from(&p);
    let Outcome::Disproved(w) = run(&s, &Refute) else {
        return Err("policy did not run the refutation".into());
    };
    p.check_counterexample(&w)?;
    s.goal = F::Or(Box::new(s.goal), Box::new(F::True));
    let Outcome::Proved(proof) = run(&s, &Refute) else {
        return Err("a refuted alternative affected its parent".into());
    };
    assert_eq!(proof.check_profile(&s), Some(KernelProfile::ScopedLogic));
    Ok(())
}

#[test]
fn weakened_views_cannot_disprove_the_original_statement() -> Test {
    let mut s = Statement {
        variables: vec![("x".into(), Sort::Int)],
        assumptions: vec![],
        goal: F::Atom(parse_relation("x*(x-1)>=0")?),
    };
    assert!(matches!(run(&s, &Refute), Outcome::Unknown));
    s.variables[0].1 = Sort::Real;
    s.assumptions.push(F::Not(Box::new(F::True)));
    assert!(matches!(run(&s, &Refute), Outcome::Unknown));
    s.assumptions.clear();
    s.goal = F::Atom(parse_relation("x/x=1")?);
    let Outcome::Partition(c, Verdict::Undefined(i)) = run(&s, &Refute) else {
        return Err("missing domain evidence".into());
    };
    let p = Goal::new(&s).and_then(|g| g.arithmetic()).ok_or("view")?;
    assert_eq!(c.check(&p), Some(Verdict::Undefined(i)));
    Ok(())
}

#[test]
fn a_builtin_group_works_without_the_default_schedule() -> Test {
    struct Empty;
    impl Policy for Empty {
        fn actions(&self, _: &Goal) -> Vec<Action> {
            vec![]
        }
    }
    let module = THEORIES
        .iter()
        .find(|m| m.name == "quadratic")
        .ok_or("group")?;
    let policy = Registry {
        modules: vec![module],
        fallback: &Empty,
    };
    let mut s = Statement {
        variables: vec![("x".into(), Sort::Real), ("y".into(), Sort::Real)],
        assumptions: vec![],
        goal: F::Atom(parse_relation("2*x^2+2*y^2>=2*x*y")?),
    };
    // This module handles algebraic coefficients. No rational SOS fallback runs here.
    assert!(matches!(run(&s, &policy), Outcome::Unknown));
    s.goal = F::Atom(parse_relation("sqrt(2)*x^2+2*x*y+sqrt(2)*y^2>=0")?);
    let Outcome::Proved(c) = run(&s, &policy) else {
        return Err("the selected theory did not close its own goal".into());
    };
    assert_eq!(c.check_profile(&s), Some(KernelProfile::MinimalL0));
    Ok(())
}
