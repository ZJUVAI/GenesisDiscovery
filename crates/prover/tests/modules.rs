//! A local theory can add a statement type, reductions and proofs independently.
use expr::{
    Expr, RelOp,
    logic::{Formula as F, Lower, Sort, Statement},
    parse, parse_relation,
};
use prover::{
    StepAction,
    engine::{Action, Registry, Standard, Theory, derive},
};
use verify::logic::{Goal, Rule};
struct IntervalOrder(Expr, Expr);
impl Lower for IntervalOrder {
    fn statement(&self) -> Option<Statement> {
        Some(Statement {
            variables: vec![("x".into(), Sort::Real)],
            assumptions: vec![],
            goal: F::atom(self.0.clone(), RelOp::Le, self.1.clone()),
        })
    }
}
struct ThroughZero;
impl Theory for ThroughZero {
    fn propose(&self, g: &Goal, out: &mut Vec<Action>) {
        if let F::Atom(r) = &g.target
            && r.lhs != Expr::int(0)
            && r.rhs != Expr::int(0)
        {
            out.push(Action::Reduce(StepAction::InsertBridge {
                expr: "0".into(),
            }))
        }
    }
}
#[test]
fn registered_theory_composes_independent_cell_proofs() -> Result<(), Box<dyn std::error::Error>> {
    let p = IntervalOrder(parse("-(x-1)^2")?, parse("(x+1)^2")?);
    let reg = Registry {
        modules: vec![&ThroughZero],
        fallback: &Standard::default(),
    };
    let c = derive(&p, &reg, &Default::default(), &Default::default()).ok_or("module")?;
    assert!(matches!(
        c.nodes.last().ok_or("root")?.rule,
        Rule::Bridge { .. }
    ));
    assert_eq!(
        c.nodes
            .iter()
            .filter(|n| matches!(n.rule, Rule::Cells(_)))
            .count(),
        2
    );
    let copy: verify::logic::Certificate = serde_json::from_slice(&serde_json::to_vec(&c)?)?;
    copy.check_source(&p).ok_or("standalone replay")?;
    assert!(copy.check_source(&IntervalOrder(p.1, p.0)).is_none());
    Ok(())
}
#[test]
fn unchecked_cases_and_invalid_transitivity_fail() -> Result<(), Box<dyn std::error::Error>> {
    let mut s = IntervalOrder(Expr::int(0), Expr::int(1))
        .statement()
        .ok_or("statement")?;
    s.goal = F::Atom(parse_relation("x!=1")?);
    let g = Goal::new(&s).ok_or("goal")?;
    assert!(
        g.expand(&Rule::Bridge {
            middle: Expr::int(0),
            strict_left: true
        })
        .is_none()
    );
    assert!(g.expand(&Rule::SplitSign(parse("x/x")?)).is_none());
    assert!(g.expand(&Rule::SplitSign(parse("x^2-2")?)).is_some());
    Ok(())
}

#[test]
fn strict_bridge_can_use_a_weak_left_child() -> Result<(), Box<dyn std::error::Error>> {
    let mut s = IntervalOrder(parse("-x^2")?, Expr::int(1))
        .statement()
        .ok_or("statement")?;
    s.goal = F::Atom(parse_relation("-x^2 < 1")?);
    let reg = Registry {
        modules: vec![&ThroughZero],
        fallback: &Standard::default(),
    };
    let cert = derive(&s, &reg, &Default::default(), &Default::default()).ok_or("strict bridge")?;
    assert!(matches!(
        cert.nodes.last().ok_or("root")?.rule,
        Rule::Bridge {
            strict_left: false,
            ..
        }
    ));
    cert.check(&s).ok_or("strict replay")?;
    Ok(())
}
