use discover::{
    Result,
    evidence::{Claim, Evidence},
    generalize::{quadratic, sphere},
};
use expr::{Expr, logic::Formula};
use verify::logic::Rule;
#[test]
fn open_sphere_needs_both_certificates() -> Result<()> {
    let lib = sphere::probe(4, 4)?.0;
    assert_eq!(lib.records.len(), 2);
    let mut wrong = lib.records[0].source.clone();
    if let Claim::Formula(s) = &mut wrong.claim
        && let Formula::Atom(a) = &mut s.goal
    {
        a.rhs = Expr::int(0)
    }
    assert!(lib.records[0].evidence.replay(&wrong).is_err());
    let local = &lib.records[1];
    let Evidence::Proof(mut c) = local.evidence.clone() else {
        return Err("missing local proof".into());
    };
    let n = c
        .nodes
        .iter_mut()
        .find(|n| matches!(n.rule, Rule::Witness(_)))
        .ok_or("missing witness")?;
    n.rule = Rule::Witness(Expr::int(0));
    assert!(Evidence::Proof(c).replay(&local.source).is_err());
    Ok(())
}

#[test]
fn training_split_and_symbolic_attainment() -> Result<()> {
    let mut input = quadratic::Experiment {
        objective: "(k+2)*x^2+4*x+k".into(),
        fitting: vec![1, 2, 3],
        probes: vec![5, 7, 8, 11],
        infer: true,
    };
    let (library, recovery) = quadratic::run(&input)?;
    assert!(recovery.extra > 0);
    let row = library.records.last().ok_or("empty proof")?;
    let Claim::Formula(s) = &row.source.claim else {
        return Err("missing formula".into());
    };
    assert!(matches!(s.goal, Formula::Exists(..)));
    input.probes.push(1);
    assert!(quadratic::run(&input).is_err());
    Ok(())
}
