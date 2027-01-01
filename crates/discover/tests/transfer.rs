use discover::{
    Result,
    engine::*,
    evidence::*,
    knowledge::Library,
    retrieve::{LibraryTheory, implication},
};
use expr::{logic::Statement, parse_relation};
use prover::engine::{Registry, Theory};
use verify::{Problem, logic::Goal};

fn input(expr: &str, ass: &[&str]) -> Result<Statement> {
    Ok(Statement::from(&Problem {
        variables: vec!["x".into()],
        assumptions: ass
            .iter()
            .map(|x| parse_relation(x))
            .collect::<std::result::Result<_, _>>()?,
        goal: parse_relation(expr)?,
    }))
}
#[test]
fn guard_and_relation() -> Result<()> {
    let s = input("x>=0", &["x>0"])?;
    let p = arithmetic(&s).ok_or("problem")?;
    let mut b = proof::CertBuilder::new(Default::default());
    b.seed_assumptions(&p);
    let id = b.prove_nonneg(&p.goal.lhs).ok_or("missing fact")?;
    let mut lib = Library::default();
    lib.insert(Record::checked(
        s.clone().into(),
        Evidence::Proof(b.finish(id).into()),
        Default::default(),
    )?)?;
    let t = LibraryTheory::build(&lib)?;
    for (ass, expected) in [(vec![], false), (vec!["x>0"], true)] {
        let target = input("x>=-1", &ass)?;
        let mut actions = vec![];
        t.propose(&Goal::new(&target).ok_or("goal")?, &mut actions);
        assert_eq!(!actions.is_empty(), expected);
    }
    let a = input("x^2>=0", &[])?;
    let b = input("2*x^2>=0", &[])?;
    let relation = implication(&a, &b, true).ok_or("scope")?;
    let (e, _) = solve(&relation, &DefaultPolicy, &Default::default(), 128);
    assert_eq!(e.replay(&relation.into())?, verify::EvidenceLevel::Proved);
    assert_ne!(
        Source::from(a).id()?,
        Source::from(input("x^2*(1-x)>=0", &[])?).id()?
    );
    Ok(())
}
#[test]
fn transfer_and_replay() -> Result<()> {
    let s = input("x^2>=0", &[])?;
    let c = discover::generate::square(&arithmetic(&s).ok_or("atom")?).ok_or("square")?;
    let row = Record::checked(s.into(), Evidence::Proof(c), Default::default())?;
    let id = row.id.clone();
    let mut lib = Library::default();
    lib.insert(row)?;
    let t = LibraryTheory::build(&lib)?;
    let policy = Registry {
        modules: vec![&t],
        fallback: &DefaultPolicy,
    };
    let target = input("(x+2)^2>=-3", &[])?;
    let (Evidence::Proof(c), _) = solve(&target, &policy, &Default::default(), 128) else {
        return Err("no transfer".into());
    };
    assert_eq!(t.used(&target, &c), Some(vec![id]));
    drop(lib);
    drop(t);
    c.check(&target).ok_or("independent replay failed")?;
    Ok(())
}

#[test]
fn construction_respects_degree_and_operations() -> Result<()> {
    use discover::generate::{Generator, Method, Op, Spec};
    let mut spec = Spec {
        variables: vec![("x".into(), expr::logic::Sort::Real)],
        ops: vec![Op::Square],
        depth: 3,
        degree: 1,
        coefficient: 1,
        homogeneous: true,
        cyclic: false,
        per_generator: 8,
        seed: 3,
    };
    let lib = Library::default();
    assert!(Method::Squares.generate(&spec, &lib)?.is_empty());
    spec.degree = 2;
    assert_eq!(Method::Squares.generate(&spec, &lib)?.len(), 1);
    spec.ops.clear();
    assert!(Method::Squares.generate(&spec, &lib)?.is_empty());
    Ok(())
}

#[test]
fn class_cache_survives_restart_without_losing_sources() -> Result<()> {
    let path = std::env::temp_dir().join(format!("discovery-classes-{}", std::process::id()));
    let mut jobs = vec![];
    for text in ["x^2>=0", "2*x^2>=0", "x^2>=0", "x^2>0"] {
        jobs.push(Job {
            source: input(text, &[])?.into(),
            generator: "replay".into(),
            parents: vec![],
        });
    }
    start(&path, &Run::new("classes".into(), 9, jobs))?;
    assert_eq!(resume(&path, 1)?.records.len(), 1);
    let lib = resume(&path, 3)?;
    assert_eq!(lib.records.len(), 4);
    for i in [1, 2] {
        let row = &lib.records[i];
        assert!(
            row.attempt
                .observations
                .iter()
                .any(|s| s.starts_with("class transport"))
        );
        assert_eq!(
            row.evidence.replay(&row.source)?,
            verify::EvidenceLevel::Proved
        );
    }
    assert_eq!(lib.records[3].level, verify::EvidenceLevel::Disproved);
    assert_eq!(resume(&path, 0)?.records.len(), 4);
    std::fs::remove_dir_all(path)?;
    Ok(())
}

#[test]
fn reuse_case_split_certificate_with_substitution() -> Result<()> {
    let base_prob = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a>=0")?,
            parse_relation("b>=0")?,
            parse_relation("c>=0")?,
            parse_relation("a+b+c=3")?,
        ],
        goal: parse_relation("a^3+b^3+c^3>=3")?,
    };
    let s = Statement::from(&base_prob);
    let (e, _) = solve(&s, &DefaultPolicy, &Default::default(), 64);
    assert_eq!(e.replay(&s.clone().into())?, verify::EvidenceLevel::Proved);
    let mut lib = Library::default();
    let row = Record::checked(s.into(), e, Default::default())?;
    let id = row.id.clone();
    lib.insert(row)?;
    let t = LibraryTheory::build(&lib)?;
    let policy = Registry {
        modules: vec![&t],
        fallback: &DefaultPolicy,
    };
    let target_prob = Problem {
        variables: vec!["u".into(), "v".into(), "w".into()],
        assumptions: vec![
            parse_relation("u>=0")?,
            parse_relation("v>=0")?,
            parse_relation("w>=0")?,
            parse_relation("u+v+w=3")?,
        ],
        goal: parse_relation("u^3+v^3+w^3>=2")?,
    };
    let target = Statement::from(&target_prob);
    let (Evidence::Proof(c), _) = solve(&target, &policy, &Default::default(), 128) else {
        return Err("case-split transfer failed".into());
    };
    assert_eq!(t.used(&target, &c), Some(vec![id]));
    c.check(&target)
        .ok_or("independent replay of case-split transfer failed")?;
    Ok(())
}
