use discover::{Result, engine::*, evidence::*, knowledge::Library};
use expr::{
    logic::{Formula, Sort, Statement},
    parse_relation,
};
use verify::{EvidenceLevel as L, Problem};
fn source(goal: &str) -> Result<Source> {
    Ok(Statement::from(&Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: parse_relation(goal)?,
    })
    .into())
}
#[test]
fn restart_and_scope() -> Result<()> {
    let root = std::env::temp_dir().join(format!("discovery-test-{}", std::process::id()));
    std::fs::create_dir(&root)?;
    let mut jobs = vec![];
    for s in ["x^2>=0", "x^2<0", "x/x=1", "x^2+1>0"] {
        jobs.push(Job {
            source: source(s)?,
            generator: "test".into(),
            parents: vec![],
        });
    }
    let run = Run::new("test".into(), 11, jobs);
    let a = root.join("first");
    let b = root.join("second");
    start(&a, &run)?;
    start(&b, &run)?;
    assert_eq!(resume(&a, 1)?.records.len(), 1);
    let lib = resume(&a, 9)?;
    let key = |l: &Library| {
        l.records
            .iter()
            .map(|r| (r.id.clone(), r.level))
            .collect::<Vec<_>>()
    };
    assert_eq!(key(&lib), key(&resume(&b, 9)?));
    assert_eq!(
        lib.records.iter().map(|r| r.level).collect::<Vec<_>>(),
        [L::Proved, L::Disproved, L::Unknown, L::Proved]
    );
    let r = &lib.records[0];
    assert!(r.check(&source("x^2<0")?).is_err());
    assert!(r.evidence.replay(&source("x^2<0")?).is_err());
    let mut changed = r.source.clone();
    if let Claim::Formula(s) = &mut changed.claim {
        s.assumptions.push(Formula::True)
    }
    assert!(r.check(&changed).is_err());
    if let Claim::Formula(s) = &mut changed.claim {
        s.variables[0].1 = Sort::Int
    }
    assert!(lib.records[1].evidence.replay(&changed).is_err());
    let mut reversed = r.clone();
    reversed.level = L::Disproved;
    assert!(reversed.check(&r.source).is_err());
    let mut index = Library::default();
    let mut second = lib.records[3].clone();
    second.dependencies.push(r.id.clone());
    assert!(index.insert(second.clone()).is_err());
    index.insert(r.clone())?;
    index.insert(second.clone())?;
    let mut cycle = r.clone();
    cycle.dependencies.push(second.id);
    assert!(index.insert(cycle).is_err());
    let mut changed_run = run.clone();
    changed_run.max_states += 1;
    std::fs::write(a.join("manifest.json"), serde_json::to_vec(&changed_run)?)?;
    assert!(resume(&a, 1).is_err());
    std::fs::remove_dir_all(root)?;
    Ok(())
}

#[test]
fn reject_invalid_annotations() -> Result<()> {
    let p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x>0")?],
        goal: parse_relation("x>=0")?,
    };
    let mut s = Source {
        claim: Claim::Equality(
            Box::new(p.clone()),
            [("x".into(), Default::default())].into(),
        ),
        parameters: Default::default(),
    };
    assert!(Evidence::Equality.replay(&s).is_err());
    let c = prover::engine::sharp(&p, &Default::default(), &Default::default()).ok_or("optimum")?;
    s.claim = Claim::Optimum(Box::new(p), verify::optimum::Status::Attained);
    assert!(Evidence::Optimum(Box::new(c)).replay(&s).is_err());
    Ok(())
}

#[test]
fn parallel_batch_matches_serial() -> Result<()> {
    let root = std::env::temp_dir().join(format!("discovery-par-{}", std::process::id()));
    std::fs::create_dir(&root)?;
    let mut jobs = vec![];
    for s in ["x^2>=0", "x^2<0", "x^2+1>0", "(x-1)^2>=0", "x^2+2>=1"] {
        jobs.push(Job {
            source: source(s)?,
            generator: "test".into(),
            parents: vec![],
        });
    }
    let serial = Run::new("par".into(), 19, jobs.clone());
    let mut parallel = Run::new("par".into(), 19, jobs);
    parallel.workers = 4;
    let a = root.join("serial");
    let b = root.join("parallel");
    start(&a, &serial)?;
    start(&b, &parallel)?;
    let la = resume(&a, 10)?;
    let lb = resume(&b, 10)?;
    let key = |l: &Library| {
        l.records
            .iter()
            .map(|r| (r.id.clone(), r.level))
            .collect::<Vec<_>>()
    };
    assert_eq!(key(&la), key(&lb));
    std::fs::remove_dir_all(root)?;
    Ok(())
}
