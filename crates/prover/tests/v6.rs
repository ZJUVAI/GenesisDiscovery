use algebra::field::{Field, Fraction, Polynomial, Ring, ldlt};
use expr::{
    Expr, ExpressionPool, PolyLimits, RelOp, Relation,
    logic::{Context, Formula as F, Sort, Statement},
    parse, parse_relation,
};
use num_rational::BigRational as Q;
use prover::{
    ProverConfig,
    engine::{self, Action, Policy, Standard},
    partition::decide,
    planner::SearchBudget,
};
use std::collections::BTreeMap;
use verify::{
    Problem,
    logic::{Certificate, Goal, Node, Rule},
    optimum::{Status, Witness},
    partition::Verdict,
};
type Test = Result<(), Box<dyn std::error::Error>>;
fn problem(a: &[&str], goal: &str) -> Result<Problem, expr::ParseError> {
    Ok(Problem {
        variables: vec!["x".into()],
        assumptions: a
            .iter()
            .map(|s| parse_relation(s))
            .collect::<Result<_, _>>()?,
        goal: parse_relation(goal)?,
    })
}
fn statement(goal: F) -> Statement {
    Statement {
        variables: vec![],
        assumptions: vec![],
        goal,
    }
}
fn eq(a: Expr, b: Expr) -> F {
    F::Atom(Relation {
        lhs: a,
        op: RelOp::Eq,
        rhs: b,
    })
}
fn prove(s: &Statement) -> Option<Certificate> {
    engine::prove(
        s,
        &Standard::default(),
        &ProverConfig::default(),
        &SearchBudget::default(),
    )
    .0
}

#[test]
fn type_scope_and_sharing() -> Test {
    let c = Context::default().declare("a", Sort::Nat).ok_or("scope")?;
    assert!(c.declare("a", Sort::Real).is_none());
    assert!(c.declare("#0", Sort::Nat).is_none());
    assert!(c.declare("m", Sort::Matrix(2, 2)).is_none());
    let mut pool = ExpressionPool::new(PolyLimits::default());
    let e = parse("(a+1)*(a+1)")?;
    let id = pool.typed(&c, &e).ok_or("term")?;
    assert_eq!(id.sort, Sort::Nat);
    assert_eq!(Some(id), pool.typed(&c, &e));
    assert_eq!(pool.unique_nodes(), 4);
    assert_eq!(c.infer(&parse("a-2")?), Some(Sort::Int));
    assert_eq!(c.infer(&parse("a/2")?), Some(Sort::Rat));
    assert!(c.infer(&Expr::var("#0")).is_none());
    let f = F::Exists(Sort::Nat, Box::new(F::True));
    for w in [Expr::int(-1), parse("1/2")?, parse("a^a")?] {
        assert!(f.open(&c, &w).is_none())
    }
    Ok(())
}

#[test]
fn nested_binders_and_dag() -> Test {
    let inner = F::Exists(Sort::Real, Box::new(eq(Expr::var("#1"), Expr::var("#0"))));
    let f = F::Forall(Sort::Real, Box::new(inner));
    let s = statement(F::And(Box::new(f.clone()), Box::new(f)));
    let c = prove(&s).ok_or("missing quantified proof")?;
    assert_eq!(c.nodes.len(), 4);
    let mut copy: Certificate = serde_json::from_slice(&serde_json::to_vec(&c)?)?;
    assert_eq!(copy.check(&s), Some(()));
    copy.nodes[1].rule = Rule::Witness(Expr::var("#0"));
    assert!(copy.check(&s).is_none());
    let mut bad = c.clone();
    bad.nodes[3].children[0] = 3;
    assert!(bad.check(&s).is_none());
    let mut bad = c.clone();
    bad.nodes.push(Node {
        rule: Rule::Truth,
        children: vec![],
    });
    assert!(bad.check(&statement(F::True)).is_none());
    let mut bad = c;
    bad.version = Certificate::VERSION + 1;
    assert!(bad.check(&s).is_none());
    Ok(())
}
#[test]
fn missing_guards_and_scope_leaks_fail() -> Test {
    let s = statement(F::Exists(Sort::Real, Box::new(F::True)));
    let forged = Certificate {
        version: Certificate::VERSION,
        nodes: vec![
            Node {
                rule: Rule::Truth,
                children: vec![],
            },
            Node {
                rule: Rule::Witness(parse("1/0")?),
                children: vec![0],
            },
        ],
    };
    assert!(forged.check(&s).is_none());
    let a = eq(Expr::int(0), Expr::int(1));
    let b = F::Implies(Box::new(a.clone()), Box::new(a.clone()));
    let s = statement(F::And(Box::new(b), Box::new(a)));
    let forged = Certificate {
        version: Certificate::VERSION,
        nodes: vec![
            Node {
                rule: Rule::Assume(0),
                children: vec![],
            },
            Node {
                rule: Rule::Intro,
                children: vec![0],
            },
            Node {
                rule: Rule::Pair,
                children: vec![1, 0],
            },
        ],
    };
    assert!(forged.check(&s).is_none());
    let mut s = statement(F::Forall(Sort::Real, Box::new(F::True)));
    s.variables.push(("x".into(), Sort::Real));
    assert!(
        Goal::new(&s)
            .ok_or("bad goal")?
            .expand(&Rule::Fresh("x".into()))
            .is_none()
    );
    Ok(())
}
#[test]
fn cases_elimination_and_cut() -> Test {
    let a = eq(Expr::int(1), Expr::int(2));
    let b = F::False;
    let mut s = statement(a.clone());
    s.assumptions.push(F::Or(Box::new(a.clone()), Box::new(b)));
    let c = prove(&s).ok_or("missing case proof")?;
    assert_eq!(c.check(&s), Some(()));
    let mut forged = c;
    forged.nodes.last_mut().ok_or("root")?.children.swap(0, 1);
    assert!(forged.check(&s).is_none());
    let g = Goal::new(&s).ok_or("goal")?;
    let children = g.expand(&Rule::Cut(F::True)).ok_or("cut")?;
    assert_eq!(children[0].context.facts().len(), 1);
    assert_eq!(children[1].context.facts().len(), 2);
    assert!(
        g.expand(&Rule::Cut(eq(Expr::var("z"), Expr::int(0))))
            .is_none()
    );
    Ok(())
}
#[test]
fn partition_checks_irrational_points_and_poles() -> Test {
    for (a, g) in [
        (vec![], "(x^2-2)^2>=0"),
        (vec!["x^2=2"], "x^4=4"),
        (vec!["x!=0"], "x/x=1"),
        (vec!["x>0"], "1/x>0"),
        (vec![], "x^2+1>0"),
        (vec![], "0=0"),
        (vec!["x^2<0"], "1=2"),
    ] {
        let p = problem(&a, g)?;
        let (c, v) = decide(&p).ok_or(g.to_owned())?;
        assert_eq!(v, Verdict::Valid, "{g}");
        assert_eq!(c.check(&p), Some(v));
    }
    let p = problem(&[], "(x^2-2)^2>0")?;
    let (mut c, v) = decide(&p).ok_or("roots")?;
    assert_eq!(v, Verdict::Refuted(1));
    assert_eq!(c.0.len(), 2);
    c.0.swap(0, 1);
    assert!(c.check(&p).is_none());
    c.0.pop();
    assert!(c.check(&p).is_none());
    for g in ["x/x=1", "1/(1/x)=x", "(x^(-1))^0=1"] {
        assert!(
            matches!(decide(&problem(&[], g)?), Some((_, Verdict::Undefined(_)))),
            "{g}"
        );
    }
    assert!(decide(&problem(&[], "x^25>=0")?).is_none());
    Ok(())
}
#[test]
fn arbitrary_tolerance_and_attainment() -> Test {
    let cfg = ProverConfig::default();
    let budget = SearchBudget {
        depth: 10,
        ..Default::default()
    };
    let p = problem(&["x>0"], "x>=0")?;
    let w = |t: &str, strict| -> Result<Witness, expr::ParseError> {
        Ok(Witness::Approach {
            epsilon: "eps".into(),
            values: BTreeMap::from([("x".into(), parse(t)?)]),
            strict,
        })
    };
    let mut cert = engine::optimum(&p, w("eps/2", true)?, &cfg, &budget).ok_or("limit")?;
    assert_eq!(cert.check(&p), Some(Status::Unattained));
    cert.witness = w("0", true)?;
    assert!(cert.check(&p).is_none());
    cert.witness = w("2*eps", true)?;
    assert!(cert.check(&p).is_none());
    let q = problem(&["x>=0"], "x>=0")?;
    let point = Witness::Point(BTreeMap::from([("x".into(), Expr::int(0))]));
    let c = engine::optimum(&q, point, &cfg, &budget).ok_or("minimum")?;
    assert_eq!(c.check(&q), Some(Status::Attained));
    assert!(c.check(&p).is_none());
    let c = engine::optimum(&q, w("eps/2", false)?, &cfg, &budget).ok_or("sharp")?;
    assert_eq!(c.check(&q), Some(Status::Sharp));
    Ok(())
}
#[test]
fn coefficient_operations() -> Test {
    let x = Polynomial::<Q>::new(
        vec![0, 1]
            .into_iter()
            .map(|i| Q::from_integer(i.into()))
            .collect(),
    )
    .ok_or("x")?;
    let one = Polynomial::integer(1).ok_or("one")?;
    let square = x.times(&x).ok_or("square")?;
    let (q, r) = square.div_rem(&x).ok_or("division")?;
    assert_eq!(q.coefficients(), x.coefficients());
    assert_eq!(r.zero_test(), Some(true));
    assert!(square.div_rem(&r).is_none());
    let f = Fraction::new(one, x).ok_or("reciprocal")?;
    assert!(f.eval(&Q::default()).is_none());
    assert!(f.quotient(&Fraction::integer(0).ok_or("zero")?).is_none());
    let a = Q::integer(1).ok_or("one")?;
    let z = Q::default();
    assert!(ldlt(&[vec![z.clone(), a.clone()], vec![a.clone(), z]]).is_none());
    assert!(ldlt(&[vec![a.clone(), a.clone()], vec![a.clone(), a]]).is_some());
    Ok(())
}
struct Quadratic;
impl Policy for Quadratic {
    fn actions(&self, _: &Goal) -> Vec<Action> {
        vec![Action::Named("crate::exact::quadratic")]
    }
}
#[test]
fn algebraic_pivots_emit_only_l0() -> Test {
    let mut p = problem(&[], "sqrt(2)*x^2+2*x*y+sqrt(2)*y^2>=0")?;
    p.variables.push("y".into());
    let s = Statement::from(&p);
    let c = engine::prove(
        &s,
        &Quadratic,
        &ProverConfig::default(),
        &SearchBudget::default(),
    )
    .0
    .ok_or("algebraic quadratic")?;
    let Rule::L0(proof) = &c.nodes[0].rule else {
        return Err("not L0".into());
    };
    assert!(
        proof
            .steps
            .iter()
            .any(|r| matches!(r, verify::L0Rule::DivPosFactor { .. }))
    );
    p.check_proof(proof, PolyLimits::default())?;
    Ok(())
}

#[test]
fn matrix_over_a_selected_real_embedding() -> Test {
    use algebra::{
        extension::{Element, Extension},
        field::OrderedField,
    };
    let q = |n: i64| Q::from_integer(n.into());
    let f = Extension::new(vec![q(-2), q(0), q(1)], q(1), q(2)).ok_or("embedding")?;
    let a = f.generator().ok_or("root")?;
    let one = Element::integer(1).ok_or("one")?;
    let b = one.quotient(&a).ok_or("inverse")?;
    let d = ldlt(&[vec![a.clone(), one.clone()], vec![one.clone(), b.clone()]]).ok_or("ldlt")?;
    assert_eq!(d.diagonal[1].zero_test(), Some(true));
    assert_eq!(b.signum(), Some(std::cmp::Ordering::Greater));
    let g = Extension::new(vec![q(-2), q(0), q(1)], q(-2), q(-1)).ok_or("other root")?;
    assert!(a.plus(&g.generator().ok_or("generator")?).is_none());
    let h =
        Extension::new(vec![q(0), q(-2), q(0), q(1)], q(1), q(2)).ok_or("reducible polynomial")?;
    let z = h.element(vec![q(-2), q(0), q(1)]).ok_or("zero residue")?;
    assert_eq!(z.zero_test(), Some(true));
    assert!(one.quotient(&z).is_none());
    Ok(())
}

#[test]
fn executable_reductions_and_budget_isolation() -> Test {
    struct Split;
    impl Policy for Split {
        fn actions(&self, g: &Goal) -> Vec<Action> {
            if g.context.facts().is_empty() {
                vec![Action::Reduce(prover::StepAction::CaseSplit {
                    expr: "x".into(),
                })]
            } else {
                vec![Action::Named("structural_sign")]
            }
        }
    }
    let s = Statement::from(&problem(&[], "x^2>=0")?);
    let cfg = ProverConfig::default();
    let mut budget = SearchBudget {
        depth: 0,
        ..Default::default()
    };
    assert!(engine::prove(&s, &Split, &cfg, &budget).0.is_none());
    budget.depth = 2;
    budget.states = 2;
    assert!(engine::prove(&s, &Split, &cfg, &budget).0.is_none());
    budget.states = 3;
    let (c, stats) = engine::prove(&s, &Split, &cfg, &budget);
    let c = c.ok_or("composition")?;
    assert_eq!(stats.states, 3);
    assert_eq!(c.nodes.len(), 1);
    assert_eq!(c.check(&s), Some(()));
    Ok(())
}

#[test]
fn wire_rejects_forward_references_and_unreachable_terms() -> Test {
    let s = statement(eq(Expr::int(1), Expr::int(1)));
    let mut v = serde_json::to_value(&s)?;
    v["goal"]["Atom"]["nodes"][0] = serde_json::json!({"Neg":0});
    assert!(serde_json::from_value::<Statement>(v).is_err());
    let mut v = serde_json::to_value(&s)?;
    v["goal"]["Atom"]["nodes"]
        .as_array_mut()
        .ok_or("nodes")?
        .push(serde_json::json!({"Variable":"a"}));
    assert!(serde_json::from_value::<Statement>(v).is_err());
    Ok(())
}

#[test]
fn rewrite_uses_an_in_scope_equality_under_binders() -> Test {
    let x = Expr::var("x");
    let f = |a| F::Forall(Sort::Real, Box::new(eq(a, Expr::var("#0"))));
    let mut s = statement(f(x.clone()));
    s.variables.push(("x".into(), Sort::Real));
    s.assumptions = vec![eq(x, Expr::int(1)), f(Expr::int(1))];
    let cert = Certificate {
        version: Certificate::VERSION,
        nodes: vec![
            Node {
                rule: Rule::Assume(1),
                children: vec![],
            },
            Node {
                rule: Rule::Rewrite {
                    equality: 0,
                    reverse: false,
                },
                children: vec![0],
            },
        ],
    };
    assert_eq!(cert.check(&s), Some(()));
    s.assumptions[0] = F::Atom(parse_relation("x>=1")?);
    assert!(cert.check(&s).is_none());
    s.assumptions[0] = F::Atom(parse_relation("x=2")?);
    assert!(cert.check(&s).is_none());
    Ok(())
}

#[test]
fn nonnegative_embedding_is_specific_to_naturals() -> Test {
    let body = F::Atom(Relation {
        lhs: Expr::var("#0"),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let theorem = |s| statement(F::Forall(s, Box::new(body.clone())));
    let c = prove(&theorem(Sort::Nat)).ok_or("missing natural domain")?;
    assert_eq!(c.check(&theorem(Sort::Nat)), Some(()));
    for sort in [Sort::Int, Sort::Rat, Sort::Real] {
        assert!(c.check(&theorem(sort)).is_none())
    }
    let f = F::Exists(Sort::Int, Box::new(eq(Expr::var("#0"), Expr::var("a"))));
    assert_eq!(
        f.free_vars(),
        std::collections::BTreeSet::from(["a".to_owned()])
    );
    Ok(())
}

#[test]
fn check_all_elimination_rules_with_local_assumptions() -> Test {
    let a = eq(Expr::int(0), Expr::int(1));
    let b = eq(Expr::int(2), Expr::int(3));
    for (assumptions, rule) in [
        (
            vec![F::And(Box::new(a.clone()), Box::new(b.clone()))],
            Rule::Split(0),
        ),
        (
            vec![
                a.clone(),
                F::Implies(Box::new(a.clone()), Box::new(b.clone())),
            ],
            Rule::Apply(1),
        ),
        (
            vec![F::Forall(Sort::Rat, Box::new(b.clone()))],
            Rule::Specialize(0, Expr::int(3)),
        ),
        (
            vec![F::Exists(Sort::Nat, Box::new(b.clone()))],
            Rule::Unpack(0, "k".into()),
        ),
    ] {
        let mut s = statement(b.clone());
        s.assumptions = assumptions;
        let g = Goal::new(&s).ok_or("scope")?;
        let mut builder = proof::ir::Builder::default();
        let mut ids = vec![];
        for child in g.expand(&rule).ok_or("elimination")? {
            let i = child
                .context
                .facts()
                .iter()
                .position(|f| **f == child.target)
                .ok_or("fact")?;
            ids.push(
                builder
                    .add(child, Rule::Assume(i), vec![])
                    .ok_or("premise")?,
            );
        }
        builder.add(g, rule, ids).ok_or("composition")?;
        let c = builder.compile(&s).ok_or("compile")?;
        assert_eq!(c.checked(&s).ok_or("replay")?.goal(), &s);
        s.assumptions.clear();
        assert!(c.check(&s).is_none());
    }
    Ok(())
}
