//! Strengthen a supplied gap with moment corrections. Recover the lower
//! envelope of feasible affine objectives, then certify each interval.
use super::*;
use crate::generalize::{fit, publish, value};
use expr::logic::{Formula as F, Sort};
use proof::{CertBuilder, ir::Builder};
use verify::{
    L0Rule as L,
    logic::{Goal, Rule},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    baseline: String,
    max_degree: u32,
}
#[derive(Serialize)]
struct Segment {
    lower: String,
    upper: Option<String>,
    value: String,
    model: E,
    point: Vec<String>,
}
#[derive(Clone)]
struct Line {
    f: Q,
    g: Q,
    x: Point,
}

fn insert(lib: &mut Library, p: &Problem, label: &str) -> Result<()> {
    let e = if let Some(c) = order::prove(p) {
        Evidence::Proof(c.into())
    } else {
        let escalated = prove_escalated(p);
        let level = escalated.replay(&Statement::from(p).into())?;
        if level != EvidenceLevel::Proved {
            return Err(format!("proof failed for {}", p.goal).into());
        }
        escalated
    };
    record(lib, p, e, label)?;
    Ok(())
}
fn line_form(line: &Line) -> Result<E> {
    // The probes recover the value at this particular feasible point.
    let sample = |k: i64| ([("k".to_string(), k)].into(), &line.f - q(k, 1) * &line.g);
    let model = fit(&[sample(0), sample(1)], 1, 0, false)?;
    for k in [2, 5, 9] {
        let (x, y) = sample(k);
        if value(&model, &x) != Some(y) {
            return Err("failed affine probe".into());
        }
    }
    Ok(model)
}
fn domain(lo: &Q, hi: Option<&Q>) -> Vec<Relation> {
    let k = E::var("k");
    let mut v = vec![ge(k.clone(), E::Num(lo.clone()))];
    if let Some(h) = hi {
        v.push(ge(E::Num(h.clone()), k))
    }
    v
}
fn witness(b: &mut Builder, goal: Goal, x: &Point, i: usize) -> Option<usize> {
    let rule = match &goal.target {
        F::Exists(..) => Rule::Witness(E::Num(x.get(V.get(i).copied()?)?.clone())),
        F::And(..) => Rule::Pair,
        F::Atom(_) => {
            let p = goal.arithmetic()?;
            let c = if p.goal.op == RelOp::Eq {
                proof::prove_equality_cert(&p, Default::default())?
            } else {
                proof::prove_order_cert(&p, Default::default())?
            };
            Rule::L0(Box::new(c))
        }
        _ => return None,
    };
    let next = i + usize::from(matches!(rule, Rule::Witness(_)));
    let children = goal
        .expand(&rule)?
        .into_iter()
        .map(|g| witness(b, g, x, next))
        .collect::<Option<Vec<_>>>()?;
    b.add(goal, rule, children)
}
fn attainment(lib: &mut Library, p: &Problem, x: &Point) -> Result<()> {
    let bind = V
        .iter()
        .enumerate()
        .map(|(i, v)| (v.to_string(), E::var(format!("#{}", 2 - i))))
        .collect();
    let rel = |r: &Relation| F::atom(r.lhs.substitute(&bind), r.op, r.rhs.substitute(&bind));
    let mut body = p.assumptions[..4].iter().map(rel).collect::<Vec<_>>();
    body.push(rel(&Relation {
        op: RelOp::Eq,
        ..p.goal.clone()
    }));
    let mut goal = F::conjunction(body);
    for _ in 0..3 {
        goal = F::Exists(Sort::Real, Box::new(goal))
    }
    let s = Statement {
        variables: vec![("k".into(), Sort::Real)],
        assumptions: p.assumptions[4..].iter().cloned().map(F::Atom).collect(),
        goal,
    };
    let mut b = Builder::default();
    witness(&mut b, Goal::new(&s).ok_or("witness scope")?, x, 0).ok_or("attainment proof")?;
    publish(
        lib,
        s.clone(),
        b.compile(&s).ok_or("attainment graph")?,
        "attained throughout interval",
    )
}

fn envelope(lib: &mut Library, f: &E, g: &E, lines: &[Line]) -> Result<Vec<Segment>> {
    let mut pieces = vec![];
    let mut cover = vec![];
    let mut start = Q::zero();
    for _ in 0..=lines.len() {
        let at = |line: &Line| &line.f - &start * &line.g;
        let line = lines
            .iter()
            .min_by_key(|l| (at(l), -&l.g))
            .ok_or("missing supports")?;
        let end = lines
            .iter()
            .filter(|l| l.g > line.g)
            .map(|l| (&l.f - &line.f) / (&l.g - &line.g))
            .filter(|t| t > &start)
            .min();
        let model = line_form(line)?;
        let mut p = problem(
            E::mk_sub(f.clone(), E::mk_mul(E::var("k"), g.clone())),
            model.clone(),
        );
        p.variables.push("k".into());
        let guards = domain(&start, end.as_ref());
        p.assumptions.extend(guards.clone());
        insert(lib, &p, "parameter interval")?;
        attainment(lib, &p, &line.x)?;
        cover.push(F::conjunction(guards.into_iter().map(F::Atom).collect()));
        pieces.push(Segment {
            lower: start.to_string(),
            upper: end.as_ref().map(ToString::to_string),
            value: model.to_string(),
            model,
            point: line.x.values().map(ToString::to_string).collect(),
        });
        if let Some(t) = end { start = t } else { break }
    }
    let goal = cover
        .into_iter()
        .reduce(|a, b| F::Or(Box::new(a), Box::new(b)))
        .ok_or("no intervals")?;
    let s = Statement {
        variables: vec![("k".into(), Sort::Real)],
        assumptions: vec![F::atom(E::var("k"), RelOp::Ge, E::int(0))],
        goal,
    };
    let mut b = Builder::default();
    b.add(Goal::new(&s).ok_or("scope")?, Rule::Real, vec![])
        .ok_or("incomplete interval cover")?;
    publish(
        lib,
        s.clone(),
        b.compile(&s).ok_or("cover")?,
        "parameter coverage",
    )?;
    Ok(pieces)
}

fn implies(
    lib: &mut Library,
    base: &Problem,
    strong: &Problem,
    correction: &Problem,
    k: &Q,
) -> Result<()> {
    let a = Statement::from(strong);
    let b = Statement::from(base);
    let s = crate::retrieve::implication(&a, &b, false).ok_or("implication scope")?;
    let mut dag = Builder::default();
    let root = Goal::new(&s).ok_or("scope")?;
    let after = root.expand(&Rule::Intro).ok_or("intro")?.remove(0);
    let cut = Rule::Cut(F::Atom(correction.goal.clone()));
    let children = after.expand(&cut).ok_or("cut")?;
    let pos =
        order::prove(&children[0].arithmetic().ok_or("correction")?).ok_or("correction proof")?;
    let first = dag
        .add(children[0].clone(), Rule::L0(Box::new(pos)), vec![])
        .ok_or("cut proof")?;
    let p = children[1].arithmetic().ok_or("child")?;
    let mut builder = CertBuilder::new(Default::default());
    let n = p.assumptions.len();
    let left = builder.push_step(L::Assume(n - 2));
    let right = builder.push_step(L::Assume(n - 1));
    let scale = builder.push_step(L::ConstPos(k.clone()));
    let term = builder.push_step(L::MulNonNeg(scale, right));
    let id = builder.push_step(L::AddNonNeg(left, term));
    let second = dag
        .add(
            children[1].clone(),
            Rule::L0(Box::new(builder.finish(id))),
            vec![],
        )
        .ok_or("addition")?;
    let mid = dag
        .add(after, cut, vec![first, second])
        .ok_or("cut graph")?;
    dag.add(root, Rule::Intro, vec![mid]).ok_or("intro graph")?;
    let c = dag.compile(&s).ok_or("implication graph")?;
    crate::classes::Implications::default().link(&a, &b, Evidence::Proof(c.clone()))?;
    publish(lib, s, c, "checked strengthening")
}

pub fn run(cfg: Input, out: &Path) -> Result<()> {
    if !(2..=6).contains(&cfg.max_degree) {
        return Err("invalid degree".into());
    }
    let f = expr::parse(&cfg.baseline)?;
    let base = problem(f.clone(), E::int(0));
    let mut lib = Library::default();
    insert(&mut lib, &base, "baseline")?;
    let points = grid(6);
    let mut reports = vec![];
    for d in 2..=cfg.max_degree {
        let moment = V
            .map(|v| E::mk_pow(E::var(v), E::int(d.into())))
            .into_iter()
            .reduce(E::mk_add)
            .ok_or("empty basis")?;
        let minimum = points
            .iter()
            .map(|x| moment.eval_rational(x))
            .collect::<std::result::Result<Vec<_>, _>>()?
            .into_iter()
            .min()
            .ok_or("minimum")?;
        let g = E::mk_sub(moment, E::Num(minimum));
        let correction = problem(g.clone(), E::int(0));
        insert(&mut lib, &correction, "nonnegative correction")?;
        let lines = points
            .iter()
            .map(|x| {
                Ok(Line {
                    x: x.clone(),
                    f: f.eval_rational(x)?,
                    g: g.eval_rational(x)?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let Some((k, point)) = lines
            .iter()
            .filter(|l| l.g.is_positive())
            .map(|l| (&l.f / &l.g, &l.x))
            .min_by_key(|v| v.0.clone())
        else {
            continue;
        };
        if !k.is_positive() || !lines.iter().any(|l| l.f > &k * &l.g) {
            continue;
        }
        let strong = problem(f.clone(), E::mk_mul(E::Num(k.clone()), g.clone()));
        let proved = if let Some(c) = order::prove(&strong) {
            Some(Evidence::Proof(c.into()))
        } else {
            let e = prove_escalated(&strong);
            match e.replay(&Statement::from(&strong).into())? {
                EvidenceLevel::Proved => Some(e),
                EvidenceLevel::Disproved => {
                    record(&mut lib, &strong, e, "unconfirmed refinement")?;
                    reports.push(serde_json::json!({"correction":g.to_string(),"candidate":k.to_string(),"level":EvidenceLevel::Disproved}));
                    continue;
                }
                _ => None,
            }
        };
        let Some(strong_evidence) = proved else {
            let gap = E::mk_sub(strong.goal.lhs.clone(), strong.goal.rhs.clone());
            let x = local(&gap, point)?;
            let evidence = if gap.eval_rational(&x)?.is_negative() {
                Evidence::Counterexample(Box::new(CounterexampleCert {
                    assignment: x,
                    precision_bits: 128,
                }))
            } else {
                Evidence::Unknown("ordered and escalated search incomplete".into())
            };
            let level = evidence.replay(&Statement::from(&strong).into())?;
            record(&mut lib, &strong, evidence, "unconfirmed refinement")?;
            reports.push(serde_json::json!({"correction":g.to_string(),"candidate":k.to_string(),"level":level}));
            continue;
        };
        record(&mut lib, &strong, strong_evidence, "strict refinement")?;
        equality(&mut lib, &strong, point)?;
        for l in &lines {
            if l.g.is_zero() && l.f.is_zero() {
                equality(&mut lib, &strong, &l.x)?;
                break;
            }
        }
        // Bind the sign test to the same point as the sharp equality.
        let mut strict = problem(g.clone(), E::int(0));
        strict.goal.op = RelOp::Le;
        record(
            &mut lib,
            &strict,
            Evidence::Counterexample(Box::new(CounterexampleCert {
                assignment: point.clone(),
                precision_bits: 128,
            })),
            "positive correction at equality",
        )?;
        implies(&mut lib, &base, &strong, &correction, &k)?;
        let mut symbolic = Library::default();
        let (pieces, unresolved) = match envelope(&mut symbolic, &f, &g, &lines) {
            Ok(pieces) => {
                for row in symbolic.records {
                    lib.insert(row)?
                }
                (pieces, None)
            }
            Err(err) => (vec![], Some(err.to_string())),
        };
        reports.push(serde_json::json!({"correction":g.to_string(),"best":k.to_string(),"segments":pieces,"unresolved":unresolved}));
    }
    lib.export(out)?;
    println!("{}", serde_json::to_string(&reports)?);
    Ok(())
}
