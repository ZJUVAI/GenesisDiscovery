//! Fixed-instance measurements and independent symbolic checks for quadratics.
use super::{Sample, fit, publish, value};
use crate::{Result, knowledge::Library};
use expr::logic::{Formula, Sort};
use expr::{Expr as E, Poly, RelOp, Relation, logic::Statement, parse, parse_relation};
use num_rational::BigRational as Q;
use proof::{CertBuilder, ir::Builder};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use verify::logic::{Goal, Rule};
use verify::{L0Rule as L, Problem};

#[derive(Deserialize)]
pub struct Experiment {
    pub objective: String,
    pub fitting: Vec<i64>,
    pub probes: Vec<i64>,
    pub infer: bool,
}

#[derive(Serialize)]
pub struct Recovery {
    pub expression: Option<E>,
    pub formula: Option<String>,
    pub fitting: usize,
    pub extra: usize,
    pub rejected: usize,
    pub examples: usize,
}

/// Extract the leading and linear coefficients by exact finite differences.
fn coefficients(f: &E) -> Result<(E, E)> {
    let at = |n| {
        Poly::from_expr(
            &f.substitute(&[("x".into(), E::int(n))].into()),
            Default::default(),
        )
    };
    let (zero, plus, minus) = (at(0)?, at(1)?, at(-1)?);
    let half = Q::new(1.into(), 2.into());
    let a = plus
        .add(&minus, Default::default())?
        .scale(&half)
        .sub(&zero, Default::default())?;
    let b = plus.sub(&minus, Default::default())?.scale(&half);
    if a.is_zero() {
        return Err("zero leading coefficient".into());
    }
    Ok((a.to_expr(), b.to_expr()))
}

pub(super) fn prove(lib: &mut Library, f: &E, endpoint: &E, parameters: &[&str]) -> Result<()> {
    let symbolic = !parameters.is_empty();
    let (a, b) = coefficients(f)?;
    let witness = E::mk_div(E::mk_neg(b.clone()), E::mk_mul(E::int(2), a.clone()));
    let mut p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: Relation {
            lhs: f.clone(),
            op: RelOp::Ge,
            rhs: endpoint.clone(),
        },
    };
    for &name in parameters {
        p.variables.push(name.into());
        p.assumptions.push(parse_relation(&format!("{name}>0"))?)
    }
    let lim = Default::default();
    let mut builder = CertBuilder::new(lim);
    builder.seed_assumptions(&p);
    let (n, d) = Poly::rational_from_expr(endpoint, lim)?;
    if !builder.guard_all_denominators(endpoint) {
        return Err("unguarded model denominator".into());
    }
    let d_pos = builder.prove_pos(&d.to_expr()).ok_or("denominator sign")?;
    let mult = builder
        .prove_pos(&E::mk_mul(E::int(4), a.clone()))
        .ok_or("quadratic sign")?;
    let t = E::mk_add(E::mk_mul(E::mk_mul(E::int(2), a), E::var("x")), b);
    let sq = builder.push_step(L::SquareNonNeg(t));
    let product = builder.push_step(L::MulNonNeg(sq, d_pos));
    let quotient = Poly::from_expr(f, lim)?
        .mul(&d, lim)?
        .sub(&n, lim)?
        .to_expr();
    let conclusion = builder.push_step(L::DivPosFactor {
        product_step: product,
        pos_factor_step: mult,
        quotient,
    });
    let c = builder.finish(conclusion);
    p.check_proof(&c, lim)?;
    publish(
        lib,
        Statement::from(&p),
        c.into(),
        if symbolic {
            "family bound"
        } else {
            "instance bound"
        },
    )?;
    // Bind the attaining point to the original objective. Replay reconstructs
    // its domain obligations before it checks the substituted equality.
    p.variables.remove(0);
    let mut local = Statement::from(&p);
    let body = Formula::atom(
        f.substitute(&[("x".into(), E::var("#0"))].into()),
        RelOp::Eq,
        endpoint.clone(),
    );
    local.goal = Formula::Exists(Sort::Real, Box::new(body));
    let goal = Goal::new(&local).ok_or("invalid existential")?;
    let mut graph = Builder::default();
    let rule = Rule::Witness(witness);
    let mut children = vec![];
    for child in goal.expand(&rule).ok_or("invalid witness")? {
        let obligation = child.arithmetic().ok_or("witness scope")?;
        let cert = match obligation.goal.op {
            RelOp::Eq => proof::prove_equality_cert(&obligation, lim).ok_or("exact attainment")?,
            RelOp::Ne if obligation.goal.rhs == E::int(0) => {
                let mut b = CertBuilder::new(lim);
                b.seed_assumptions(&obligation);
                let positive = b
                    .prove_pos(&obligation.goal.lhs)
                    .ok_or("witness denominator")?;
                let id = b.push_step(L::InvertPos(positive));
                b.finish(id)
            }
            _ => return Err("unsupported witness obligation".into()),
        };
        children.push(
            graph
                .add(child, Rule::L0(Box::new(cert)), vec![])
                .ok_or("invalid witness proof")?,
        );
    }
    graph.add(goal, rule, children).ok_or("existence proof")?;
    let c = graph.compile(&local).ok_or("compile witness")?;
    publish(
        lib,
        local,
        c,
        if symbolic {
            "family equality"
        } else {
            "instance equality"
        },
    )
}
fn observe(f: &E, k: i64, lib: &mut Library) -> Result<Sample> {
    if k <= 0 {
        return Err("positive parameter required".into());
    }
    let g = f.substitute(&[("k".into(), E::int(k))].into());
    let (a, b) = coefficients(&g)?;
    let w = E::mk_div(E::mk_neg(b), E::mk_mul(E::int(2), a)).eval_rational(&BTreeMap::new())?;
    let y = g.eval_rational(&[("x".into(), w)].into())?;
    prove(lib, &g, &E::Num(y.clone()), &[])?;
    Ok(([("k".into(), k)].into(), y))
}
pub fn run(input: &Experiment) -> Result<(Library, Recovery)> {
    let f = parse(&input.objective)?;
    let mut lib = Library::default();
    let mut seen = std::collections::BTreeSet::new();
    if input.fitting.len() + input.probes.len() > 128
        || input.fitting.is_empty()
        || input.probes.is_empty()
        || !input
            .fitting
            .iter()
            .chain(&input.probes)
            .all(|x| seen.insert(*x))
    {
        return Err("empty or overlapping split".into());
    }
    let mut samples = input
        .fitting
        .iter()
        .map(|k| observe(&f, *k, &mut lib))
        .collect::<Result<Vec<_>>>()?;
    let probes = input
        .probes
        .iter()
        .map(|k| observe(&f, *k, &mut lib))
        .collect::<Result<Vec<_>>>()?;
    let mut result = Recovery {
        expression: None,
        formula: None,
        fitting: samples.len(),
        extra: 0,
        rejected: 0,
        examples: seen.len(),
    };
    if input.infer {
        loop {
            let mut model = None;
            for cost in 0..=6 {
                for den in 0..=cost.min(3) {
                    if let Ok(g) = fit(&samples, cost - den, den, false) {
                        model = Some(g);
                        break;
                    }
                }
                if model.is_some() {
                    break;
                }
            }
            let invalid = probes.iter().find(|(x, y)| {
                model.as_ref().and_then(|g| value(g, x)).as_ref() != Some(y)
                    && !samples.iter().any(|(k, _)| k == x)
            });
            if let Some(example) = invalid {
                result.rejected += usize::from(model.is_some());
                result.extra += 1;
                samples.push(example.clone());
                continue;
            }
            let g = model.ok_or("insufficient independent observations")?;
            prove(&mut lib, &f, &g, &["k"])?;
            result.formula = Some(g.to_string());
            result.expression = Some(g);
            break;
        }
    }
    Ok((lib, result))
}
