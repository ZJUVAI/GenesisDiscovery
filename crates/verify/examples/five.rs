//! Replay local identities and require a derivation of every missing equation.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
type Step = ([usize; 5], usize, [i32; 5]);
fn face(v: [usize; 5], i: usize) -> [usize; 4] {
    let mut q = [0; 4];
    q[..i].copy_from_slice(&v[..i]);
    q[i..].copy_from_slice(&v[i + 1..]);
    q
}
fn equation([a, b, c, d]: [usize; 4]) -> E {
    let k = |i, j| E::var(format!("w{i}_{j}"));
    E::mk_add(
        E::mk_sub(E::mk_mul(k(a, b), k(c, d)), E::mk_mul(k(a, c), k(b, d))),
        E::mk_mul(k(a, d), k(b, c)),
    )
}
fn claim(lhs: E, op: RelOp) -> Relation {
    Relation {
        lhs,
        op,
        rhs: E::int(0),
    }
}
fn replay(t: usize, rule: [i32; 5]) -> Option<usize> {
    if rule[t] <= 0 {
        return None;
    }
    let mut assumptions = vec![];
    let mut ideal_terms = vec![];
    let mut divisor = None;
    let mut pos = 0;
    for (i, c) in rule.into_iter().enumerate() {
        if c == 0 {
            continue;
        }
        let id = c.unsigned_abs() - 1;
        if id >= 25 || id / 5 >= id % 5 {
            return None;
        }
        let k = E::var(format!("w{}_{}", id / 5, id % 5));
        if i == t {
            pos = assumptions.len();
            assumptions.push(claim(k.clone(), RelOp::Gt));
            divisor = Some(k);
        } else {
            ideal_terms.push((if c > 0 { E::mk_neg(k) } else { k }, assumptions.len()));
            assumptions.push(claim(equation(face([0, 1, 2, 3, 4], i)), RelOp::Eq));
        }
    }
    let goal = equation(face([0, 1, 2, 3, 4], t));
    let p = Problem {
        variables: (0..5)
            .flat_map(|a| (a + 1..5).map(move |b| format!("w{a}_{b}")))
            .collect(),
        assumptions,
        goal: claim(goal.clone(), RelOp::Eq),
    };
    let mut steps: Vec<_> = (0..p.assumptions.len()).map(R::Assume).collect();
    let product_step = steps.len();
    steps.push(R::PolyIdentity {
        target: E::mk_mul(divisor?, goal.clone()),
        base: None,
        ideal_terms,
    });
    steps.push(R::DivPosFactor {
        product_step,
        pos_factor_step: pos,
        quotient: goal,
    });
    let cert = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default()).ok()?;
    Some(cert.step_count())
}
fn check((n, trace): (usize, Vec<Step>)) -> Option<(usize, usize, usize)> {
    if !(5..=16).contains(&n) {
        return None;
    }
    let mut known = BTreeSet::new();
    for i in 0..n - 3 {
        for j in i + 2..n - 1 {
            known.insert([i, i + 1, j, j + 1]);
        }
    }
    let seeds = known.len();
    let mut cache = BTreeSet::new();
    let mut steps = 0;
    for (v, t, rule) in trace {
        if !v.windows(2).all(|w| w[0] < w[1]) || v[4] >= n || t >= 5 {
            return None;
        }
        for (i, &c) in rule.iter().enumerate() {
            if i != t && c != 0 && !known.contains(&face(v, i)) {
                return None;
            }
        }
        if !known.insert(face(v, t)) {
            return None;
        }
        if cache.insert((t, rule)) {
            steps += replay(t, rule)?;
        }
    }
    (known.len() == n * (n - 1) * (n - 2) * (n - 3) / 24).then_some((seeds, known.len(), steps))
}
fn counter(
    (n, i, j, values): (usize, usize, usize, Vec<num_rational::BigRational>),
) -> Option<usize> {
    if !(4..=16).contains(&n)
        || i >= n - 3
        || j < i + 2
        || j >= n - 1
        || values.len() != n * (n - 1) / 2
    {
        return None;
    }
    let variables: Vec<_> = (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| format!("w{a}_{b}")))
        .collect();
    let mut assumptions: Vec<_> = variables
        .iter()
        .map(|v| claim(E::var(v), RelOp::Gt))
        .collect();
    for a in 0..n - 3 {
        for b in a + 2..n - 1 {
            if (a, b) != (i, j) {
                assumptions.push(claim(equation([a, a + 1, b, b + 1]), RelOp::Eq));
            }
        }
    }
    let cert = verify::CounterexampleCert {
        assignment: variables.iter().cloned().zip(values).collect(),
        precision_bits: 128,
    };
    let p = Problem {
        variables,
        assumptions,
        goal: claim(equation([i, i + 1, j, j + 1]), RelOp::Eq),
    };
    verify::verify_counterexample(&p, &cert).ok()?;
    Some(0)
}
fn sign(
    (n, target, positive, values): (usize, [usize; 4], bool, Vec<i64>),
    metric: bool,
) -> Option<usize> {
    if !(4..=16).contains(&n)
        || target[3] >= n
        || target.windows(2).any(|w| w[0] >= w[1])
        || values.len() != n * (n - 1) / 2
    {
        return None;
    }
    let variables: Vec<_> = (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| format!("w{a}_{b}")))
        .collect();
    let mut assumptions: Vec<_> = variables
        .iter()
        .map(|v| claim(E::var(v), RelOp::Gt))
        .collect();
    let signed = |v| {
        if positive {
            equation(v)
        } else {
            E::mk_neg(equation(v))
        }
    };
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                if metric {
                    let edge = |i, j| E::var(format!("w{i}_{j}"));
                    let sides = [edge(a, b), edge(a, c), edge(b, c)];
                    for i in 0..3 {
                        let sum = E::mk_add(sides[(i + 1) % 3].clone(), sides[(i + 2) % 3].clone());
                        assumptions.push(claim(E::mk_sub(sum, sides[i].clone()), RelOp::Gt));
                    }
                }
                for d in c + 1..n {
                    let quad = [a, b, c, d];
                    if quad != target {
                        assumptions.push(claim(signed(quad), RelOp::Gt));
                    }
                }
            }
        }
    }
    let cert = verify::CounterexampleCert {
        assignment: variables
            .iter()
            .cloned()
            .zip(
                values
                    .into_iter()
                    .map(|v| num_rational::BigRational::from_integer(v.into())),
            )
            .collect(),
        precision_bits: 128,
    };
    let p = Problem {
        variables,
        assumptions,
        goal: claim(signed(target), RelOp::Ge),
    };
    verify::verify_counterexample(&p, &cert).ok()?;
    Some(0)
}
#[derive(serde::Deserialize)]
enum Decision {
    Metric(Vec<i64>),
    Impossible([i32; 5]),
}
fn pattern((p, decision): ([i32; 5], Decision)) -> Option<usize> {
    if p.iter().any(|x| !(-1..=1).contains(x)) {
        return None;
    }
    let variables: Vec<_> = (0..5)
        .flat_map(|a| (a + 1..5).map(move |b| format!("w{a}_{b}")))
        .collect();
    let mut assumptions: Vec<_> = variables
        .iter()
        .map(|v| claim(E::var(v), RelOp::Gt))
        .collect();
    for (i, s) in p.iter().enumerate() {
        let q = equation(face([0, 1, 2, 3, 4], i));
        assumptions.push(claim(
            if *s < 0 { E::mk_neg(q) } else { q },
            if *s == 0 { RelOp::Eq } else { RelOp::Gt },
        ));
    }
    let mut problem = Problem {
        variables,
        assumptions,
        goal: claim(E::int(0), RelOp::Gt),
    };
    match decision {
        Decision::Metric(v) => {
            if v.len() != 10 {
                return None;
            }
            for a in 0..5 {
                for b in a + 1..5 {
                    for c in b + 1..5 {
                        let edge = |i, j| E::var(format!("w{i}_{j}"));
                        let sides = [edge(a, b), edge(a, c), edge(b, c)];
                        for i in 0..3 {
                            let sum =
                                E::mk_add(sides[(i + 1) % 3].clone(), sides[(i + 2) % 3].clone());
                            problem
                                .assumptions
                                .push(claim(E::mk_sub(sum, sides[i].clone()), RelOp::Gt));
                        }
                    }
                }
            }
            let cert = verify::CounterexampleCert {
                assignment: problem
                    .variables
                    .iter()
                    .cloned()
                    .zip(
                        v.into_iter()
                            .map(|x| num_rational::BigRational::from_integer(x.into())),
                    )
                    .collect(),
                precision_bits: 128,
            };
            verify::verify_counterexample(&problem, &cert).ok()?;
            Some(0)
        }
        Decision::Impossible(rule) => {
            let mut steps: Vec<_> = (0..15).map(R::Assume).collect();
            let mut base = None;
            let mut ideal_terms = vec![];
            for (i, c) in rule.into_iter().enumerate() {
                if c == 0 {
                    continue;
                }
                let id = c.unsigned_abs() - 1;
                if id >= 25 || id / 5 >= id % 5 {
                    return None;
                }
                let name = format!("w{}_{}", id / 5, id % 5);
                let e = problem.variables.iter().position(|v| v == &name)?;
                if p[i] == 0 {
                    let k = E::var(name);
                    ideal_terms.push((if c < 0 { E::mk_neg(k) } else { k }, 10 + i));
                } else {
                    if c.signum() != p[i] {
                        return None;
                    }
                    steps.push(R::MulPos(e, 10 + i));
                    if let Some(old) = base {
                        steps.push(R::AddNonNeg(old, steps.len() - 1));
                    }
                    base = Some(steps.len() - 1);
                }
            }
            steps.push(R::PolyIdentity {
                target: E::int(0),
                base: Some(base?),
                ideal_terms,
            });
            let cert = ProofCert {
                conclusion: steps.len() - 1,
                steps,
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                denom_guards: vec![],
            };
            verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
            Some(cert.step_count())
        }
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let metric = std::env::args().nth(1).as_deref() == Some("--metric");
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--patterns") {
            println!(
                "{}",
                serde_json::to_string(&pattern(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        if metric || std::env::args().nth(1).as_deref() == Some("--sign") {
            println!(
                "{}",
                serde_json::to_string(&sign(serde_json::from_str(&line?)?, metric))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--remove") {
            println!(
                "{}",
                serde_json::to_string(&counter(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
