//! Exact sparse support search on the closed three-coordinate simplex.
mod order;
pub mod refine;
mod review;
use crate::{Result, evidence::*, knowledge::Library};
use expr::{Expr as E, Poly, RelOp, Relation, logic::Statement};
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use verify::{CounterexampleCert, EvidenceLevel, Problem};
const V: [&str; 3] = ["a", "b", "c"];
fn q(x: i64, d: i64) -> Q {
    Q::new(x.into(), d.into())
}
fn poly(e: &E) -> Result<Poly> {
    Ok(Poly::from_expr(e, Default::default())?)
}
fn sum() -> E {
    E::mk_add(E::mk_add(E::var("a"), E::var("b")), E::var("c"))
}
fn ge(lhs: E, rhs: E) -> Relation {
    Relation {
        lhs,
        rhs,
        op: RelOp::Ge,
    }
}
fn constraint() -> Relation {
    Relation {
        lhs: sum(),
        rhs: E::int(3),
        op: RelOp::Eq,
    }
}
fn problem(lhs: E, rhs: E) -> Problem {
    let mut assumptions = V
        .iter()
        .map(|v| ge(E::var(*v), E::int(0)))
        .collect::<Vec<_>>();
    assumptions.push(constraint());
    Problem {
        variables: V.map(String::from).into(),
        assumptions,
        goal: ge(lhs, rhs),
    }
}
fn grid(n: i64) -> Vec<Point> {
    let mut rows = vec![];
    for i in 0..=n {
        for j in 0..=n - i {
            rows.push(
                V.map(String::from)
                    .into_iter()
                    .zip([i, j, n - i - j].map(|x| q(3 * x, n)))
                    .collect(),
            );
        }
    }
    rows
}
fn record(lib: &mut Library, p: &Problem, e: Evidence, label: &str) -> Result<String> {
    let row = Record::checked(
        Statement::from(p).into(),
        e,
        Attempt {
            generator: label.into(),
            reason: "exact replay".into(),
            ..Default::default()
        },
    )?;
    let id = row.id.clone();
    lib.insert(row)?;
    Ok(id)
}
fn equality(lib: &mut Library, p: &Problem, x: &Point) -> Result<()> {
    let s = Source {
        claim: Claim::Equality(Box::new(p.clone()), x.clone()),
        parameters: Default::default(),
    };
    lib.insert(Record::checked(
        s,
        Evidence::Equality,
        Attempt {
            generator: "feasible equality".into(),
            ..Default::default()
        },
    )?)
}
pub(super) fn prove_escalated(p: &Problem) -> Evidence {
    if let Some(c) = order::prove_with_sos(p) {
        return Evidence::Proof(c.into());
    }
    let cfg = prover::ProverConfig {
        max_counterexample_samples: 512,
        max_sos_vars: p.variables.len().max(4),
        max_sos_degree: 6,
        max_multiplier_degree: 2,
        max_multistep_depth: 1,
        timeout: 5,
    };
    crate::engine::solve(&Statement::from(p), &crate::engine::DefaultPolicy, &cfg, 64).0
}

fn check(p: &Problem, escalate: bool) -> (Evidence, &'static str) {
    if let Some(c) = order::prove(p) {
        return (Evidence::Proof(c.into()), "case split");
    }
    let cfg = prover::ProverConfig {
        max_counterexample_samples: 16,
        max_sos_vars: 3,
        max_sos_degree: 4,
        max_multiplier_degree: 0,
        max_multistep_depth: 0,
        timeout: 1,
    };
    let e = crate::engine::solve(&Statement::from(p), &crate::engine::DefaultPolicy, &cfg, 12).0;
    if !escalate || !matches!(e, Evidence::Unknown(_)) {
        return (e, "standard search");
    }
    (prove_escalated(p), "escalated search")
}

fn default_true() -> bool {
    true
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    seed: u64,
    degree: u32,
    width: usize,
    limit: usize,
    bits: u64,
    symmetry: String,
    anchor: bool,
    feedback: bool,
    #[serde(default)]
    adaptive: bool,
    rational: bool,
    #[serde(default)]
    cyclic_denominators: bool,
    #[serde(default = "default_true")]
    escalate: bool,
    #[serde(default)]
    baseline_filter: bool,
}
#[derive(Default, Serialize)]
struct Stats {
    basis: usize,
    proposals: usize,
    duplicates: usize,
    screened: usize,
    feedback_hits: usize,
    tangent: usize,
    attempts: usize,
    transported: usize,
    baseline_filtered: usize,
    proved: usize,
    disproved: usize,
    unknown: usize,
}
fn orbit(x: [u32; 3], sym: bool) -> BTreeSet<[u32; 3]> {
    let mut set = BTreeSet::new();
    for mut a in [x, [x[1], x[0], x[2]]] {
        for _ in 0..3 {
            set.insert(a);
            a.rotate_left(1)
        }
        if !sym {
            break;
        }
    }
    set
}
fn basis(cfg: &Config) -> Vec<E> {
    let mut terms = vec![E::int(1)];
    let mut seen = BTreeSet::new();
    for d in 2..=cfg.degree {
        for i in 0..=d {
            for j in 0..=d - i {
                let v = [i, j, d - i - j];
                let mut sets = vec![orbit(v, cfg.symmetry == "symmetric")];
                if cfg.symmetry == "infer" {
                    sets.push(orbit(v, true));
                }
                for set in sets {
                    if !seen.insert(set.clone()) {
                        continue;
                    }
                    let t = Poly::from_terms(
                        set.iter()
                            .map(|a| {
                                (
                                    expr::Monomial::from_powers(
                                        V.map(String::from)
                                            .into_iter()
                                            .zip(*a)
                                            .filter(|(_, n)| *n > 0)
                                            .collect(),
                                    ),
                                    Q::one(),
                                )
                            })
                            .collect(),
                    )
                    .to_expr();
                    terms.push(t);
                }
            }
        }
    }
    if cfg.rational {
        let den = E::mk_add(E::int(1), terms[1].clone());
        for i in 1..terms.len() {
            terms.push(E::mk_div(terms[i].clone(), den.clone()));
        }
    }
    if cfg.cyclic_denominators {
        let cyc_sum = |f: fn(E, E, E) -> E| {
            let (a, b, c) = (E::var("a"), E::var("b"), E::var("c"));
            E::mk_add(
                E::mk_add(
                    f(a.clone(), b.clone(), c.clone()),
                    f(b.clone(), c.clone(), a.clone()),
                ),
                f(c, a, b),
            )
        };
        let pow = |x: E, p: u32| {
            if p == 1 {
                x
            } else {
                E::mk_pow(x, E::int(i64::from(p)))
            }
        };
        for p in 1..=3u32 {
            let f1: fn(E, E, E) -> E = match p {
                1 => |a, b, c| E::mk_div(a, E::mk_add(E::mk_add(b, c), E::int(1))),
                2 => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a, E::int(2)),
                        E::mk_add(E::mk_add(b, c), E::int(1)),
                    )
                },
                _ => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a, E::int(3)),
                        E::mk_add(E::mk_add(b, c), E::int(1)),
                    )
                },
            };
            terms.push(cyc_sum(f1));
            let f2: fn(E, E, E) -> E = match p {
                1 => |a, b, c| {
                    E::mk_div(
                        a,
                        E::mk_add(
                            E::mk_add(E::mk_pow(b, E::int(2)), E::mk_pow(c, E::int(2))),
                            E::int(1),
                        ),
                    )
                },
                2 => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a, E::int(2)),
                        E::mk_add(
                            E::mk_add(E::mk_pow(b, E::int(2)), E::mk_pow(c, E::int(2))),
                            E::int(1),
                        ),
                    )
                },
                _ => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a, E::int(3)),
                        E::mk_add(
                            E::mk_add(E::mk_pow(b, E::int(2)), E::mk_pow(c, E::int(2))),
                            E::int(1),
                        ),
                    )
                },
            };
            terms.push(cyc_sum(f2));
            let f3: fn(E, E, E) -> E = match p {
                1 => |a, b, c| {
                    E::mk_div(
                        a.clone(),
                        E::mk_add(
                            E::mk_add(E::mk_pow(a, E::int(2)), E::mk_mul(b, c)),
                            E::int(1),
                        ),
                    )
                },
                2 => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a.clone(), E::int(2)),
                        E::mk_add(
                            E::mk_add(E::mk_pow(a, E::int(2)), E::mk_mul(b, c)),
                            E::int(1),
                        ),
                    )
                },
                _ => |a, b, c| {
                    E::mk_div(
                        E::mk_pow(a.clone(), E::int(3)),
                        E::mk_add(
                            E::mk_add(E::mk_pow(a, E::int(2)), E::mk_mul(b, c)),
                            E::int(1),
                        ),
                    )
                },
            };
            terms.push(cyc_sum(f3));
        }
        let _ = pow;
        terms.push(cyc_sum(|a, b, _c| {
            E::mk_div(
                E::mk_mul(a.clone(), b.clone()),
                E::mk_add(E::mk_add(a, b), E::int(1)),
            )
        }));
        terms.push(cyc_sum(|a, b, c| {
            E::mk_div(
                E::mk_mul(E::mk_pow(a, E::int(2)), b.clone()),
                E::mk_add(E::mk_add(b, c), E::int(1)),
            )
        }));
    }
    terms
}
fn table(b: &[E], xs: &[Point]) -> Result<Vec<Vec<Q>>> {
    xs.iter()
        .map(|x| b.iter().map(|e| Ok(e.eval_rational(x)?)).collect())
        .collect()
}
fn lin(b: &[E], idx: &[usize], c: &[Q]) -> E {
    idx.iter()
        .copied()
        .zip(c)
        .filter(|(_, k)| !k.is_zero())
        .map(|(i, k)| {
            if k.is_one() {
                b[i].clone()
            } else if i == 0 {
                E::Num(k.clone())
            } else {
                E::mk_mul(E::Num(k.clone()), b[i].clone())
            }
        })
        .reduce(E::mk_add)
        .unwrap_or(E::int(0))
}
fn dot(row: &[Q], idx: &[usize], c: &[Q]) -> Q {
    idx.iter().copied().zip(c).map(|(i, k)| &row[i] * k).sum()
}
fn cross(u: &[Q], v: &[Q], idx: &[usize]) -> Vec<Q> {
    let [i, j, k] = [idx[0], idx[1], idx[2]];
    vec![
        &u[j] * &v[k] - &u[k] * &v[j],
        &u[k] * &v[i] - &u[i] * &v[k],
        &u[i] * &v[j] - &u[j] * &v[i],
    ]
}
fn null_ray(rows: &[&[Q]], idx: &[usize]) -> Option<Vec<Q>> {
    let mat = rows
        .iter()
        .map(|r| idx.iter().map(|&i| r[i].clone()).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let basis = algebra::rational_nullspace_basis(mat, idx.len())?;
    let [v] = basis.as_slice() else {
        return None;
    };
    Some(v.clone())
}
fn norm(c: &mut [Q], bits: u64) -> bool {
    let Some(d) = c.iter().find(|x| !x.is_zero()).map(Signed::abs) else {
        return false;
    };
    for x in c {
        *x /= &d;
        if x.numer().bits().max(x.denom().bits()) > bits {
            return false;
        }
    }
    true
}

fn directional_deriv(p: &Poly, x: &Point, axes: &[&&str]) -> Option<Q> {
    let mut value = Q::zero();
    for (m, c) in p.terms() {
        for (j, axis) in axes[..2].iter().enumerate() {
            let degree = m.powers().get(**axis).copied().unwrap_or(0);
            let k = if j == 0 { 1 } else { -1 };
            value += c * m.eval_rational(x)? * q(k * i64::from(degree), 1) / &x[**axis];
        }
    }
    Some(value)
}

// Differentiate only along feasible directions inside the active face.
// Uses the quotient rule for rational terms so non-polynomial bases also get tangents.
fn tangent(b: &[E], x: &Point) -> Option<Vec<Q>> {
    let axes = V
        .iter()
        .filter(|v| x[**v].is_positive())
        .collect::<Vec<_>>();
    if axes.len() < 2 {
        return None;
    }
    b.iter()
        .map(|e| {
            let (num, den) = Poly::rational_from_expr(e, Default::default()).ok()?;
            let d_num = directional_deriv(&num, x, &axes)?;
            if den == Poly::one() {
                return Some(d_num);
            }
            let n_val = num.eval_rational(x)?;
            let d_val = den.eval_rational(x)?;
            if d_val.is_zero() {
                return None;
            }
            let d_den = directional_deriv(&den, x, &axes)?;
            Some((&d_val * &d_num - &n_val * &d_den) / (&d_val * &d_val))
        })
        .collect()
}

fn local(e: &E, x: &Point) -> Result<Point> {
    let mut p = x.clone();
    let mut best = e.eval_rational(&p)?;
    for d in [4, 8, 16, 32, 64] {
        for a in V {
            for b in V {
                if a == b || p[a] < q(1, d) {
                    continue;
                }
                let mut t = p.clone();
                *t.get_mut(a).ok_or("axis")? -= q(1, d);
                *t.get_mut(b).ok_or("axis")? += q(1, d);
                let y = e.eval_rational(&t)?;
                if y < best {
                    p = t;
                    best = y;
                }
            }
        }
    }
    Ok(p)
}

fn orbit_id(x: &Point, symmetric: bool) -> Vec<Q> {
    let mut xs = V.map(|v| x[v].clone());
    if symmetric {
        xs.sort();
        return xs.to_vec();
    }
    let mut best = xs.clone();
    for _ in 0..2 {
        xs.rotate_left(1);
        best = best.min(xs.clone());
    }
    best.to_vec()
}

#[derive(Serialize)]
struct Finding {
    id: String,
    formula: String,
    level: EvidenceLevel,
    orbits: Vec<Vec<String>>,
    symmetry: String,
    cost: usize,
    proof_steps: usize,
    degree: u32,
    rational: bool,
    method: String,
    class_key: Option<String>,
    strict_center: bool,
    reason: String,
    review: Option<review::Review>,
}

pub fn search(cfg: Config, out: &Path) -> Result<()> {
    if !(2..=10).contains(&cfg.degree)
        || !(2..=4).contains(&cfg.width)
        || !(1..=128).contains(&cfg.limit)
        || !(1..=32).contains(&cfg.bits)
        || !matches!(cfg.symmetry.as_str(), "symmetric" | "cyclic" | "infer")
    {
        return Err("invalid sparse budget".into());
    }
    std::fs::create_dir(out)?;
    let b = basis(&cfg);
    let mut stats = Stats {
        basis: b.len(),
        ..Default::default()
    };
    let xs = grid(2).into_iter().chain(grid(3)).collect::<Vec<_>>();
    let rows = table(&b, &xs)?;
    let center = xs
        .iter()
        .position(|x| x.values().all(One::is_one))
        .ok_or("anchor")?;
    let tangents = xs.iter().map(|x| tangent(&b, x)).collect::<Vec<_>>();
    let mut supports: Vec<Vec<usize>> = vec![];
    for j in 1..b.len() {
        if cfg.width == 2 {
            for i in 0..j {
                supports.push(vec![i, j, 0]);
            }
        } else if cfg.width == 3 {
            for i in 1..j {
                supports.push(vec![0, i, j]);
            }
        } else {
            for i in 1..j {
                for k in (j + 1)..b.len() {
                    supports.push(vec![0, i, j, k]);
                }
            }
        }
    }
    let mut seed = cfg.seed;
    for i in (1..supports.len()).rev() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        supports.swap(i, seed as usize % (i + 1));
    }
    let mut seen = BTreeSet::new();
    let mut residuals = BTreeSet::new();
    let mut extra: Vec<(Point, Vec<Q>)> = vec![];
    let mut lib = Library::default();
    let mut findings = vec![];
    let mut reference = review::Reference::new()?;
    let mut reviews = Library::default();
    let mut index = crate::classes::Index::default();
    'outer: for idx in supports {
        let mut directions: Vec<(Vec<Q>, bool)> = vec![];
        for (i, row) in rows.iter().enumerate() {
            if cfg.anchor && i != center {
                continue;
            }
            if cfg.width == 2 {
                directions.push((
                    vec![-row[idx[1]].clone(), row[idx[0]].clone(), Q::zero()],
                    false,
                ));
                continue;
            }
            if cfg.width == 3 {
                if let Some(t) = &tangents[i] {
                    directions.push((cross(row, t, &idx), true));
                }
                for (j, other) in rows.iter().enumerate() {
                    if i < j || (cfg.anchor && i != j) {
                        directions.push((cross(row, other, &idx), false));
                    }
                }
            } else {
                for (j, other) in rows.iter().enumerate() {
                    if i >= j && !(cfg.anchor && i != j) {
                        continue;
                    }
                    if let Some(t) = &tangents[i]
                        && let Some(ray) = null_ray(&[row, other, t], &idx)
                    {
                        directions.push((ray, true));
                    }
                    for (k, third) in rows.iter().enumerate().skip(j + 1) {
                        if k != i
                            && let Some(ray) = null_ray(&[row, other, third], &idx)
                        {
                            directions.push((ray, false));
                        }
                    }
                }
            }
        }
        // Feed exact separating points into subsequent coefficient systems.
        if cfg.adaptive && cfg.feedback && cfg.width == 3 {
            for (_, v) in extra.iter().rev().take(2) {
                for (i, u) in rows.iter().enumerate() {
                    if !cfg.anchor || i == center {
                        directions.push((cross(u, v, &idx), false));
                    }
                }
            }
        }
        for (c, t) in directions {
            let neg = c.iter().map(|k| -k).collect::<Vec<_>>();
            for mut coeff in [c, neg] {
                stats.proposals += 1;
                if !norm(&mut coeff, cfg.bits)
                    || coeff.iter().filter(|v| !v.is_zero()).count() != cfg.width
                {
                    continue;
                }
                if !seen.insert((idx.clone(), coeff.clone())) {
                    stats.duplicates += 1;
                    continue;
                }
                if rows.iter().any(|r| dot(r, &idx, &coeff).is_negative()) {
                    stats.screened += 1;
                    continue;
                }
                let e = lin(&b, &idx, &coeff);
                if cfg.rational && !e.denominators().is_empty() {
                    let mut builder = proof::CertBuilder::new(Default::default());
                    builder.seed_assumptions(&problem(e.clone(), E::int(0)));
                    if e.denominators()
                        .iter()
                        .any(|d| builder.prove_pos(d).is_none())
                    {
                        continue;
                    }
                }
                let p = problem(e.clone(), E::int(0));
                let s = Source::from(Statement::from(&p));
                let (n, _) = Poly::rational_from_expr(&e, Default::default())?;
                let (_, r) =
                    algebra::divide(&n, &poly(&E::mk_sub(sum(), E::int(3)))?, Default::default())
                        .ok_or("division limit")?;
                if r.is_zero() {
                    let identity = Problem {
                        goal: Relation {
                            op: RelOp::Eq,
                            ..p.goal.clone()
                        },
                        ..p.clone()
                    };
                    if proof::prove_equality_cert(&identity, Default::default()).is_some() {
                        continue;
                    }
                }
                if let Some(key) = crate::classes::exact_key(&s)
                    && !residuals.insert(key)
                {
                    // Do not discard an alternative presentation if transport fails.
                    stats.duplicates += 1;
                }
                stats.tangent += usize::from(t);
                let mut points = xs.clone();
                let mut ce = None;
                let mut method = String::new();
                if let Some((x, _)) = extra
                    .iter()
                    .find(|(_, r)| dot(r, &idx, &coeff).is_negative())
                {
                    let cert = CounterexampleCert {
                        assignment: x.clone(),
                        precision_bits: 128,
                    };
                    p.check_counterexample(&cert)?;
                    ce = Some(Evidence::Counterexample(Box::new(cert)));
                    stats.feedback_hits += 1;
                    method = "feedback".into();
                }
                for x in &xs {
                    if ce.is_some() {
                        break;
                    }
                    if e.eval_rational(x)?.is_zero() {
                        let y = local(&e, x)?;
                        if e.eval_rational(&y)?.is_negative() {
                            let cert = CounterexampleCert {
                                assignment: y.clone(),
                                precision_bits: 128,
                            };
                            p.check_counterexample(&cert)?;
                            method = "local refutation".into();
                            ce = Some(Evidence::Counterexample(Box::new(cert)));
                            break;
                        }
                    }
                }
                let evidence = if let Some(ce) = ce {
                    ce
                } else if let Some((e, map)) = index.lookup(&lib, &s, "sparse") {
                    method = format!("transport {map}");
                    stats.transported += 1;
                    e
                } else {
                    stats.attempts += 1;
                    let (result, label) = check(&p, cfg.escalate);
                    method = label.into();
                    result
                };
                if let Evidence::Counterexample(c) = &evidence {
                    p.check_counterexample(c)?;
                    if cfg.feedback && method != "feedback" {
                        extra.push((
                            c.assignment.clone(),
                            table(&b, std::slice::from_ref(&c.assignment))?.remove(0),
                        ));
                    }
                }
                if cfg.baseline_filter && matches!(evidence, Evidence::Proof(_)) {
                    use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};
                    let base_cfg = ProverConfig {
                        timeout: 1,
                        ..Default::default()
                    };
                    if matches!(
                        BaselineStrategy.solve(&p, &base_cfg),
                        SolveOutcome::Proved(_)
                    ) {
                        stats.baseline_filtered += 1;
                        continue;
                    }
                }
                let reason = match &evidence {
                    Evidence::Unknown(msg) => msg.clone(),
                    Evidence::Counterexample(_) => "verified violation".into(),
                    _ => "replayed".into(),
                };
                let proof_steps = crate::evaluate::steps(&evidence);
                let id = record(&mut lib, &p, evidence, "sparse search")?;
                let row = lib.records.last_mut().ok_or("missing result")?;
                row.attempt.seed = cfg.seed;
                row.attempt.budget = cfg.limit;
                row.attempt.reason = reason.clone();
                row.attempt.observations.push(method.clone());
                let level = row.level;
                index.add(&lib, lib.records.len() - 1, false);
                let swap = [("a".into(), E::var("b")), ("b".into(), E::var("a"))].into();
                let symmetric = poly(&n.to_expr().substitute(&swap))? == n;
                let mut orbits = BTreeSet::new();
                match level {
                    EvidenceLevel::Proved => {
                        stats.proved += 1;
                        points.extend(grid(6));
                        for x in points {
                            if verify::verify_attainment(&p, &x)
                                && orbits.insert(orbit_id(&x, symmetric))
                            {
                                equality(&mut lib, &p, &x)?
                            }
                        }
                    }
                    EvidenceLevel::Disproved => stats.disproved += 1,
                    _ => stats.unknown += 1,
                }
                let review = if level == EvidenceLevel::Proved {
                    let rev = reference.inspect(&mut reviews, &p)?;
                    reference.add_proved(&p);
                    Some(rev)
                } else {
                    None
                };
                let strict_center =
                    level == EvidenceLevel::Proved && e.eval_rational(&xs[center])?.is_positive();
                if strict_center {
                    let mut reverse = p.clone();
                    reverse.goal.op = RelOp::Le;
                    record(
                        &mut reviews,
                        &reverse,
                        Evidence::Counterexample(Box::new(CounterexampleCert {
                            assignment: xs[center].clone(),
                            precision_bits: 128,
                        })),
                        "strict center",
                    )?;
                }
                findings.push(Finding {
                    strict_center,
                    degree: n.degree(),
                    rational: !e.denominators().is_empty(),
                    method,
                    class_key: crate::classes::exact_key(&s)
                        .and_then(|k| String::from_utf8(k).ok()),
                    review,
                    id,
                    formula: e.to_string(),
                    level,
                    orbits: orbits
                        .into_iter()
                        .map(|v| v.iter().map(ToString::to_string).collect())
                        .collect(),
                    symmetry: if symmetric { "symmetric" } else { "cyclic" }.into(),
                    cost: crate::generate::size(&e),
                    proof_steps,
                    reason,
                });
                if findings.len() >= cfg.limit {
                    break 'outer;
                }
            }
        }
    }
    reviews.export(&out.join("review.jsonl"))?;
    lib.export(&out.join("archive.jsonl"))?;
    std::fs::write(
        out.join("findings.json"),
        serde_json::to_vec_pretty(&findings)?,
    )?;
    println!("{}", serde_json::to_string(&stats)?);
    Ok(())
}

/// Screen one or more discovery archives: deduplicate proved formulas by exact class key,
/// test each unique simplex inequality against single-term (`direct`) and multi-term (`conic`)
/// L0-certified reductions over the elementary reference basis, and optionally check whether
/// the strong default `prover::BaselineStrategy` can already solve each surviving theorem.
pub fn screen_archives(
    files: &[std::path::PathBuf],
    baseline_timeout: Option<u64>,
) -> Result<serde_json::Value> {
    use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};
    use rayon::prelude::*;

    let reference = review::Reference::new()?;
    let mut total_proved = 0usize;
    let mut seen = BTreeSet::new();
    let mut unique = 0usize;
    let mut rational = 0usize;
    let mut direct_reduced = 0usize;
    let mut conic_reduced = 0usize;
    let mut kept: Vec<(String, Problem, bool, usize)> = vec![];
    for file in files {
        let lib = Library::load(file)?;
        for r in lib.records {
            if r.level != EvidenceLevel::Proved {
                continue;
            }
            let Claim::Formula(ref s) = r.source.claim else {
                continue;
            };
            let Some(p) = arithmetic(s) else { continue };
            total_proved += 1;
            let key = crate::classes::exact_key(&r.source)
                .and_then(|k| String::from_utf8(k).ok())
                .unwrap_or_else(|| r.id.clone());
            if !seen.insert(key.clone()) {
                continue;
            }
            unique += 1;
            let is_rat =
                !p.goal.lhs.denominators().is_empty() || !p.goal.rhs.denominators().is_empty();
            let steps = crate::evaluate::steps(&r.evidence);
            if is_rat {
                rational += 1;
                kept.push((r.id, p, true, steps));
                continue;
            }
            if reference.direct(&p).is_some() {
                direct_reduced += 1;
            } else if reference.conic(&p).is_some() {
                conic_reduced += 1;
            } else {
                kept.push((r.id, p, false, steps));
            }
        }
    }
    let baseline_status: Vec<Option<bool>> = if let Some(timeout) = baseline_timeout {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(32)
            .build()
            .map_err(|e| format!("thread pool: {e}"))?;
        let cfg = ProverConfig {
            timeout,
            ..Default::default()
        };
        pool.install(|| {
            kept.par_iter()
                .map(|(_, p, _, _)| {
                    let out = BaselineStrategy.solve(p, &cfg);
                    Some(matches!(out, SolveOutcome::Proved(_)))
                })
                .collect()
        })
    } else {
        vec![None; kept.len()]
    };

    let mut baseline_proved = 0usize;
    let mut beyond_baseline = 0usize;
    let mut surviving = Vec::with_capacity(kept.len());
    for ((id, p, is_rat, steps), base) in kept.into_iter().zip(baseline_status) {
        let mut obj = serde_json::json!({
            "id": id,
            "formula": p.goal.to_string(),
            "rational": is_rat,
            "proof_steps": steps,
        });
        if let Some(proved) = base {
            if proved {
                baseline_proved += 1;
            } else {
                beyond_baseline += 1;
            }
            obj["baseline_proved"] = serde_json::json!(proved);
        }
        surviving.push(obj);
    }
    let mut out = serde_json::json!({
        "total_proved": total_proved,
        "unique_classes": unique,
        "rational_unique": rational,
        "direct_reduced": direct_reduced,
        "conic_reduced": conic_reduced,
        "surviving_count": surviving.len(),
        "surviving_poly_count": surviving.iter().filter(|v| v["rational"] == false).count(),
        "surviving": surviving,
    });
    if let Some(timeout) = baseline_timeout {
        out["baseline_timeout"] = serde_json::json!(timeout);
        out["baseline_proved"] = serde_json::json!(baseline_proved);
        out["beyond_baseline"] = serde_json::json!(beyond_baseline);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn split_transport_and_wrong_endpoint() -> Result<()> {
        let f = expr::parse("a^3+b^3+c^3-3")?;
        let p = problem(f.clone(), E::int(0));
        let c = order::prove(&p).ok_or("ordered proof")?;
        let mut lib = Library::default();
        record(&mut lib, &p, Evidence::Proof(c.into()), "test")?;
        let mut index = crate::classes::Index::default();
        index.add(&lib, 0, true);
        let target = problem(E::mk_mul(E::int(2), f.clone()), E::int(0));
        let src = Source::from(Statement::from(&target));
        let (e, _) = index
            .lookup(&lib, &src, "test")
            .ok_or("missing split transport")?;
        assert_eq!(e.replay(&src)?, EvidenceLevel::Proved);
        let wrong = problem(f, E::int(1));
        assert!(e.replay(&Statement::from(&wrong).into()).is_err());
        assert!(order::prove(&wrong).is_none());
        Ok(())
    }
    #[test]
    fn asymmetric_points_and_direction_limits() {
        let x = V
            .map(String::from)
            .into_iter()
            .zip([0, 1, 2].map(|k| q(k, 1)))
            .collect();
        let y = V
            .map(String::from)
            .into_iter()
            .zip([0, 2, 1].map(|k| q(k, 1)))
            .collect();
        assert_ne!(orbit_id(&x, false), orbit_id(&y, false));
        assert_eq!(orbit_id(&x, true), orbit_id(&y, true));
        assert!(!norm(&mut [q(0, 1), q(0, 1), q(0, 1)], 8));
        assert!(!norm(&mut [q(1, 1), q(256, 1), q(1, 1)], 8));
    }
}
