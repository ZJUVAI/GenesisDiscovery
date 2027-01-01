//! Compare independently enumerated polynomial expressions on symmetric domains.
//! Equality at the all-ones point fixes the relative scale. Grid tests only
//! remove proposals. Every surviving conjecture still needs a proof.
use crate::{Result, engine::Job, evidence::Point};
use expr::{Expr as E, Poly, RelOp, Relation, logic::Statement};
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use verify::Problem;

#[derive(Clone, Copy, Deserialize)]
pub enum Domain {
    Real,
    Nonnegative,
    Simplex,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Space {
    pub variables: Vec<String>,
    pub domain: Domain,
    pub degree: u32,
    pub width: usize,
    pub products: bool,
    pub limit: usize,
}

#[derive(Serialize, Default)]
pub struct Stats {
    sides: usize,
    left_classes: usize,
    index_us: u128,
    covered: usize,
    ties: usize,
    comparisons: usize,
    screened: usize,
    duplicates: usize,
    inactive: usize,
    proposed: usize,
}
fn product(a: &E, b: &E) -> E {
    if a == b {
        E::mk_pow(a.clone(), E::int(2))
    } else {
        E::mk_mul(a.clone(), b.clone())
    }
}
fn sums(pool: &[E], width: usize, start: usize, prefix: Option<&E>, out: &mut Vec<E>) {
    if width == 0 {
        return;
    }
    for (i, x) in pool.iter().enumerate().skip(start) {
        let t = prefix.map_or_else(|| x.clone(), |p| E::mk_add(p.clone(), x.clone()));
        sums(pool, width - 1, i + 1, Some(&t), out);
        out.push(t);
    }
}

pub(crate) fn permutations(names: &[String]) -> Vec<BTreeMap<String, E>> {
    fn visit(names: &[String], a: &mut [String], i: usize, out: &mut Vec<BTreeMap<String, E>>) {
        if i == a.len() {
            out.push(names.iter().cloned().zip(a.iter().map(E::var)).collect());
        }
        for j in i..a.len() {
            a.swap(i, j);
            visit(names, a, i + 1, out);
            a.swap(i, j);
        }
    }
    let mut out = vec![];
    visit(names, &mut names.to_vec(), 0, &mut out);
    out
}

fn poly(e: &E) -> Result<Poly> {
    Ok(Poly::from_expr(e, Default::default())?)
}

/// Only use this key inside a fixed permutation-invariant domain.
/// The scale divisor is strictly positive, so the orientation is preserved.
fn key(gap: &Poly, maps: &[BTreeMap<String, E>]) -> Result<Poly> {
    let mut best = None;
    let expr = gap.to_expr();
    for m in maps {
        let p = poly(&expr.substitute(m))?;
        let q = p.terms().values().next().ok_or("identity")?;
        let scale = if q < &Q::zero() {
            -q.recip()
        } else {
            q.recip()
        };
        let p = p.scale(&scale);
        if best.as_ref().is_none_or(|x| &p < x) {
            best = Some(p)
        }
    }
    best.ok_or("empty orbit".into())
}
fn scaled(e: &E, k: i64) -> E {
    if k == 1 {
        e.clone()
    } else {
        E::mk_mul(E::int(k), e.clone())
    }
}

/// Record the group action on the actual grammar, not just on expanded
/// polynomials. A product of two sums is an unordered pair of factors.
fn actions(
    terms: &[E],
    maps: &[BTreeMap<String, E>],
    products: bool,
    constant: bool,
) -> Result<Vec<Vec<usize>>> {
    let table = terms
        .iter()
        .enumerate()
        .map(|(i, e)| Ok((poly(e)?, i)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    if table.len() != terms.len() {
        return Err("nonunique monomial sum".into());
    }
    maps.iter()
        .map(|m| {
            let action = terms
                .iter()
                .map(|e| {
                    table
                        .get(&poly(&e.substitute(m))?)
                        .copied()
                        .ok_or("grammar not invariant".into())
                })
                .collect::<Result<Vec<_>>>()?;
            let mut row = vec![];
            let offset = usize::from(constant);
            if constant {
                row.push(0)
            }
            for (i, &x) in action.iter().enumerate() {
                if products {
                    for &y in &action[i..] {
                        let (a, b) = (x.min(y), x.max(y));
                        // Upper triangular index, including the diagonal.
                        row.push(offset + a * terms.len() - a * (a + 1) / 2 + b);
                    }
                } else {
                    row.push(offset + x)
                }
            }
            Ok(row)
        })
        .collect()
}

#[derive(Clone, Copy, Default, Deserialize, PartialEq, Eq)]
pub enum Mode {
    #[default]
    Legacy,
    Raw,
    Orbit,
    Full,
}

impl Space {
    fn assumptions(&self) -> Vec<Relation> {
        let mut out = vec![];
        if !matches!(self.domain, Domain::Real) {
            for name in &self.variables {
                out.push(Relation {
                    lhs: E::var(name),
                    op: RelOp::Ge,
                    rhs: E::int(0),
                })
            }
        }
        if matches!(self.domain, Domain::Simplex) {
            out.push(Relation {
                lhs: self
                    .variables
                    .iter()
                    .map(E::var)
                    .reduce(E::mk_add)
                    .unwrap_or(E::int(0)),
                op: RelOp::Eq,
                rhs: E::int(self.variables.len() as i64),
            })
        }
        out
    }
    fn grid(&self) -> Vec<Point> {
        let mut grid = vec![];
        let n = self.variables.len();
        let lo = if matches!(self.domain, Domain::Real) {
            -1
        } else {
            0
        };
        let hi = if matches!(self.domain, Domain::Simplex) {
            n as i64
        } else {
            2
        };
        let base = hi - lo + 1;
        for mut k in 0..base.pow(n as u32) {
            let mut sum = 0;
            let point = self
                .variables
                .iter()
                .map(|v| {
                    let x = lo + k % base;
                    k /= base;
                    sum += x;
                    (v.clone(), Q::from_integer(x.into()))
                })
                .collect();
            if !matches!(self.domain, Domain::Simplex) || sum == n as i64 {
                grid.push(point)
            }
        }
        grid
    }
    pub fn generate(&self) -> Result<(Vec<Job>, Stats)> {
        self.search(Mode::Legacy)
    }
    pub fn search(&self, mode: Mode) -> Result<(Vec<Job>, Stats)> {
        let n = self.variables.len();
        if !(2..=4).contains(&n)
            || self.variables.iter().collect::<BTreeSet<_>>().len() != n
            || !(1..=2).contains(&self.degree)
            || !(1..=3).contains(&self.width)
            || (self.products && self.width > 2)
            || !(1..=512).contains(&self.limit)
        {
            return Err("invalid enumeration budget".into());
        }
        let vars = self.variables.iter().map(E::var).collect::<Vec<_>>();
        let mut pool = vec![];
        if self.degree == 1 {
            pool = vars.clone()
        } else {
            for (i, x) in vars.iter().enumerate() {
                for y in &vars[i..] {
                    pool.push(product(x, y))
                }
            }
        }
        let mut sides = vec![];
        sums(&pool, self.width, 0, None, &mut sides);
        sides.sort_by_key(crate::generate::size);
        let terms = sides.clone();
        if self.products {
            sides.clear();
            for (i, x) in terms.iter().enumerate() {
                for y in &terms[i..] {
                    sides.push(product(x, y))
                }
            }
        }
        if matches!(self.domain, Domain::Simplex) {
            sides.insert(0, E::int(1))
        }
        let mut stats = Stats {
            sides: sides.len(),
            ..Default::default()
        };
        let grid = self.grid();
        let one: Point = self
            .variables
            .iter()
            .map(|v| (v.clone(), Q::one()))
            .collect();
        let mut values = vec![];
        let mut weights = vec![];
        // All grid values fit in i64 by the bounds on degree, width and coordinates.
        for side in &terms {
            let p = poly(side)?;
            let at = |point: &Point| -> Result<i64> {
                let y = p.eval_rational(point).ok_or("grid evaluation")?;
                if !y.is_integer() {
                    return Err("non-integral grid".into());
                }
                Ok(y.to_integer().try_into()?)
            };
            weights.push(at(&one)?);
            values.push(grid.iter().map(at).collect::<Result<Vec<_>>>()?);
        }
        if self.products {
            let v = std::mem::take(&mut values);
            let w = std::mem::take(&mut weights);
            for i in 0..v.len() {
                for j in i..v.len() {
                    weights.push(w[i] * w[j]);
                    values.push(v[i].iter().zip(&v[j]).map(|(x, y)| x * y).collect());
                }
            }
        }
        let constant = matches!(self.domain, Domain::Simplex);
        if constant {
            weights.insert(0, 1);
            values.insert(0, vec![1; grid.len()]);
        }
        let maps = permutations(&self.variables);
        let start = std::time::Instant::now();
        let group = if matches!(mode, Mode::Orbit | Mode::Full) {
            actions(&terms, &maps, self.products, constant)?
        } else {
            vec![(0..sides.len()).collect()]
        };
        stats.index_us = start.elapsed().as_micros();
        let mut seen = BTreeSet::new();
        let mut jobs = vec![];
        for (i, a) in sides.iter().enumerate() {
            if group.iter().any(|g| g[i] < i) {
                continue;
            }
            stats.left_classes += 1;
            let stabilizer = group.iter().filter(|g| g[i] == i).collect::<Vec<_>>();
            for (j, b) in sides.iter().enumerate() {
                if i == j || stabilizer.iter().any(|g| g[j] < j) {
                    continue;
                }
                stats.comparisons += 1;
                stats.covered += group.len() / stabilizer.iter().filter(|g| g[j] == j).count();
                let (mut x, mut y) = (weights[j], weights[i]);
                if values[i].iter().zip(&values[j]).any(|(u, v)| u * x < v * y) {
                    stats.screened += 1;
                    continue;
                }
                // Demand a feasible strict example. Grid ties are inconclusive.
                if !values[i].iter().zip(&values[j]).any(|(u, v)| u * x > v * y) {
                    stats.ties += 1;
                    if mode == Mode::Legacy {
                        stats.inactive += 1;
                        continue;
                    }
                }
                let mut gcd = x;
                let mut rem = y;
                while rem != 0 {
                    (gcd, rem) = (rem, gcd % rem)
                }
                x /= gcd;
                y /= gcd;
                let lhs = scaled(a, x);
                let rhs = scaled(b, y);
                let gap = poly(&E::mk_sub(lhs.clone(), rhs.clone()))?;
                if gap.is_zero() || gap.to_expr().free_vars().len() != n {
                    stats.inactive += 1;
                    continue;
                }
                if mode == Mode::Legacy && !seen.insert(key(&gap, &maps)?) {
                    stats.duplicates += 1;
                    continue;
                }
                // Expand surviving presentations for source-specific replay.
                for (u, v) in group.iter().map(|g| (g[i], g[j])).collect::<BTreeSet<_>>() {
                    let p = Problem {
                        variables: self.variables.clone(),
                        assumptions: self.assumptions(),
                        goal: Relation {
                            lhs: scaled(&sides[u], x),
                            op: RelOp::Ge,
                            rhs: scaled(&sides[v], y),
                        },
                    };
                    if !verify::verify_attainment(&p, &one) {
                        return Err("infeasible anchor".into());
                    }
                    let s = Statement::from(&p);
                    s.context().ok_or("invalid variables")?;
                    jobs.push(Job {
                        source: s.into(),
                        generator: "paired enumeration".into(),
                        parents: vec![],
                    });
                    stats.proposed += 1;
                }
                if jobs.len() >= self.limit {
                    return Ok((jobs, stats));
                }
            }
        }
        Ok((jobs, stats))
    }
}

/// Evaluation input. The enumerator never reads this type.
#[derive(Deserialize)]
pub struct Target {
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
    equality: Vec<i64>,
    removal: Option<(usize, Vec<i64>)>,
}

/// Compare the two sides separately. Do not use a common residual as a
/// substitute for a match to a particular displayed formula.
pub fn check_target(
    lib: &crate::knowledge::Library,
    target: Target,
) -> Result<(String, crate::knowledge::Library)> {
    use crate::evidence::{Attempt, Claim, Evidence, Record, Source, arithmetic};
    let expected = Problem {
        variables: target.variables,
        assumptions: target
            .assumptions
            .iter()
            .map(|s| expr::parse_relation(s))
            .collect::<std::result::Result<_, _>>()?,
        goal: expr::parse_relation(&target.goal)?,
    };
    let point = |values: Vec<i64>| -> Result<Point> {
        if values.len() != expected.variables.len() {
            return Err("wrong point dimension".into());
        }
        Ok(expected
            .variables
            .iter()
            .cloned()
            .zip(values.into_iter().map(|v| Q::from_integer(v.into())))
            .collect())
    };
    for row in &lib.records {
        let Claim::Formula(s) = &row.source.claim else {
            continue;
        };
        let Some(mut p) = arithmetic(s) else { continue };
        if row.level != verify::EvidenceLevel::Proved
            || !row.source.parameters.is_empty()
            || p.variables != expected.variables
            || p.assumptions != expected.assumptions
            || p.goal.op != expected.goal.op
            || poly(&p.goal.lhs)? != poly(&expected.goal.lhs)?
            || poly(&p.goal.rhs)? != poly(&expected.goal.rhs)?
        {
            continue;
        }
        row.check(&row.source)?;
        let mut evidence = crate::knowledge::Library::default();
        evidence.insert(row.clone())?;
        let attempt = Attempt {
            generator: "independent target check".into(),
            parents: vec![row.id.clone()],
            ..Default::default()
        };
        let source = Source {
            claim: Claim::Equality(Box::new(p.clone()), point(target.equality)?),
            parameters: Default::default(),
        };
        evidence.insert(Record::checked(
            source,
            Evidence::Equality,
            attempt.clone(),
        )?)?;
        if let Some((index, values)) = target.removal {
            if index >= p.assumptions.len() {
                return Err("invalid premise index".into());
            }
            p.assumptions.remove(index);
            let cert = verify::CounterexampleCert {
                assignment: point(values)?,
                precision_bits: 128,
            };
            evidence.insert(Record::checked(
                Statement::from(&p).into(),
                Evidence::Counterexample(Box::new(cert)),
                attempt,
            )?)?;
        }
        return Ok((row.id.clone(), evidence));
    }
    Err("no verified match".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn orientation_and_normalization() -> Result<()> {
        let maps = permutations(&["u".into(), "v".into()]);
        let orbit = |s: &str| key(&poly(&expr::parse(s)?)?, &maps);
        assert_eq!(orbit("3*u^2+6*v^2")?, orbit("2*u^2+v^2")?);
        assert_ne!(orbit("u^2+2*v^2")?, orbit("-u^2-2*v^2")?);
        assert!(orbit("u-u").is_err());
        Ok(())
    }

    #[test]
    fn reject_invalid_spaces_and_mutated_targets() -> Result<()> {
        let mut spec = Space {
            variables: vec!["u".into(), "u".into()],
            domain: Domain::Real,
            degree: 2,
            width: 2,
            products: false,
            limit: 16,
        };
        assert!(spec.generate().is_err());
        spec.variables[1] = "v".into();
        let (jobs, stats) = spec.generate()?;
        assert_eq!(
            stats.comparisons,
            stats.screened + stats.duplicates + stats.inactive + stats.proposed
        );
        assert!(!jobs.is_empty());
        let crate::evidence::Claim::Formula(s) = &jobs[0].source.claim else {
            return Err("missing candidate".into());
        };
        let (proof, _) =
            crate::engine::solve(s, &crate::engine::DefaultPolicy, &Default::default(), 128);
        let mut lib = crate::knowledge::Library::default();
        lib.insert(crate::evidence::Record::checked(
            jobs[0].source.clone(),
            proof,
            Default::default(),
        )?)?;
        let p = crate::evidence::arithmetic(s).ok_or("scope")?;
        let target = || Target {
            variables: p.variables.clone(),
            assumptions: vec![],
            goal: p.goal.to_string(),
            equality: vec![1, 1],
            removal: None,
        };
        check_target(&lib, target())?;
        assert!(
            check_target(
                &lib,
                Target {
                    assumptions: vec!["u>=0".into()],
                    ..target()
                }
            )
            .is_err()
        );
        assert!(
            check_target(
                &lib,
                Target {
                    equality: vec![1, 2],
                    ..target()
                }
            )
            .is_err()
        );
        assert!(
            check_target(
                &lib,
                Target {
                    goal: "u>=v".into(),
                    ..target()
                }
            )
            .is_err()
        );
        Ok(())
    }
}
