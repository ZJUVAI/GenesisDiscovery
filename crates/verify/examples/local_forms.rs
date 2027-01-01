//! Expand a weighted quadratic into a regular L0 certificate.
//! Check a second, finite obstruction by counting equal endpoint signs.
use expr::{Poly, PolyLimits, parse, parse_relation};
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::Deserialize;
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
use verify::{Homogenization, L0Rule as Rule, Problem, ProofCert, verify_proof};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    n: usize,
    edges: Vec<(usize, usize)>,
    weight: [u32; 2],
    forms: Vec<(usize, Vec<i8>, u32, u32)>,
    dual: Option<Vec<u32>>,
    #[serde(default)]
    unlimited: bool,
    #[serde(default)]
    vectors: Vec<(String, Vec<String>)>,
    #[serde(default)]
    flex: Vec<(usize, String, Vec<String>)>,
}
fn push(steps: &mut Vec<Rule>, rule: Rule) -> usize {
    steps.push(rule);
    steps.len() - 1
}
fn check(t: Input) -> Option<(usize, bool)> {
    let n = t.n;
    if !(3..=25).contains(&n)
        || t.weight.contains(&0)
        || t.forms.len() > 512
        || t.edges.is_empty()
        || t.edges.len() > 300
    {
        return None;
    }
    let mut edges = BTreeSet::new();
    for &(i, j) in &t.edges {
        if i >= j || j >= n || !edges.insert((i, j)) {
            return None;
        }
    }
    let edge = |i: usize, j: usize| edges.contains(&(i.min(j), i.max(j)));
    let w = Q::new(t.weight[0].into(), t.weight[1].into());
    let vars: Vec<_> = (0..n).map(|i| format!("x{i}")).collect();
    let products = t
        .edges
        .iter()
        .map(|(i, j)| format!("x{i}*x{j}"))
        .collect::<Vec<_>>()
        .join("+");
    let target = format!("({})^2-4*({products})", vars.join("+"));
    let scale = parse(&format!("({w})*x0+{}", vars[1..].join("+"))).ok()?;
    let problem = Problem {
        variables: vars.clone(),
        assumptions: vars
            .iter()
            .map(|v| parse_relation(&format!("{v}>=0")))
            .collect::<Result<_, _>>()
            .ok()?,
        goal: parse_relation(&format!("{target}>=0")).ok()?,
    };
    let lim = PolyLimits::default();
    let goal = parse(&target).ok()?;
    let mut rem = Poly::from_expr(&goal, lim)
        .ok()?
        .mul(&Poly::from_expr(&scale, lim).ok()?, lim)
        .ok()?;
    let mut steps: Vec<_> = (0..n).map(Rule::Assume).collect();
    // At weight one, separate the constant part and the slope in t.
    let mut slope = if t.unlimited {
        if !w.is_one() || t.dual.is_some() {
            return None;
        }
        Some(
            Poly::from_expr(&goal, lim)
                .ok()?
                .mul(&Poly::var("x0"), lim)
                .ok()?,
        )
    } else {
        None
    };
    let mut sums = vec![Q::zero(); n];
    let mut terms = vec![];
    for (i, row, p, q) in t.forms {
        if i >= n
            || row.len() != n
            || p == 0
            || q == 0
            || row[i] != 1
            || row.iter().any(|s| !matches!(s, -1 | 1))
        {
            return None;
        }
        let c = Q::new(p.into(), q.into());
        sums[i] += &c;
        let f = parse(
            &row.iter()
                .enumerate()
                .map(|(j, s)| format!("{s}*x{j}"))
                .collect::<Vec<_>>()
                .join("+"),
        )
        .ok()?;
        let term = Poly::from_expr(&f, lim)
            .ok()?
            .pow(2, lim)
            .ok()?
            .mul(&Poly::var(&vars[i]), lim)
            .ok()?
            .scale(&c);
        rem = rem.sub(&term, lim).ok()?;
        if i == 0
            && let Some(p) = &mut slope
        {
            *p = p.sub(&term, lim).ok()?
        }
        let sq = push(&mut steps, Rule::SquareNonNeg(f));
        let h = push(&mut steps, Rule::MulNonNeg(i, sq));
        let v = push(&mut steps, Rule::ConstPos(c));
        terms.push(push(&mut steps, Rule::MulNonNeg(v, h)));
    }
    let flex = !t.flex.is_empty();
    if flex || !t.vectors.is_empty() {
        if flex
            && (!t.vectors.is_empty() || t.flex.len() > n * n || sums.iter().any(|x| !x.is_zero()))
        {
            return None;
        }
        if t.vectors.len() > n || t.unlimited || t.dual.is_some() || !sums[0].is_zero() {
            return None;
        }
        let read = |s: &str| {
            if s.len() > 96 {
                None
            } else {
                s.parse::<Q>().ok()
            }
        };
        let mut diagonal = vec![Q::zero(); n];
        for (i, weight, coords) in t
            .flex
            .into_iter()
            .chain(t.vectors.into_iter().map(|(c, v)| (0, c, v)))
        {
            if i >= n {
                return None;
            }
            let c = read(&weight)?;
            if !c.is_positive() || coords.len() != n {
                return None;
            }
            let mut f = Poly::zero();
            for (j, s) in coords.iter().enumerate() {
                let a = read(s)?;
                if flex {
                    if i == j {
                        sums[i] += &c * &a * &a
                    }
                } else {
                    diagonal[j] += &c * &a * &a;
                }
                f = f.add(&Poly::var(&vars[j]).scale(&a), lim).ok()?;
            }
            let term = f
                .pow(2, lim)
                .ok()?
                .mul(&Poly::var(&vars[i]), lim)
                .ok()?
                .scale(&c);
            rem = rem.sub(&term, lim).ok()?;
            let sq = push(&mut steps, Rule::SquareNonNeg(f.to_expr()));
            let h = push(&mut steps, Rule::MulNonNeg(i, sq));
            let v = push(&mut steps, Rule::ConstPos(c));
            terms.push(push(&mut steps, Rule::MulNonNeg(v, h)));
        }
        if !flex && diagonal.iter().any(|v| v != &w) {
            return None;
        }
        if !flex {
            sums[0] = w.clone();
        }
    }
    if sums[0] != w || sums[1..].iter().any(|x| !x.is_one()) {
        return None;
    }
    if let Some(p) = slope {
        let intercept = rem.sub(&p, lim).ok()?;
        if p.terms()
            .values()
            .chain(intercept.terms().values())
            .any(Q::is_negative)
        {
            return None;
        }
    }
    for (m, c) in rem.terms() {
        if !c.is_positive() {
            return None;
        }
        let mut h = push(&mut steps, Rule::ConstPos(c.clone()));
        for (name, e) in m.powers() {
            let i = vars.iter().position(|v| v == name)?;
            for _ in 0..*e {
                h = push(&mut steps, Rule::MulNonNeg(h, i))
            }
        }
        terms.push(h)
    }
    while terms.len() > 1 {
        terms = terms
            .chunks(2)
            .map(|pair| {
                if pair.len() == 1 {
                    pair[0]
                } else {
                    push(&mut steps, Rule::AddNonNeg(pair[0], pair[1]))
                }
            })
            .collect();
    }
    let unit = push(&mut steps, Rule::HomogUnit);
    let conclusion = push(
        &mut steps,
        Rule::PolyIdentity {
            target: goal.clone(),
            base: Some(*terms.first()?),
            ideal_terms: vec![(expr::Expr::mk_neg(goal), unit)],
        },
    );
    let cert = ProofCert {
        steps,
        conclusion,
        homogenization: Some(Homogenization {
            scale_sum: scale,
            pos_sum_step: None,
            check_origin: true,
        }),
        case_split: None,
        radical_lifts: vec![],
        denom_guards: vec![],
    };
    verify_proof(&problem, &cert, lim).ok()?;
    let Some(dual) = t.dual else {
        return Some((cert.step_count(), t.unlimited));
    };
    if dual.len() != t.edges.len() {
        return None;
    }
    let mut active = vec![];
    let mut total = 0u64;
    let mut free = BTreeSet::new();
    let forced = |i| (0..n).any(|j| edge(0, j) && edge(j, i));
    for (&(i, j), c) in t.edges.iter().zip(dual) {
        if c == 0 {
            continue;
        }
        for v in [i, j] {
            if v == 0 || edge(0, v) {
                return None;
            }
            if !forced(v) {
                free.insert(v);
            }
        }
        total += u64::from(c);
        active.push((i, j, u64::from(c)));
    }
    if total == 0 || free.len() > 16 {
        return None;
    }
    let mut signs = vec![false; n];
    let mut least = total;
    for key in 0..1usize << free.len() {
        for (r, &v) in free.iter().enumerate() {
            signs[v] = key >> r & 1 == 1
        }
        let same = active
            .iter()
            .filter(|&&(i, j, _)| signs[i] == signs[j])
            .map(|x| x.2)
            .sum();
        least = least.min(same);
    }
    if least == 0 || w * Q::from_integer(least.into()) != Q::from_integer((2 * total).into()) {
        return None;
    }
    Some((cert.step_count(), true))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        )
    }
    Ok(())
}
