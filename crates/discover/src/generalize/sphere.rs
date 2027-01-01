//! A proof producer for separable reciprocal objectives on a positive sphere.
//! It consumes an inferred endpoint. Every algebraic identity is checked by L0.
use super::publish;
use crate::{Result, knowledge::Library};
use expr::{
    Expr as E, Poly, RelOp as R,
    logic::{Formula as F, Sort, Statement},
    parse,
};
use proof::ir::Builder;
use verify::{
    L0Rule as L, Problem,
    logic::{Certificate, Goal, Rule},
};

fn positive(x: E) -> F {
    F::atom(x, R::Gt, E::int(0))
}
fn exists(body: F) -> F {
    F::Exists(Sort::Real, Box::new(body))
}
fn sum(xs: impl Iterator<Item = E>) -> E {
    xs.fold(E::int(0), E::mk_add)
}
fn square(x: E) -> E {
    E::mk_pow(x, E::int(2))
}
fn root(x: E) -> E {
    E::Call("sqrt".into(), vec![x])
}
fn names(n: usize) -> Vec<String> {
    (0..n).map(|i| format!("x{i}")).collect()
}

struct Sphere {
    n: usize,
    mass: i64,
    cut: F,
    small: E,
    remaining: E,
}
impl Sphere {
    fn new(n: usize, mass: i64) -> Result<Self> {
        if !(2..=5).contains(&n) || !(1..=1_000_000).contains(&mass) {
            return Err("unsupported dimension or mass".into());
        }
        let k = n - 1;
        // Pick a positive squared coordinate small enough for both constraints.
        let small = parse(&format!("{mass}*eps*p^2/({n}*({mass}*q+eps*p^2))"))?;
        let remaining = parse(&format!("{mass}-{k}*z"))?;
        let z = E::var("#0");
        let cut = exists(F::conjunction(vec![
            positive(z.clone()),
            positive(remaining.substitute(&[("z".into(), z.clone())].into())),
            positive(parse(&format!("eps*p^2-{k}*q*z"))?.substitute(&[("z".into(), z)].into())),
        ]));
        Ok(Self {
            n,
            mass,
            cut,
            small,
            remaining,
        })
    }

    fn rule(&self, g: &Goal) -> Result<Rule> {
        let facts = g.context.facts();
        let k = self.n - 1;
        let action = match &g.target {
            F::Forall(..) => Rule::Fresh("eps".into()),
            F::Implies(..) => Rule::Intro,
            F::And(..) => Rule::Pair,
            F::Exists(..) if g.target == self.cut => Rule::Witness(self.small.clone()),
            F::Exists(..) if g.context.lookup("z").is_none() => {
                if let Some(i) = facts.iter().position(|x| **x == self.cut) {
                    Rule::Unpack(i, "z".into())
                } else {
                    Rule::Cut(self.cut.clone())
                }
            }
            F::Exists(_, inner) => {
                let unexpanded = facts.iter().position(|f| match f {
                    F::And(a, b) => !facts.contains(&a.as_ref()) || !facts.contains(&b.as_ref()),
                    _ => false,
                });
                if let Some(i) = unexpanded {
                    Rule::Split(i)
                } else {
                    Rule::Witness(root(if matches!(**inner, F::Exists(..)) {
                        E::var("z")
                    } else {
                        self.remaining.clone()
                    }))
                }
            }
            F::Atom(r) => {
                let p = g.arithmetic().ok_or("arithmetic projection")?;
                let base = if r.op == R::Lt {
                    Some(self.global_positive_sum()?)
                } else if r.op == R::Gt && r.lhs.has_radicals() && !r.rhs.free_vars().is_empty() {
                    // D=p+q*z, B=p+q*S, E=p+q*(S-k*z). After clearing
                    // denominators the gap is a sum of two positive products.
                    let m = self.mass;
                    let d = "(p+q*z)";
                    // The lifted equal coordinates share one denominator D.
                    Some(parse(&format!(
                        "((eps*p^2-{k}*q*z)+eps*p*q*z)*(p+q*{m})*(p+q*({m}-{k}*z))+{k}*q*z*p*{d}"
                    ))?)
                } else {
                    None
                };
                Rule::L0(Box::new(leaf(&p, base)?))
            }
            _ => return Err("unsupported logical obligation".into()),
        };
        Ok(action)
    }
    // Each summand contains two distinct positive squared coordinates.
    fn global_positive_sum(&self) -> Result<E> {
        let t = names(self.n)
            .into_iter()
            .map(|v| square(E::var(v)))
            .collect::<Vec<_>>();
        let mut terms = vec![];
        for (i, x) in t.iter().enumerate() {
            let rest = t
                .iter()
                .enumerate()
                .filter(|(j, _)| i != *j)
                .map(|(_, v)| v.clone())
                .collect::<Vec<_>>();
            let others = rest
                .iter()
                .cloned()
                .reduce(E::mk_add)
                .ok_or("empty complement")?;
            let term = E::mk_mul(square(E::var("q")), E::mk_mul(x.clone(), others));
            terms.push(rest.into_iter().fold(term, |a, v| {
                E::mk_mul(a, E::mk_add(E::var("p"), E::mk_mul(E::var("q"), v)))
            }));
        }
        terms
            .into_iter()
            .reduce(E::mk_add)
            .ok_or_else(|| "empty sum".into())
    }
    fn prove(&self, s: &Statement) -> Result<Certificate> {
        fn visit(d: &Sphere, b: &mut Builder, g: Goal, depth: u8) -> Result<usize> {
            if let Some(i) = b.lookup(&g) {
                return Ok(i);
            }
            if depth > 64 {
                return Err("logical depth".into());
            }
            let rule = d.rule(&g)?;
            let sub = g
                .expand(&rule)
                .ok_or_else(|| format!("rejected rule for {:?}", g.target))?;
            let ids = sub
                .into_iter()
                .map(|child| visit(d, b, child, depth + 1))
                .collect::<Result<_>>()?;
            Ok(b.add(g, rule, ids).ok_or("invalid composition")?)
        }
        let mut b = Builder::default();
        visit(self, &mut b, Goal::new(s).ok_or("invalid statement")?, 0)?;
        Ok(b.compile(s).ok_or("compilation")?)
    }
}

/// Reduce a proposed positive decomposition modulo the exact equations in
/// scope. No numerical recovery or matrix assumption is used.
fn leaf(p: &Problem, base: Option<E>) -> Result<verify::ProofCert> {
    let lim = Default::default();
    let (mut b, l, r) =
        proof::lift_roots(p, lim, false).ok_or_else(|| format!("root lift: {}", p.goal))?;
    if !b.guard_all_denominators(&l) || !b.guard_all_denominators(&r) {
        return Err(format!("denominator: {}", p.goal).into());
    }
    let (n, d) = Poly::rational_from_expr(&l, lim)?;
    let (v, w) = Poly::rational_from_expr(&r, lim)?;
    let mut diff = n.mul(&w, lim)?.sub(&v.mul(&d, lim)?, lim)?;
    if matches!(p.goal.op, R::Le | R::Lt) {
        diff = diff.neg()
    }
    let target = diff.to_expr();
    let sign = if let Some(base) = base {
        let i = b
            .prove_pos(&base)
            .ok_or_else(|| format!("positive product: {base}"))?;
        diff = diff.sub(&Poly::from_expr(&base, lim)?, lim)?;
        Some(i)
    } else if p.goal.op == R::Eq {
        None
    } else {
        let i = b
            .prove_pos(&target)
            .ok_or_else(|| format!("positive residual: {target}"))?;
        diff = Poly::zero();
        Some(i)
    };
    let mut terms = vec![];
    for (eq, i) in &b.eq_steps {
        if diff.is_zero() {
            break;
        }
        let (q, rem) = algebra::divide(&diff, eq, lim).ok_or("division limit")?;
        terms.push((q.to_expr(), *i));
        diff = rem;
    }
    if !diff.is_zero() {
        return Err(format!("nonzero remainder: {}", diff.to_expr()).into());
    }
    let mut end = b.push_step(L::PolyIdentity {
        target,
        base: sign,
        ideal_terms: terms,
    });
    if p.goal.op == R::Ne {
        end = b.push_step(L::InvertPos(end))
    }
    let c = b.finish(end);
    p.check_proof(&c, lim)
        .map_err(|e| format!("{}: {e}", p.goal))?;
    Ok(c)
}

pub fn prove(n: usize, mass: i64, objective: &E, endpoint: &E) -> Result<Library> {
    let domain = Sphere::new(n, mass)?;
    let mut lib = Library::default();
    let mut s = Statement {
        variables: vec![("p".into(), Sort::Real), ("q".into(), Sort::Real)],
        assumptions: vec![positive(E::var("p")), positive(E::var("q"))],
        goal: F::True,
    };
    let variables = names(n);
    let mut global = s.clone();
    for x in &variables {
        global.variables.push((x.clone(), Sort::Real));
        global.assumptions.push(positive(E::var(x)))
    }
    global.assumptions.push(F::atom(
        sum(variables.iter().map(|x| square(E::var(x)))),
        R::Eq,
        E::int(mass),
    ));
    global.goal = F::atom(objective.clone(), R::Lt, endpoint.clone());
    let cert = domain.prove(&global)?;
    publish(&mut lib, global, cert, "strict global bound")?;
    let coords = (0..n)
        .map(|i| E::var(format!("#{}", n - 1 - i)))
        .collect::<Vec<_>>();
    let mut local = coords.iter().cloned().map(positive).collect::<Vec<_>>();
    local.push(F::atom(
        sum(coords.iter().cloned().map(square)),
        R::Eq,
        E::int(mass),
    ));
    let map = variables.into_iter().zip(coords).collect();
    local.push(F::atom(
        E::mk_add(objective.substitute(&map), E::var(format!("#{n}"))),
        R::Gt,
        endpoint.clone(),
    ));
    let mut f = F::conjunction(local);
    for _ in 0..n {
        f = exists(f)
    }
    s.goal = F::Forall(Sort::Real, Box::new(positive(E::var("#0")).implies(f)));
    let c = domain.prove(&s)?;
    publish(&mut lib, s, c, "arbitrary approximation")?;
    Ok(lib)
}

pub fn experiment(input: &Library) -> Result<(Library, E)> {
    let (samples, template) = super::sphere_samples(input)?;
    let fit = infer(samples, 4, 4)?;
    let m = ["a", "b", "c", "d"]
        .into_iter()
        .map(String::from)
        .zip(names(4).into_iter().map(E::var))
        .collect();
    Ok((prove(4, 4, &template.substitute(&m), &fit)?, fit))
}

/// Collect boundary probes for a fixed dimension. Each observation is a hint
/// until the inferred law has both a global and a local proof.
pub fn probe(n: usize, mass: i64) -> Result<(Library, E)> {
    Sphere::new(n, mass)?;
    let xs = names(n);
    let objective = xs
        .iter()
        .map(|x| parse(&format!("1/(p+q*{x}^2)")))
        .collect::<std::result::Result<Vec<_>, _>>()?
        .into_iter()
        .reduce(E::mk_add)
        .ok_or("empty objective")?;
    let law = infer(vec![], n, mass)?;
    Ok((prove(n, mass, &objective, &law)?, law))
}

fn infer(mut samples: Vec<super::Sample>, n: usize, mass: i64) -> Result<E> {
    // The probe schedule is fixed before evaluation. Stop at the first unique fit.
    if let Ok(law) = super::fit(&samples, 1, 2, true) {
        return Ok(law);
    }
    for (p, q) in [(1, 1), (2, 1), (1, 3), (3, 2), (4, 1), (2, 5)] {
        let mut y = num_rational::BigRational::from_integer(0.into());
        for i in 0..n {
            let squared = if i + 1 == n { mass } else { 0 };
            y += num_rational::BigRational::new(1.into(), (p + q * squared).into());
        }
        let args = [("p".into(), p), ("q".into(), q)].into();
        if !samples.iter().any(|(v, _)| v == &args) {
            samples.push((args, y));
            if let Ok(law) = super::fit(&samples, 1, 2, true) {
                return Ok(law);
            }
        }
    }
    super::fit(&samples, 1, 2, true)
}
