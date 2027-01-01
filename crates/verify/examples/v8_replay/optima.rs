//! Reconstruct both obligations from the external task and the proposed value.
//! The same value must work for every positive p and q.
use expr::{
    Expr as E, RelOp as R,
    logic::{Formula as F, Sort, Statement},
    parse,
};
use serde::Deserialize;
use verify::logic::Certificate;

#[derive(Deserialize)]
pub enum Objective {
    Minimum([[i32; 3]; 3]),
    Sphere([u8; 2]),
}
#[derive(Deserialize)]
pub struct Answer(E, [Certificate; 2]);
fn positive(x: E) -> F {
    F::atom(x, R::Gt, E::int(0))
}
fn square(x: E) -> E {
    E::mk_pow(x, E::int(2))
}
fn norm(xs: Vec<E>) -> E {
    xs.into_iter().map(square).fold(E::int(0), E::mk_add)
}
impl Answer {
    pub fn check(&self, task: &Objective) -> Option<()> {
        let Self(value, [global, local]) = self;
        if value
            .free_vars()
            .iter()
            .any(|v| !matches!(v.as_str(), "p" | "q"))
        {
            return None;
        }
        let mut s = Statement {
            variables: vec![("p".into(), Sort::Real), ("q".into(), Sort::Real)],
            assumptions: vec![positive(E::var("p")), positive(E::var("q"))],
            goal: F::True,
        };
        let mut bound = s.clone();
        match task {
            Objective::Minimum(form) => {
                let objective = |x: E| {
                    let [a, b, c] = form.map(|[k, l, m]| {
                        E::mk_add(
                            E::mk_add(E::int(k.into()), E::mk_mul(E::int(l.into()), E::var("p"))),
                            E::mk_mul(E::int(m.into()), E::var("q")),
                        )
                    });
                    E::mk_add(E::mk_mul(E::mk_add(E::mk_mul(a, x.clone()), b), x), c)
                };
                bound.variables.insert(0, ("x".into(), Sort::Real));
                bound.goal = F::atom(objective(E::var("x")), R::Ge, value.clone());
                s.goal = F::Exists(
                    Sort::Real,
                    Box::new(F::atom(objective(E::var("#0")), R::Eq, value.clone())),
                );
            }
            Objective::Sphere([n, m]) => {
                let n = usize::from(*n);
                if !(2..=5).contains(&n) || *m == 0 {
                    return None;
                }
                let names = (0..n).map(|i| format!("x{i}")).collect::<Vec<_>>();
                for name in &names {
                    bound.variables.push((name.clone(), Sort::Real));
                    bound.assumptions.push(positive(E::var(name)));
                }
                let mass = E::int(i64::from(*m));
                bound.assumptions.push(F::atom(
                    norm(names.iter().map(E::var).collect()),
                    R::Eq,
                    mass.clone(),
                ));
                let sum = names
                    .iter()
                    .map(|x| parse(&format!("1/(p+q*{x}^2)")).ok())
                    .collect::<Option<Vec<_>>>()?
                    .into_iter()
                    .reduce(E::mk_add)?;
                bound.goal = F::atom(sum.clone(), R::Lt, value.clone());
                let vars = (0..n)
                    .rev()
                    .map(|i| E::var(format!("#{i}")))
                    .collect::<Vec<_>>();
                let mut terms = vars.iter().cloned().map(positive).collect::<Vec<_>>();
                terms.push(F::atom(norm(vars.clone()), R::Eq, mass));
                let inner = sum.substitute(&names.into_iter().zip(vars).collect());
                terms.push(F::atom(
                    E::mk_add(inner, E::var(format!("#{n}"))),
                    R::Gt,
                    value.clone(),
                ));
                let mut exists = F::conjunction(terms);
                for _ in 0..n {
                    exists = F::Exists(Sort::Real, Box::new(exists));
                }
                s.goal = F::Forall(Sort::Real, Box::new(positive(E::var("#0")).implies(exists)));
            }
        }
        global.check(&bound)?;
        local.check(&s)
    }
}
