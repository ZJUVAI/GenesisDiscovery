//! Certify a trilinear bound by positive combinations of five columns.
use discover::generalize::polygon;
use expr::{Expr as E, Poly, PolyLimits};
use num_rational::BigRational as Rat;
use num_traits::Signed;
use std::io::{self, BufRead};
use verify::{L0Rule as R, Problem, ProofCert};
type V = [E; 3];
type M = [V; 3];
fn mul(a: &E, b: &E) -> E {
    E::mk_mul(a.clone(), b.clone())
}
fn plus(a: &E, b: &E) -> E {
    E::mk_add(a.clone(), b.clone())
}
fn sub(a: &E, b: &E) -> E {
    E::mk_sub(a.clone(), b.clone())
}
fn prod(v: &[E]) -> E {
    v.iter().fold(E::int(1), |p, x| mul(&p, x))
}
fn dot(x: &V, y: &V) -> E {
    (0..3).fold(E::int(0), |s, i| plus(&s, &mul(&x[i], &y[i])))
}
fn gap(l: &V, m: &M) -> E {
    let mut out = E::int(0);
    let mut det = E::int(0);
    for i in 0..3 {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let c = sub(&mul(&m[j][j], &m[k][k]), &mul(&m[k][j], &m[j][k]));
        out = plus(&out, &mul(&mul(&dot(l, &m[i]), &c), &mul(&l[j], &l[k])));
        let minor = sub(&mul(&m[j][1], &m[k][2]), &mul(&m[j][2], &m[k][1]));
        det = plus(&det, &mul(&m[i][0], &minor));
    }
    sub(&out, &mul(&det, &prod(l)))
}
fn constraints(l: &V, i: usize) -> Vec<V> {
    let mut out = vec![l.clone()];
    for j in 0..3 {
        if j == i {
            continue;
        }
        for sign in [1, -1] {
            let mut v = std::array::from_fn(|_| E::int(0));
            v[i] = E::int(1);
            v[j] = E::int(sign);
            out.push(v);
        }
    }
    out
}
fn lengths() -> V {
    let t: V = std::array::from_fn(|i| E::var(format!("t{i}")));
    std::array::from_fn(|i| plus(&t[(i + 1) % 3], &t[(i + 2) % 3]))
}
fn poly(x: &E) -> Option<Poly> {
    Poly::from_expr(x, PolyLimits::default()).ok()
}
struct Builder {
    steps: Vec<R>,
    facts: Vec<Poly>,
    l: V,
    edges: [usize; 3],
    slacks: [usize; 3],
    weights: [Vec<usize>; 3],
    rays: [Vec<polygon::Ray>; 3],
    sums: [usize; 3],
    a: [usize; 3],
}
impl Builder {
    fn push(&mut self, r: R) -> usize {
        self.steps.push(r);
        self.steps.len() - 1
    }
    fn fact(&self, e: &E) -> Option<usize> {
        let p = poly(e)?;
        self.facts.iter().position(|v| *v == p)
    }
    fn times(&mut self, ids: &[usize]) -> usize {
        ids[1..]
            .iter()
            .fold(ids[0], |s, &i| self.push(R::MulPos(s, i)))
    }
    fn sum(&mut self, ids: &[usize]) -> usize {
        ids[1..]
            .iter()
            .fold(ids[0], |s, &i| self.push(R::AddNonNeg(s, i)))
    }
    fn leaf(&mut self, choices: [usize; 3]) -> Option<usize> {
        let l = lengths();
        let m = std::array::from_fn(|i| self.rays[i][choices[i]].vector(&constraints(&l, i)));
        let p = poly(&gap(&l, &m))?;
        let mut terms = vec![];
        for (mon, c) in p.terms() {
            if !c.is_positive() {
                return None;
            }
            let mut factors = vec![self.push(R::ConstPos(c.clone()))];
            for (name, &power) in mon.powers() {
                let j = name.strip_prefix('t')?.parse::<usize>().ok()?;
                factors.extend(std::iter::repeat_n(*self.slacks.get(j)?, power as usize));
            }
            terms.push(self.times(&factors));
        }
        Some(if terms.is_empty() {
            self.push(R::SquareNonNeg(E::int(0)))
        } else {
            self.sum(&terms)
        })
    }
    fn prove(&mut self, m: &M, i: usize, mut choices: [usize; 3]) -> Option<usize> {
        if i == 3 {
            return self.leaf(choices);
        }
        let mut terms = vec![];
        for h in 0..self.rays[i].len() {
            let mut next = m.clone();
            next[i] = self.rays[i][h].vector(&constraints(&self.l, i));
            choices[i] = h;
            let child = self.prove(&next, i + 1, choices)?;
            terms.push(self.push(R::MulNonNeg(child, self.weights[i][h])));
        }
        let sum = self.sum(&terms);
        let combined = self.push(R::MulNonNeg(sum, self.a[i]));
        Some(self.push(R::DivPosFactor {
            product_step: combined,
            pos_factor_step: self.sums[i],
            quotient: gap(&self.l, m),
        }))
    }
}
fn solve((p, order): (Problem, [usize; 6])) -> Option<ProofCert> {
    let mut sorted = order;
    sorted.sort();
    if sorted != [0, 1, 2, 3, 4, 5] {
        return None;
    }
    let edge = |a: usize, b: usize| {
        let (u, v) = (order[a], order[b]);
        E::var(format!("e{}_{}", u.min(v), u.max(v)))
    };
    let l: V = std::array::from_fn(|i| edge(2 * ((i + 1) % 3), 2 * ((i + 2) % 3)));
    let facts = p
        .assumptions
        .iter()
        .map(|r| poly(&r.lhs))
        .collect::<Option<Vec<_>>>()?;
    let mut b = Builder {
        steps: (0..facts.len()).map(R::Assume).collect(),
        facts,
        l: l.clone(),
        edges: [0; 3],
        slacks: [0; 3],
        weights: std::array::from_fn(|_| vec![]),
        rays: std::array::from_fn(|_| vec![]),
        sums: [0; 3],
        a: [0; 3],
    };
    let m: M = std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            if i == j {
                return edge(2 * i, 2 * i + 1);
            }
            let x = sub(&edge(2 * j, 2 * i + 1), &edge(2 * j, 2 * i));
            if (j < i) == ((i + j) % 2 == 0) {
                x
            } else {
                E::mk_neg(x)
            }
        })
    });
    let half = b.push(R::ConstPos(Rat::new(1.into(), 2.into())));
    for i in 0..3 {
        b.edges[i] = b.fact(&l[i])?;
    }
    let mut corrections = vec![];
    for i in 0..3 {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        let slack = b.fact(&sub(&plus(&l[j], &l[k]), &l[i]))?;
        b.slacks[i] = b.times(&[half, slack]);
        let a = &m[i][i];
        b.a[i] = b.fact(a)?;
        let n = constraints(&l, i);
        let ids = n
            .iter()
            .map(|v| b.fact(&dot(v, &m[i])))
            .collect::<Option<Vec<_>>>()?;
        let u = ids[0];
        let rays = polygon::split(&constraints(&lengths(), i), i)?;
        let mut terms = vec![];
        for r in &rays {
            let factors: Vec<_> = r.other.iter().map(|&k| ids[k]).collect();
            let w = b.times(&factors);
            b.weights[i].push(w);
            let v = r.vector(&n);
            let term = if poly(&v[i])? == poly(&E::int(1))? {
                w
            } else {
                b.times(&[b.fact(&v[i])?, w])
            };
            terms.push(term);
        }
        b.rays[i] = rays;
        b.sums[i] = b.sum(&terms);
        let mut nodes = [2 * j, 2 * j + 1, 2 * k, 2 * k + 1];
        nodes.sort();
        let [r, s, t, v] = nodes;
        let neg_q = sub(
            &mul(&edge(r, t), &edge(s, v)),
            &plus(
                &mul(&edge(r, s), &edge(t, v)),
                &mul(&edge(r, v), &edge(s, t)),
            ),
        );
        corrections.push(b.times(&[u, b.fact(&neg_q)?, b.edges[j], b.edges[k]]));
    }
    corrections.push(b.prove(&m, 0, [0; 3])?);
    let mut conclusion = b.sum(&corrections);
    for i in 0..3 {
        let quotient = mul(&p.goal.lhs, &prod(&l[i + 1..]));
        conclusion = b.push(R::DivPosFactor {
            product_step: conclusion,
            pos_factor_step: b.edges[i],
            quotient,
        });
    }
    Some(ProofCert {
        steps: b.steps,
        conclusion,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    })
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
