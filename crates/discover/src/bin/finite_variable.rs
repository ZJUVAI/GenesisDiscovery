//! Learn a relative scale at each weight from the boundary differences.
use discover::generalize::finite_sum::search;
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::io::{self, BufRead};
use verify::finite_sum::{Family, Goal, Law, Proof, weighted::check};

fn normalize(f: &mut Family) -> Option<()> {
    let l = f.nodes.len();
    let width = f
        .nodes
        .iter()
        .flat_map(|(_, p)| &p.boundary)
        .map(Vec::len)
        .max()?;
    let h = f.nodes[0].1.boundary.len();
    let mut matrix = vec![Vec::new(); width * h];
    let mut factor = Z::one();
    for (i, (_, p)) in f.nodes.iter_mut().enumerate() {
        if p.boundary.len() != h {
            return None;
        }
        for row in &mut p.boundary {
            row.resize(width, Z::zero());
        }
        for (v, x) in matrix.iter_mut().zip(p.boundary.iter().flatten()) {
            v.push(Q::from_integer(x * &factor));
        }
        factor = -factor * (l - 1 - i) / (i + 1);
    }
    let basis = algebra::rational_nullspace_basis(matrix, l)?;
    let [v] = basis.as_slice() else {
        return None;
    };
    if v.iter().any(|q| !q.is_positive()) {
        return None;
    }
    let scale = v.iter().fold(Z::one(), |acc, q| acc.lcm(q.denom()));
    for ((law, p), x) in f.nodes.iter_mut().zip(v) {
        let m = (x * &scale).to_integer();
        for q in law.coefficients.iter_mut().chain(&mut p.boundary).flatten() {
            *q *= &m;
        }
    }
    Some(())
}

fn infer([a, b, c]: [u32; 3]) -> Option<Family> {
    let mut raw = Family { nodes: vec![] };
    for z in 2..=13 {
        raw.nodes.push(search(Goal { a, b, c, z }, 4, 8)?);
        if raw.nodes.len() < 2 {
            continue;
        }
        let mut f = raw.clone();
        if normalize(&mut f).is_some() && check([a, b, c], &f).is_some() {
            return Some(f);
        }
    }
    None
}

// Evaluate a complete certificate and let the fixed-weight reader check
// both the leading sign and the telescoping identity again.
fn extract(g: Goal, f: Family) -> Option<(Law, Proof)> {
    if !g.valid() {
        return None;
    }
    check([g.a, g.b, g.c], &f)?;
    let mut terms = Vec::new();
    for i in 0..f.nodes.len() {
        let mut factor = Q::one();
        for j in 0..f.nodes.len() {
            if i != j {
                factor *= Q::new(Z::from(g.z - 2 - j as i32), Z::from(i as i32 - j as i32));
            }
        }
        terms.push(factor);
    }
    let eval = |select: &dyn Fn(&Law, &Proof) -> Z| {
        let v: Q = terms
            .iter()
            .zip(&f.nodes)
            .map(|(x, (l, p))| x * select(l, p))
            .sum();
        v.is_integer().then(|| v.to_integer())
    };
    let (mut l, mut p) = f.nodes[0].clone();
    for (i, v) in l.initial.iter_mut().enumerate() {
        *v = eval(&|law, _| law.initial[i].clone())?;
    }
    let sign = eval(&|law, _| law.coefficients[0][0].clone())?.signum();
    for (i, row) in l.coefficients.iter_mut().enumerate() {
        for (j, x) in row.iter_mut().enumerate() {
            *x = &sign * eval(&|law, _| law.coefficients[i][j].clone())?;
        }
    }
    for (i, row) in p.boundary.iter_mut().enumerate() {
        for (j, x) in row.iter_mut().enumerate() {
            *x = &sign * eval(&|_, proof| proof.boundary[i][j].clone())?;
        }
    }
    g.check(&l, &p)?;
    Some((l, p))
}

fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--extract") {
            let (g, f) = serde_json::from_str(&line?)?;
            println!("{}", serde_json::to_string(&extract(g, f))?);
            continue;
        }
        let g = serde_json::from_str(&line?)?;
        println!("{}", serde_json::to_string(&infer(g))?);
    }
    Ok(())
}
