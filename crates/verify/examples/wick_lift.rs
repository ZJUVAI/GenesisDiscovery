//! Verify weighted ideal membership for a sum of quadratic multiples.
mod wick_common;
use expr::{Expr as E, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational as Q;
use std::io::{self, BufRead};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
type Trace = Vec<(usize, usize, Vec<usize>, Q)>;
fn x(i: usize) -> E {
    E::var(format!("x{i}"))
}
fn equation(lhs: E) -> Relation {
    Relation {
        lhs,
        op: RelOp::Eq,
        rhs: E::int(0),
    }
}
fn check((high, trace): (Vec<usize>, Trace), mod_two: bool) -> Option<(usize, usize, Vec<usize>)> {
    if trace.is_empty() || trace.len() > 128 {
        return None;
    }
    let mut weights = [0u8; 64];
    for i in high {
        if i >= 64 || i.count_ones() % 2 != 0 || weights[i] != 0 {
            return None;
        }
        weights[i] = 1;
    }
    wick_common::audit(&weights)?;
    let mut assumptions = vec![];
    let mut ideal_terms = vec![];
    let mut combined = E::int(0);
    for (a, b, factors, c) in trace {
        if factors.len() > 2 || (mod_two && !c.is_integer()) {
            return None;
        }
        if [a, b].iter().any(|&i| i >= 64 || i.count_ones() % 2 == 0)
            || factors.iter().any(|&i| i >= 64 || i.count_ones() % 2 != 0)
            || (a ^ b).count_ones() < 4
            || c.numer().bits().max(c.denom().bits()) > 128
        {
            return None;
        }
        let mut g = E::int(0);
        let mut plus = true;
        for j in 0..6 {
            let bit = 1 << j;
            if (a ^ b) & bit == 0 {
                continue;
            }
            let term = E::mk_mul(x(a ^ bit), x(b ^ bit));
            g = if plus {
                E::mk_add(g, term)
            } else {
                E::mk_sub(g, term)
            };
            plus = !plus;
        }
        let m = factors
            .into_iter()
            .fold(E::Num(c), |p, i| E::mk_mul(p, x(i)));
        combined = E::mk_add(combined, E::mk_mul(m.clone(), g.clone()));
        ideal_terms.push((m, assumptions.len()));
        assumptions.push(equation(g));
    }
    let poly = Poly::from_expr(&combined, PolyLimits::default()).ok()?;
    let mut terms = vec![];
    let mut target = E::int(0);
    for (mon, c) in poly.terms() {
        let mut product = E::Num(c.clone());
        let mut indices = vec![];
        let mut cost = 0;
        for (name, &power) in mon.powers() {
            let i: usize = name.strip_prefix('x')?.parse().ok()?;
            for _ in 0..power {
                product = E::mk_mul(product, x(i));
                indices.push(i);
                cost += weights[i];
            }
        }
        if !mod_two || c.numer().bit(0) {
            terms.push((cost, indices));
        }
        target = E::mk_add(target, product);
    }
    terms.sort_unstable();
    if terms.len() < 2 || terms[0].0 == terms[1].0 {
        return None;
    }
    let mut steps: Vec<_> = (0..assumptions.len()).map(R::Assume).collect();
    steps.push(R::PolyIdentity {
        target: target.clone(),
        base: None,
        ideal_terms,
    });
    let p = Problem {
        variables: (0usize..64)
            .filter(|i| i.count_ones() % 2 == 0)
            .map(|i| format!("x{i}"))
            .collect(),
        assumptions,
        goal: equation(target),
    };
    let cert = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default()).ok()?;
    Some((cert.step_count(), terms.len(), terms.remove(0).1))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mod_two = std::env::args().nth(1).as_deref() == Some("--mod-two");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?, mod_two))?
        );
    }
    Ok(())
}
