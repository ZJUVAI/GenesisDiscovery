//! Build a strict metric problem and replay an external L0 proof.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use std::io::{self, BufRead};
use verify::{Problem, ProofCert, verify_proof};
fn pf(q: &[usize]) -> E {
    if q.is_empty() {
        return E::int(1);
    }
    let mut z = E::int(0);
    for j in 1..q.len() {
        let mut r = q[1..].to_vec();
        r.remove(j - 1);
        let term = E::mk_mul(E::var(format!("e{}_{}", q[0], q[j])), pf(&r));
        z = if j % 2 == 1 {
            E::mk_add(z, term)
        } else {
            E::mk_sub(z, term)
        };
    }
    z
}
fn gt(lhs: E) -> Relation {
    Relation {
        lhs,
        op: RelOp::Gt,
        rhs: E::int(0),
    }
}
fn problem(p: [i8; 15]) -> Option<Problem> {
    let mut variables = vec![];
    let mut assumptions = vec![];
    let mut signs = p.into_iter();
    for a in 0..6 {
        for b in a + 1..6 {
            variables.push(format!("e{a}_{b}"));
            assumptions.push(gt(pf(&[a, b])));
            for c in b + 1..6 {
                let sides = [pf(&[a, b]), pf(&[a, c]), pf(&[b, c])];
                for j in 0..3 {
                    assumptions.push(gt(E::mk_sub(
                        E::mk_add(sides[(j + 1) % 3].clone(), sides[(j + 2) % 3].clone()),
                        sides[j].clone(),
                    )));
                }
                for d in c + 1..6 {
                    let q = pf(&[a, b, c, d]);
                    match signs.next()? {
                        1 => assumptions.push(gt(q)),
                        -1 => assumptions.push(gt(E::mk_neg(q))),
                        0 => {}
                        _ => return None,
                    }
                }
            }
        }
    }
    Some(Problem {
        variables,
        assumptions,
        goal: gt(E::mk_neg(pf(&[0, 1, 2, 3, 4, 5]))),
    })
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let export = std::env::args().nth(1).as_deref() == Some("--problem");
    for line in io::stdin().lock().lines() {
        let line = line?;
        if export {
            println!(
                "{}",
                serde_json::to_string(&problem(serde_json::from_str(&line)?))?
            );
            continue;
        }
        let (signs, cert): ([i8; 15], ProofCert) = serde_json::from_str(&line)?;
        let p = problem(signs).ok_or("invalid signs")?;
        match verify_proof(&p, &cert, PolyLimits::default()) {
            Ok(_) => println!("{}", cert.step_count()),
            Err(e) => {
                if std::env::args().any(|x| x == "--debug") {
                    eprintln!("{e}");
                }
                println!("null");
            }
        }
    }
    Ok(())
}
