//! Check polynomial identities once and evaluate their signs on many assignments.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use std::io::{self, BufRead};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
type Rule = Vec<(i8, Vec<usize>)>;
type Batch = (Rule, Vec<[i8; 15]>);
fn prove(rule: &Rule) -> Option<()> {
    if rule.is_empty() || rule.len() > 128 {
        return None;
    }
    let k = |a, b| E::var(format!("e{a}_{b}"));
    let mut variables = vec![];
    let mut forms = vec![];
    for a in 0..6 {
        for b in a + 1..6 {
            variables.push(format!("e{a}_{b}"));
            forms.push(k(a, b));
        }
    }
    for a in 0..6 {
        for b in a + 1..6 {
            for c in b + 1..6 {
                for d in c + 1..6 {
                    forms.push(E::mk_sub(
                        E::mk_add(E::mk_mul(k(a, d), k(b, c)), E::mk_mul(k(a, b), k(c, d))),
                        E::mk_mul(k(a, c), k(b, d)),
                    ));
                }
            }
        }
    }
    let mut sum = E::int(0);
    for (s, term) in rule {
        if !matches!(s, -1 | 1) || term.is_empty() || term.len() > 8 {
            return None;
        }
        let mut v = E::int((*s).into());
        for &i in term {
            v = E::mk_mul(v, forms.get(i)?.clone());
        }
        sum = E::mk_add(sum, v);
    }
    let p = Problem {
        variables,
        assumptions: vec![],
        goal: Relation {
            lhs: sum.clone(),
            rhs: E::int(0),
            op: RelOp::Eq,
        },
    };
    let cert = ProofCert {
        conclusion: 0,
        steps: vec![R::PolyIdentity {
            target: sum,
            base: None,
            ideal_terms: vec![],
        }],
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default()).ok()?;
    Some(())
}
fn replay((rule, cases): Batch, direct: bool) -> Option<usize> {
    if cases.is_empty() {
        return None;
    }
    if !direct {
        prove(&rule)?;
    }
    for p in &cases {
        if direct {
            prove(&rule)?;
        }
        if p.iter().any(|s| !(-1..=1).contains(s)) {
            return None;
        }
        let mut sum = 0i32;
        for (s, term) in &rule {
            let mut sign = *s;
            for &j in term {
                if j >= 15 {
                    sign *= p[j - 15];
                }
            }
            if sign < 0 {
                return None;
            }
            sum += i32::from(sign);
        }
        if sum == 0 {
            return None;
        }
    }
    Some(cases.len())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let direct = std::env::args().nth(1).as_deref() == Some("--direct");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&replay(serde_json::from_str(&line?)?, direct))?
        );
    }
    Ok(())
}
