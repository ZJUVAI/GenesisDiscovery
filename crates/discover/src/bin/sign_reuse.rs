//! Extract signed product dependencies from a positive-sum contradiction.
#[path = "sign_reuse/direct.rs"]
mod direct;
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
use verify::L0Rule as R;
type Term = (i8, Vec<usize>);
type Rule = Vec<Term>;
type Pattern = [i8; 15];
fn learn((mask, cert): (u16, Vec<R>)) -> Option<Rule> {
    if cert.len() > 128 {
        return None;
    }
    let mut facts: Vec<Rule> = vec![];
    for step in &cert {
        let row = match step {
            R::Assume(i) if *i < 30 => vec![(
                if *i < 15 || mask >> (i - 15) & 1 == 1 {
                    1
                } else {
                    -1
                },
                vec![*i],
            )],
            R::MulPos(a, b) => {
                let mut out = vec![];
                for (s, x) in facts.get(*a)? {
                    for (t, y) in facts.get(*b)? {
                        if x.len() + y.len() > 8 || out.len() >= 128 {
                            return None;
                        }
                        let mut term = x.clone();
                        term.extend(y);
                        term.sort_unstable();
                        out.push((s * t, term));
                    }
                }
                out
            }
            R::AddNonNeg(a, b) => {
                let mut out = facts.get(*a)?.clone();
                out.extend(facts.get(*b)?.iter().cloned());
                out
            }
            R::PolyIdentity {
                base: Some(i),
                ideal_terms,
                ..
            } if ideal_terms.is_empty() && facts.len() + 1 == cert.len() => facts.get(*i)?.clone(),
            _ => return None,
        };
        if row.len() > 128 {
            return None;
        }
        facts.push(row);
    }
    let mut terms = facts.pop()?;
    terms.sort();
    Some(terms)
}
fn match_rules((rules, patterns): (Vec<Rule>, Vec<Pattern>)) -> Option<Vec<Option<usize>>> {
    let mut seen = BTreeSet::new();
    let mut tests = vec![];
    for (id, terms) in rules.iter().enumerate() {
        let mut test = BTreeSet::new();
        for (s, v) in terms {
            let mut bits = 0u16;
            let mut parity = 0u16;
            for &i in v {
                if i >= 30 {
                    return None;
                }
                if i >= 15 {
                    bits |= 1 << (i - 15);
                    parity ^= 1 << (i - 15);
                }
            }
            test.insert((bits, parity, *s < 0));
        }
        if !test.is_empty() && seen.insert(test.clone()) {
            tests.push((id, test));
        }
    }
    Some(
        patterns
            .iter()
            .map(|p| {
                let mut zero = 0u16;
                let mut neg = 0u16;
                for (i, &s) in p.iter().enumerate() {
                    if s == 0 {
                        zero |= 1 << i;
                    } else if s < 0 {
                        neg |= 1 << i;
                    }
                }
                tests.iter().find_map(|(id, test)| {
                    let mut strict = false;
                    for &(bits, parity, sign) in test {
                        if zero & bits != 0 {
                            continue;
                        }
                        if ((parity & neg).count_ones() % 2 == 1) != sign {
                            return None;
                        }
                        strict = true;
                    }
                    strict.then_some(*id)
                })
            })
            .collect(),
    )
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        if std::env::args().nth(1).as_deref() == Some("--direct") {
            println!(
                "{}",
                serde_json::to_string(&direct::run(serde_json::from_str(&line)?))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--match") {
            println!(
                "{}",
                serde_json::to_string(&match_rules(serde_json::from_str(&line)?))?
            );
        } else {
            println!(
                "{}",
                serde_json::to_string(&learn(serde_json::from_str(&line)?))?
            );
        }
    }
    Ok(())
}
