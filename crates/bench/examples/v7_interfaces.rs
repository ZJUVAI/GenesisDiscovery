//! Exercise the original solver and benchmark replay on exact PCF subgoals.
#[allow(dead_code)]
#[path = "../src/pcf_runner.rs"]
mod pcf_runner;
#[allow(dead_code)]
#[path = "../src/runner.rs"]
mod runner;
#[allow(dead_code)]
#[path = "../src/schema.rs"]
mod schema;
use num_rational::BigRational as R;
use pcf_runner::{PcfBenchItem, replay_pcf_solutions, run_pcf_benchmark, write_pcf_solutions};
use prover::{PcfDiscoveryBudget, discover_pcfs};
use std::{fs, path::Path};
use verify::{Pcf, PcfGoal, UniPoly as U};
fn rat(n: i64) -> R {
    R::from_integer(n.into())
}
fn item(id: String, goal: PcfGoal) -> PcfBenchItem {
    PcfBenchItem {
        id,
        suite: "v7".into(),
        category: "subgoal".into(),
        expected: "unknown".into(),
        tags: vec![],
        goal,
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let base = Path::new(&args[2]);
    type Claim = (String, Vec<i64>, Vec<i64>, [i64; 4]);
    let claims: Vec<Claim> = serde_json::from_slice(&fs::read(&args[1])?)?;
    assert_eq!(claims.len(), 10);
    let mut items = vec![];
    for (id, (name, mut a, mut b, [p, q, r, s])) in claims.into_iter().enumerate() {
        a.reverse();
        b.reverse();
        let pcf1 = Pcf {
            b0: rat(a[0]),
            a1: None,
            b1: None,
            a: U::from_i64(&b),
            b: U::from_i64(&a),
        };
        // Canonical Euler sums for e, pi/4 and zeta(3).
        let (u, v, factor) = match name.as_str() {
            "e" => (U::from_i64(&[1]), U::from_i64(&[0, 1]), 1),
            "pi" => (U::from_i64(&[1, -2]), U::from_i64(&[1, 2]), 4),
            "zeta3" => (U::from_i64(&[0, 0, 0, 1]), U::from_i64(&[1, 3, 3, 1]), 1),
            _ => return Err("unexpected target".into()),
        };
        let pcf2 = Pcf {
            b0: rat(1),
            a1: Some(u.eval_i64(1)),
            b1: Some(v.eval_i64(1)),
            a: u.mul(&v.shift(-1)?)?.neg(),
            b: v.add(&u),
        };
        items.push(item(
            format!("{id}-series"),
            PcfGoal::EqualsEulerSeries {
                pcf: pcf2.clone(),
                c0: rat(1),
                u,
                v,
            },
        ));
        items.push(item(
            format!("{id}-transport"),
            PcfGoal::MobiusEquiv {
                pcf1,
                pcf2,
                alpha: rat(p * factor),
                beta: rat(q),
                gamma: rat(r * factor),
                delta: rat(s),
            },
        ));
    }
    fs::write(base.join("goals.json"), serde_json::to_vec(&items)?)?;
    let outcomes = run_pcf_benchmark(&items, 1)?;
    for (item, result) in items.iter().zip(&outcomes) {
        assert!(!result.false_proof);
        println!(
            "{}",
            serde_json::json!({"id":item.id,"level":result.evidence,"ms":result.elapsed_ms})
        );
    }
    let solutions = base.join("solutions.jsonl");
    let n = write_pcf_solutions(&outcomes, &solutions)?;
    assert!(n >= 10);
    assert_eq!(replay_pcf_solutions(&solutions)?, (n, n));
    let results = discover_pcfs(&PcfDiscoveryBudget {
        max_candidates: 252,
        eval_depth: 64,
    });
    for hit in &results {
        if hit.proof.is_some() {
            assert!(matches!(hit.evidence, verify::EvidenceLevel::Proved))
        }
    }
    fs::write(base.join("legacy.json"), serde_json::to_vec(&results)?)?;
    println!(
        "{}",
        serde_json::json!({"attempts":items.len(),"replayed":n,"legacy":results.len()})
    );
    Ok(())
}
