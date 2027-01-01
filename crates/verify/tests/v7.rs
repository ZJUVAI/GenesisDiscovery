//! Regression tests for external claims. No test data enter the search executable.
use verify::pcf::equality::{Batch, Constant, Formula, Quadratic, replay};
fn data() -> (Vec<Formula>, Batch) {
    let Ok(rows) = serde_json::from_str(include_str!("v7/claims.json")) else {
        panic!("claims")
    };
    let Ok(proof) = serde_json::from_str(include_str!("v7/proof.json")) else {
        panic!("proof")
    };
    (rows, proof)
}
#[test]
fn every_claim_needs_a_path_to_an_anchor() {
    let (rows, mut p) = data();
    assert_eq!(replay(&rows, &p), Some(vec![true; 63]));
    p.links.push(p.links[0].clone());
    p.anchors.clear();
    p.sums.clear();
    p.quadratic.clear();
    assert_eq!(replay(&rows, &p), Some(vec![false; 63]));
    p.bounds[0] = None;
    assert!(replay(&rows, &p).is_none());
}
#[test]
fn reject_false_label_limit_and_degeneracy() {
    let (mut rows, mut p) = data();
    p.links.clear();
    p.sums.clear();
    p.quadratic.clear();
    p.anchors.retain(|a| a.0 == 6);
    rows[6].0 = Constant::Ln2;
    p.anchors[0].1.0 = Constant::Ln2;
    assert!(replay(&rows, &p).is_none());
    rows[6].0 = Constant::Pi;
    p.anchors[0].1.0 = Constant::Pi;
    for matrix in [[0, 5, -1, 0], [0, 0, 1, 0], [1, 2, 2, 4]] {
        rows[6].3 = matrix;
        p.anchors[0].1.3 = matrix;
        assert!(replay(&rows, &p).is_none());
    }
    let (rows, mut p) = data();
    p.anchors[0].2.radius = [1, 2];
    assert!(replay(&rows, &p).is_none());
    p.anchors[0].2.radius = [1, 1];
    p.anchors[0].2.weight[1] = vec![1, -2];
    assert!(replay(&rows, &p).is_none());
}
#[test]
fn reject_forged_transports() {
    let (rows, mut p) = data();
    p.anchors.clear();
    p.sums.clear();
    p.quadratic.clear();
    p.links[0].4[0][0] += 1;
    assert!(replay(&rows, &p).is_none());
    p.links[0].4[0][0] -= 1;
    p.links[0].3.3[1] += 1;
    assert!(replay(&rows, &p).is_none());
    p.links[0].3.3[1] -= 1;
    p.links[0].5 = vec![0];
    assert!(replay(&rows, &p).is_none());
}
#[test]
fn reject_wrong_telescope_and_integral() {
    let (rows, mut p) = data();
    p.anchors.clear();
    p.sums[0].2.poly[0][0] += 1;
    assert!(replay(&rows, &p).is_none());
    p.sums.clear();
    for (i, _, mut q) in p.quadratic.clone() {
        match &mut q {
            Quadratic::Log { cyclotomic, .. } => *cyclotomic = 7,
            Quadratic::Elliptic { pullback } => pullback[1] += 1,
            Quadratic::Binomial { flux } => flux[1][0] += 1,
        }
        p.quadratic = vec![(i, rows[i].clone(), q)];
        assert!(replay(&rows, &p).is_none());
    }
}

#[test]
fn independent_first_terms_require_a_valid_boundary() {
    use verify::pcf::equality::{Prefix, replay_prefixes};
    let (rows, mut proof) = data();
    proof.links.clear();
    proof.anchors.retain(|a| a.0 == 1);
    proof.quadratic.clear();
    proof.sums.clear();
    let mut goal = Prefix {
        base: 1,
        initial: [-2, -2, -2],
        target: [-2, 6, 0, -1],
    };
    let check = |g: &Prefix| replay_prefixes(&rows, &proof, std::slice::from_ref(g)).is_some();
    assert!(check(&goal));
    goal.initial[2] += 1;
    assert!(!check(&goal));
    goal.initial[2] -= 1;
    goal.target[1] += 1;
    assert!(!check(&goal));
    goal.initial[1] = 0;
    assert!(!check(&goal));
}

#[test]
fn modular_series_needs_the_pullback_and_exact_fraction() {
    let Ok(rows): Result<Vec<Formula>, _> = serde_json::from_str(include_str!("v7/modular.json"))
    else {
        panic!("rows")
    };
    let Ok(proof): Result<Batch, _> = serde_json::from_str(include_str!("v7/modular-proof.json"))
    else {
        panic!("proof")
    };
    assert_eq!(replay(&rows, &proof), Some(vec![true, true]));
    let mut invalid = proof.clone();
    invalid.modular[1].1.slope += 1;
    assert!(replay(&rows, &invalid).is_none());
    for i in 0..2 {
        let mut x = rows.clone();
        x[i].0 = Constant::Ln2;
        assert!(replay(&x, &proof).is_none());
        let mut x = rows.clone();
        x[i].2[1] += 1;
        assert!(replay(&x, &proof).is_none());
        let mut x = rows.clone();
        x[i].3[2] += 1;
        assert!(replay(&x, &proof).is_none());
    }
}
