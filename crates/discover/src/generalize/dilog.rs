//! Infer the two weights and the result from a scale alone.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::dilog::{Goal, Proof, Rule};

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
pub fn generate(s: &Q) -> Option<(Goal, Proof)> {
    if s <= &q(0) || s >= &q(2) || s.numer().bits().max(s.denom().bits()) > 128 {
        return None;
    }
    let mut p = vec![[q(1), q(0)], [q(0), q(1)]];
    for n in 2..=13 {
        p.push(std::array::from_fn(|j| &p[n - 2][j] - s * &p[n - 1][j]));
    }
    let c =
        (1..=12).find(|&i| &p[i][0] + &p[i + 1][0] == q(1) && &p[i][1] + &p[i + 1][1] == -q(1))?;
    // Columns use pi², log², Li(x^i) and Li(-x^i) in that order.
    let blank = || vec![q(0); 26];
    let mut rows = vec![blank(), blank()];
    rows[0][1] = -q(2);
    rows[1][0] = -q(1);
    let mut rules = vec![];
    for i in 1..=12 {
        for j in 1..=i {
            if &p[i][0] + &p[j][0] != q(1) || !(&p[i][1] + &p[j][1]).is_zero() {
                continue;
            }
            let mut v = blank();
            v[0] = -q(1) / q(6);
            v[1] = q((i * j) as i64);
            v[1 + i] += q(1);
            v[1 + j] += q(1);
            rules.push(Rule::Reflection(i as u8, j as u8));
            rows.push(v);
            if i > j {
                let mut v = blank();
                v[1] = q((j * j) as i64) / q(2);
                v[1 + i] = q(1);
                v[13 + i - j] = q(1);
                rules.push(Rule::Landen(i as u8, j as u8));
                rows.push(v);
            }
        }
    }
    for i in 1..=6 {
        let mut v = blank();
        v[1 + i] = q(1);
        v[13 + i] = q(1);
        v[1 + 2 * i] = -q(1) / q(2);
        rules.push(Rule::Duplicate(i as u8));
        rows.push(v);
    }
    let mut last = blank();
    last[0] = -s / q(4);
    last[1] = s * q(c as i64);
    last[2] = s.clone();
    last[14] = -s;
    rows.push(last);
    let matrix = (0..26)
        .map(|j| rows.iter().map(|v| v[j].clone()).collect())
        .collect();
    let sol = algebra::rational_nullspace_basis(matrix, rows.len())?
        .into_iter()
        .find(|v| v[rows.len() - 1].is_one())?;
    let g = Goal {
        scale: s.clone(),
        weights: [sol[0].clone(), q(1)],
        multiple: sol[1].clone(),
    };
    let proof = Proof {
        log_power: c as u8,
        steps: rules
            .into_iter()
            .zip(sol.into_iter().skip(2))
            .filter(|(_, x)| !x.is_zero())
            .collect(),
    };
    proof.check(&g)?;
    Some((g, proof))
}
pub fn search(g: &Goal) -> Option<Proof> {
    let (_, mut proof) = generate(&g.scale)?;
    for (_, x) in &mut proof.steps {
        *x *= &g.weights[1];
    }
    proof.check(g)?;
    Some(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn transfer_across_reduced_scales() {
        let mut tried = 0;
        let mut accepted = vec![];
        for b in 1..=24 {
            for a in 1..2 * b {
                let s = q(a) / q(b);
                if s.denom() != q(b).numer() {
                    continue;
                }
                tried += 1;
                if let Some((g, p)) = generate(&s) {
                    assert_eq!(g.scale, s);
                    assert!(p.check(&g).is_some());
                    accepted.push(s);
                }
            }
        }
        assert_eq!(tried, 359);
        assert_eq!(accepted, [q(1)]);
    }
    #[test]
    fn reject_bad_domains_and_relations() -> crate::Result<()> {
        let (g, p) = generate(&q(1)).ok_or("no relation")?;
        for s in [q(0), q(2), q(1) / q(2), q(3) / q(2)] {
            let mut bad = g.clone();
            bad.scale = s;
            assert!(p.check(&bad).is_none());
        }
        let mut bad = p.clone();
        bad.log_power = 255;
        assert!(bad.check(&g).is_none());
        for i in 0..p.steps.len() {
            let mut bad = p.clone();
            bad.steps.remove(i);
            assert!(bad.check(&g).is_none());
            bad.steps.push((Rule::Landen(1, 2), q(1)));
            assert!(bad.check(&g).is_none());
        }
        Ok(())
    }
}
