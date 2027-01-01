//! Lift a factorial pair by solving for harmonic and rational corrections.
use super::{Proof, Q, Sum, q, solve};
use num_traits::Zero;
use verify::{
    harmonic::tangent::Witness,
    wz::{Kernel, Pair},
};

fn directions(pair: &Pair) -> Option<Vec<Witness>> {
    if pair.kernel
        != (Kernel::Factorial {
            n: -1,
            k: 1,
            linear: false,
        })
    {
        return None;
    }
    let parent: [Q; 4] = pair.coefficients.clone().try_into().ok()?;
    let [x, y, z, _] = &parent;
    let mut matrix = vec![];
    for (m, k) in [
        (1i64, 0i64),
        (2, 0),
        (1, 1),
        (2, 1),
        (3, 2),
        (1, 3),
        (4, 2),
        (2, 5),
    ] {
        let v = m + k;
        let u = m + v;
        let ratio = q(v * v) / q((v + 1).pow(2));
        let down = -q(m * m) * &ratio / q(u * (u + 1));
        let across = q(k + 1) * ratio / q(u);
        let r = |j: i64| (x * q(m * m) + y * q(m * j) + z * q(j * j)) / q(2 * m * (2 * m + j));
        let shift = &across * r(k + 1);
        let correction = |j: i64| {
            let den = q(2 * m * (2 * m + j));
            [q(m) / &den, q(j) / den, r(j) / q(m), r(j) / q(2 * m + j)]
        };
        let mut row = vec![
            &down / q(m),
            -&shift / q(k + 1),
            (&down - &shift) / q(u) + &down / q(u + 1),
            (&shift - &down) / q(v * (v + 1)),
        ];
        row.extend(
            correction(k)
                .into_iter()
                .zip(correction(k + 1))
                .map(|(a, b)| a - &across * b),
        );
        matrix.push(row);
    }
    algebra::rational_nullspace_basis(matrix, 8)?
        .into_iter()
        .map(|v| {
            Some(Witness {
                parent: parent.clone(),
                direction: v.try_into().ok()?,
            })
        })
        .collect()
}

fn boundary(w: &Witness) -> Vec<Q> {
    let [a, b, c, d, e, _, g, h] = &w.direction;
    let scale = -&w.parent[0] / q(2);
    vec![
        &scale * (d + g - a + (h - c) / q(2)) - e / q(2),
        &scale * a,
        &scale * c,
        (b + c * q(5) + d * q(4)) / q(360),
    ]
}

pub fn reverse(pair: &Pair) -> Option<Vec<(Sum, Proof)>> {
    directions(pair)?
        .into_iter()
        .map(|w| {
            let [v, h, j, multiple] = boundary(&w).try_into().ok()?;
            let s = Sum {
                inverse: true,
                inverse_square: false,
                z: -q(1) / q(4),
                power: 3,
                weights: [v, h, j, q(0)],
                target: "pi4".into(),
                multiple,
            };
            let proof = Proof::Telescoping(Box::new(w));
            proof.check(&s)?;
            Some((s, proof))
        })
        .collect()
}

pub fn search(s: &Sum) -> Option<Proof> {
    if !s.inverse || s.z != -q(1) / q(4) || s.target != "pi4" || !s.weights[3].is_zero() {
        return None;
    }
    let pair = super::super::wz::fit(Kernel::Factorial {
        n: -1,
        k: 1,
        linear: false,
    })?;
    let basis = directions(&pair)?;
    let cols = basis.iter().map(boundary).collect::<Vec<_>>();
    let mut goal = s.weights[..3].to_vec();
    goal.push(s.multiple.clone());
    let coeff = solve(&cols, &goal)?;
    let direction = std::array::from_fn(|i| {
        basis
            .iter()
            .zip(&coeff)
            .map(|(w, c)| &w.direction[i] * c)
            .sum()
    });
    let proof = Proof::Telescoping(Box::new(Witness {
        parent: pair.coefficients.try_into().ok()?,
        direction,
    }));
    proof.check(s)?;
    Some(proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn directions_replay_and_combine() -> crate::Result<()> {
        let mut pair = super::super::super::wz::fit(Kernel::Factorial {
            n: -1,
            k: 1,
            linear: false,
        })
        .ok_or("parent")?;
        let hits = reverse(&pair).ok_or("replay")?;
        assert_eq!(hits.len(), 2);
        let mut goal = hits[0].0.clone();
        for factor in [-7, 1, 5] {
            for (i, w) in goal.weights.iter_mut().enumerate() {
                *w = &hits[0].0.weights[i] + q(factor) * &hits[1].0.weights[i];
            }
            goal.multiple = &hits[0].0.multiple + q(factor) * &hits[1].0.multiple;
            let proof = search(&goal).ok_or("combined direction")?;
            proof.check(&goal).ok_or("check")?;
            let Proof::Telescoping(w) = proof else {
                return Err("wrong witness".into());
            };
            for i in 0..8 {
                let mut bad = w.clone();
                bad.direction[i] += q(1);
                assert!(Proof::Telescoping(bad).check(&goal).is_none());
            }
        }
        goal.multiple += q(1);
        assert!(search(&goal).is_none());
        pair.coefficients[3] += q(1);
        assert!(reverse(&pair).is_none());
        Ok(())
    }
}
