//! Generate a normalized series from a second zero shared by all columns.
use super::{Goal, Proof, q};
use num_traits::Zero;
use verify::inverse_pi::origin;

pub fn generate(base: Goal, proof: Proof) -> Option<(origin::Goal, origin::Proof)> {
    proof.check(&base)?;
    let [d, e, f] = proof.flux.as_slice() else {
        return None;
    };
    if !f.is_zero() || e.is_zero() || proof.shift.is_zero() {
        return None;
    }
    let start = -d / e;
    let [a, b] = &base.weights;
    let u = q(9) * b / &proof.shift;
    let v = q(36) * (a + b * &start) / &proof.shift - q(3) * &u;
    let goal = origin::Goal {
        weights: [u, v],
        multiple: q(1),
    };
    let witness = origin::Proof { base, proof, start };
    witness.check(&goal)?;
    Some((goal, witness))
}

#[cfg(test)]
mod tests {
    use super::*;
    use verify::inverse_pi::Kernel;
    #[test]
    fn recover_from_parent_alone() -> Result<(), &'static str> {
        let (base, proof) =
            super::super::infer(Kernel::Quarter).ok_or("missing parent or generated proof")?;
        let (mut goal, mut w) = generate(base, proof).ok_or("missing parent or generated proof")?;
        assert_eq!(goal.weights, [q(12), q(-6)]);
        goal.weights[0] += q(1);
        assert!(w.check(&goal).is_none());
        goal.weights[0] -= q(1);
        w.start = q(0);
        assert!(w.check(&goal).is_none());
        let (base, proof) =
            super::super::infer(Kernel::Third).ok_or("missing parent or generated proof")?;
        assert!(generate(base, proof).is_none());
        Ok(())
    }
}
