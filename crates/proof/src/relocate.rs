//! Relocate references when composing L0 proof fragments.
//! Assumption indices always refer to the caller's problem.
use verify::L0Rule;

pub fn shift_rule(rule: &L0Rule, offset: usize) -> L0Rule {
    shift_with_roots(rule, offset, 0)
}

pub fn shift_with_roots(rule: &L0Rule, steps: usize, roots: usize) -> L0Rule {
    map_indices(rule, |i| i + steps, |i| i + roots)
}

pub fn remap_rule(rule: &L0Rule, remap: &[usize]) -> L0Rule {
    map_indices(rule, |i| remap[i], |i| i)
}

fn map_indices(
    rule: &L0Rule,
    step: impl Fn(usize) -> usize,
    root: impl Fn(usize) -> usize,
) -> L0Rule {
    match rule {
        L0Rule::Assume(i) => L0Rule::Assume(*i),
        L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
        L0Rule::ConstZero => L0Rule::ConstZero,
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
        L0Rule::AddNonNeg(a, b) => L0Rule::AddNonNeg(step(*a), step(*b)),
        L0Rule::MulNonNeg(a, b) => L0Rule::MulNonNeg(step(*a), step(*b)),
        L0Rule::MulPos(a, b) => L0Rule::MulPos(step(*a), step(*b)),
        L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(step(*a)),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.clone(),
            base: base.map(&step),
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, id)| (h.clone(), step(*id)))
                .collect(),
        },
        L0Rule::InvertPos(a) => L0Rule::InvertPos(step(*a)),
        L0Rule::InvertNeg(a) => L0Rule::InvertNeg(step(*a)),
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: step(*product_step),
            pos_factor_step: step(*pos_factor_step),
            quotient: quotient.clone(),
        },
        L0Rule::NonNegSquareDiff {
            lhs_nonneg,
            rhs_nonneg,
            sq_diff,
        } => L0Rule::NonNegSquareDiff {
            lhs_nonneg: step(*lhs_nonneg),
            rhs_nonneg: step(*rhs_nonneg),
            sq_diff: step(*sq_diff),
        },
        L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(root(*i)),
        L0Rule::RadicalEq(i) => L0Rule::RadicalEq(root(*i)),
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::Expr;

    #[test]
    fn references_use_distinct_index_spaces() {
        use L0Rule::*;
        for (before, after) in [
            (Assume(1), Assume(1)),
            (RadicalEq(1), RadicalEq(4)),
            (RadicalNonNeg(1), RadicalNonNeg(4)),
            (AddNonNeg(0, 1), AddNonNeg(10, 11)),
        ] {
            assert_eq!(shift_with_roots(&before, 10, 3), after);
        }
        let identity = |a, b| PolyIdentity {
            target: Expr::int(0),
            base: Some(a),
            ideal_terms: vec![(Expr::int(1), b)],
        };
        assert_eq!(remap_rule(&identity(0, 1), &[7, 2]), identity(7, 2));
    }
}
