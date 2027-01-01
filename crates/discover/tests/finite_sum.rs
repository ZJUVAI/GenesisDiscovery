use discover::{
    Result,
    generalize::finite_sum::{lift, search, transforms},
};
use verify::finite_sum::{Goal, transform::check};

#[test]
fn boundary_is_required_after_the_initial_values() -> Result<()> {
    for (a, b, c, z) in [(1, 1, 0, -1), (2, 2, 0, 1), (3, 0, 0, 1), (1, 1, 1, 2)] {
        let g = Goal { a, b, c, z };
        let (mut law, mut p) = search(g, 3, 4).ok_or("fit")?;
        assert_eq!(g.check(&law, &p), Some(()));
        let saved = p.clone();
        p.boundary[0].resize(32, 0.into());
        p.boundary[0][31] = 1.into();
        assert_eq!(g.check(&law, &p), None);
        law.coefficients[0][0] = 0.into();
        assert_eq!(g.check(&law, &saved), None);
    }
    Ok(())
}

#[test]
fn matching_one_specialization_does_not_prove_a_change_of_variable() -> Result<()> {
    let a = ([2, 0, 0], lift([2, 0, 0], 5).ok_or("square")?);
    let b = ([1, 1, 0], lift([1, 1, 0], 5).ok_or("shift")?);
    let maps = transforms(&a, &b);
    assert!(maps.contains(&[0, 1, 1, -1, 1]));
    assert_eq!(check(&a, &b, [0, 1, 1, -1, 1]), Some(()));
    assert_eq!(check(&a, &b, [1, -1, 0, 1, 1]), None);
    assert_eq!(check(&a, &b, [0, 0, 0, 0, 1]), None);
    let mut wrong = a.1.clone();
    wrong.nodes.pop();
    assert_eq!(wrong.check(a.0), None);
    Ok(())
}
