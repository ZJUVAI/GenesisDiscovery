use algebra::*;
use expr::{Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
type Result = std::result::Result<(), Box<dyn std::error::Error>>;
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

#[test]
fn check_division_and_square_factors() -> Result {
    let l = PolyLimits::default();
    let poly = |s: &str| -> std::result::Result<Poly, Box<dyn std::error::Error>> {
        Ok(Poly::from_expr(&parse(s)?, l)?)
    };
    for (a, b) in [("x^4-y^4+x", "x-y"), ("x^3-1", "x^2+2"), ("x*y-1", "x+y")] {
        let (p, d) = (poly(a)?, poly(b)?);
        let (f, r) = divide(&p, &d, l).ok_or("division")?;
        assert_eq!(f.mul(&d, l)?.add(&r, l)?, p)
    }
    let p = poly("(x-1)^4*(x+2)^2")?;
    let (f, r) = square_factor(&p, "x", l).ok_or("factor")?;
    assert_eq!(f.pow(2, l)?.mul(&r, l)?, p);
    assert!(divide(&p, &Poly::zero(), l).is_none());
    Ok(())
}

#[test]
fn exact_rank_and_semidefinite_boundary() -> Result {
    let l = PolyLimits::default();
    let a = vec![vec![q(1), q(-2)], vec![q(-2), q(4)]];
    assert_eq!(rank(a.clone()), Some(1));
    assert_eq!(
        rational_nullspace_basis(a.clone(), 2)
            .ok_or("nullspace")?
            .len(),
        1
    );
    assert!(rational_nullspace_basis(a.clone(), 3).is_none());
    let b = [Poly::var("x"), Poly::var("y")];
    assert_eq!(rational_ldlt_polys(&a, &b, l).ok_or("LDL")?.len(), 1);
    let mut a = a;
    a[1][1] -= Q::new(1.into(), 1_000_000_000.into());
    assert!(rational_ldlt_polys(&a, &b, l).is_none());
    assert!(rational_ldlt_polys(&a, &[], l).is_none());
    Ok(())
}

#[test]
fn bernstein_identity_on_nonunit_box() -> Result {
    let l = PolyLimits::default();
    let p = Poly::from_expr(&parse("x^2*y+2*y+x")?, l)?;
    let axes = [("x".into(), q(-2), q(3)), ("y".into(), q(1), q(4))];
    let terms = bernstein(&p, &axes).ok_or("box")?;
    let mut sum = Poly::zero();
    for (c, k) in terms {
        let mut term = Poly::constant(c);
        for (i, (v, a, b)) in axes.iter().enumerate() {
            let x = Poly::var(v);
            term = term
                .mul(&x.sub(&Poly::constant(a.clone()), l)?.pow(k[i], l)?, l)?
                .mul(
                    &Poly::constant(b.clone())
                        .sub(&x, l)?
                        .pow([2, 1][i] - k[i], l)?,
                    l,
                )?;
        }
        sum = sum.add(&term, l)?;
    }
    assert_eq!(sum, p);
    Ok(())
}

#[test]
fn a_canceled_denominator_still_excludes_its_roots() -> Result {
    let e = parse("(x^2-1)/(x-1)")?;
    let lim = PolyLimits::default();
    let view = RationalView::from_expr(&e, lim).ok_or("view")?;
    assert_eq!(view.denominator, Poly::one());
    assert_eq!(view.numerator, Poly::from_expr(&parse("x+1")?, lim)?);
    assert!(
        view.requirements
            .contains(&expr::Requirement::Nonzero(parse("x-1")?))
    );
    assert!(RationalView::from_expr(&parse("x/(x-x)")?, lim).is_none());
    Ok(())
}

#[test]
fn the_sturm_split_tracks_a_stationary_point() -> Result {
    let p = Poly::from_expr(&parse("x^3-6*x+1")?, PolyLimits::default())?;
    let x = critical_split(&p, "x", &q(0), &q(2)).ok_or("split")?;
    assert!(x > Q::new(13.into(), 10.into()) && x < Q::new(15.into(), 10.into()));
    assert!(critical_split(&p, "x", &q(2), &q(3)).is_none());
    Ok(())
}

#[test]
fn irrational_gram_matrix_and_zero_pivots() -> Result {
    use expr::Algebraic;
    use std::cmp::Ordering;
    let one = Algebraic::rational(q(1)).ok_or("one")?;
    let zero = Algebraic::rational(q(0)).ok_or("zero")?;
    let two = Algebraic::rational(q(2)).ok_or("two")?;
    let r = two.root(2).ok_or("root")?;
    let a = vec![vec![one.clone(), r.clone()], vec![r.clone(), two.clone()]];
    let result = algebraic_ldlt(&a).ok_or("singular algebraic PSD")?;
    assert_eq!(result.diagonal[1].sign(), Some(Ordering::Equal));
    assert_eq!(result.lower[1][0].compare(&r), Some(Ordering::Equal));
    assert!(algebraic_ldlt(&[vec![zero, one.clone()], vec![one, two]]).is_none());
    Ok(())
}
