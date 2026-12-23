//! Check the result against rational arithmetic and polynomial identities.
use expr::Algebraic;
use num_rational::BigRational as Q;
use std::cmp::Ordering;
fn q(x: i64) -> Q {
    Q::from_integer(x.into())
}

#[test]
fn rational_embedding_preserves_field_operations() -> Result<(), &'static str> {
    for i in -3..=3 {
        for j in -3..=3 {
            let a = Algebraic::rational(q(i)).ok_or("left")?;
            let b = Algebraic::rational(q(j)).ok_or("right")?;
            for (r, expected) in [
                (a.mul(&b), q(i * j)),
                (a.add(&b), q(i + j)),
                (a.sub(&b), q(i - j)),
            ] {
                assert_eq!(
                    r.ok_or("arithmetic")?
                        .compare(&Algebraic::rational(expected).ok_or("rational")?),
                    Some(Ordering::Equal)
                );
            }
            assert_eq!(a.compare(&b), Some(i.cmp(&j)));
            if j == 0 {
                assert!(a.div(&b).is_none());
            } else {
                assert_eq!(
                    a.div(&b)
                        .ok_or("quotient")?
                        .compare(&Algebraic::rational(q(i) / q(j)).ok_or("fraction")?),
                    Some(Ordering::Equal)
                );
            }
        }
    }
    Ok(())
}

#[test]
fn mixed_degree_isolating_intervals_contain_the_right_root() -> Result<(), &'static str> {
    let a = Algebraic::isolate(vec![q(-2), q(0), q(1)], q(1), q(2)).ok_or("square root")?;
    let b = Algebraic::isolate(vec![q(-2), q(0), q(0), q(1)], q(1), q(2)).ok_or("cube root")?;
    // (sqrt(2) * cbrt(2))^6 = 32. Check both operand orders.
    for product in [a.mul(&b), b.mul(&a)] {
        let mut x = product.ok_or("mixed product")?;
        for _ in 0..16 {
            x.refine().ok_or("refine")?;
        }
        assert!(x.interval().lo() > &q(1));
        assert!(x.interval().lo().pow(6) <= q(32));
        assert!(x.interval().hi().pow(6) >= q(32));
    }
    let mut p = vec![q(0); 26];
    p[0] = q(-2);
    p[25] = q(1);
    assert!(Algebraic::isolate(p, q(1), q(2)).is_none());
    Ok(())
}

#[test]
fn scalar_pool_shares_syntax_without_canceling_undefined_terms()
-> Result<(), Box<dyn std::error::Error>> {
    use expr::{ExpressionPool, PolyLimits, Shape};
    let mut pool = ExpressionPool::new(PolyLimits::default());
    let e = expr::parse("(x+y)*(x+y)")?;
    let a = pool
        .polynomial(&e, Shape::Scalar)
        .ok()
        .flatten()
        .ok_or("first")?;
    let b = pool
        .polynomial(&e, Shape::Scalar)
        .ok()
        .flatten()
        .ok_or("second")?;
    assert!(std::sync::Arc::ptr_eq(&a, &b));
    assert_eq!(pool.unique_nodes(), 4);
    assert!(pool.polynomial(&e, Shape::Matrix(2, 2)).is_err());
    assert!(
        pool.polynomial(&expr::parse("x/x")?, Shape::Scalar)
            .is_ok_and(|v| v.is_none())
    );
    Ok(())
}
