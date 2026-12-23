use expr::{Expr, Poly, PolyError, PolyLimits};

#[test]
fn constant_powers_have_a_size_budget_even_at_degree_zero() {
    let lim = PolyLimits::default();
    assert_eq!(
        Poly::from_i64(2).pow(u32::MAX, lim),
        Err(PolyError::PowerLimitExceeded)
    );
    assert_eq!(
        Poly::from_i64(-1).pow(u32::MAX, lim),
        Ok(Poly::from_i64(-1))
    );
    for q in [Expr::int(2), Expr::mk_div(Expr::int(1), Expr::int(2))] {
        let power = |x| Expr::mk_pow(x, Expr::int(256));
        let small = power(q);
        assert!(small.eval_rational(&Default::default()).is_ok());
        assert!(small.eval_interval(&Default::default(), 64).is_ok());
        let big = power(power(small));
        assert!(big.eval_rational(&Default::default()).is_err());
        assert!(big.eval_interval(&Default::default(), 64).is_err());
        assert!(matches!(
            Poly::rational_from_expr(&big, lim),
            Err(PolyError::PowerLimitExceeded)
        ));
    }
}
