use algebra::{
    extension::{Element, Extension, Join},
    field::{Field, OrderedField, Ring},
};
use expr::objects::Gram;
use num_rational::BigRational as Q;
use prover::gram;
use verify::logic::Rule;
type Test = Result<(), Box<dyn std::error::Error>>;
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn root(n: i64) -> Vec<Q> {
    vec![q(-n), q(0), q(1)]
}
#[test]
fn common_embedding_and_compiled_matrix() -> Test {
    let a = Extension::new(root(2), q(1), q(2)).ok_or("a")?;
    let b = Extension::new(root(3), q(1), q(2)).ok_or("b")?;
    let c = Join::new(&a, &b).ok_or("join")?;
    let u = c.embed(&a.generator().ok_or("alpha")?).ok_or("u")?;
    let v = c.embed(&b.generator().ok_or("beta")?).ok_or("v")?;
    for (x, k) in [(&u, 2), (&v, 3)] {
        assert!(x.signum().ok_or("sign")?.is_gt());
        assert!(
            x.times(x)
                .ok_or("square")?
                .minus(&Element::integer(k).ok_or("integer")?)
                .ok_or("diff")?
                .zero_test()
                .ok_or("zero")?
        )
    }
    let r = c.field.root();
    let mut claim = Gram {
        polynomial: r.polynomial().to_vec(),
        lo: r.interval().lo().clone(),
        hi: r.interval().hi().clone(),
        entries: vec![
            vec![u.coefficients().to_vec(), vec![q(1)]],
            vec![vec![q(1)], v.coefficients().to_vec()],
        ],
    };
    let proof = gram::prove(&claim, &Default::default(), &Default::default()).ok_or("gram")?;
    assert!(proof.nodes.iter().any(|n| matches!(n.rule, Rule::L0(_))));
    assert_eq!(proof.check_source(&claim), Some(()));
    claim.entries[1][1] = vec![q(-1)];
    assert!(proof.check_source(&claim).is_none());
    assert!(gram::prove(&claim, &Default::default(), &Default::default()).is_none());
    Ok(())
}
#[test]
fn inverse_at_selected_root_and_zero_pivot() -> Test {
    let f = vec![q(0), q(-2), q(0), q(1)];
    let k = Extension::new(f.clone(), q(1), q(2)).ok_or("field")?;
    let x = k.generator().ok_or("generator")?;
    let one = Element::integer(1).ok_or("one")?;
    let inv = one.quotient(&x).ok_or("inverse")?;
    assert_eq!(
        inv.times(&x)
            .ok_or("product")?
            .minus(&one)
            .ok_or("difference")?
            .zero_test(),
        Some(true)
    );
    let mut p = Gram {
        polynomial: f,
        lo: q(1),
        hi: q(2),
        entries: vec![vec![vec![q(0)], vec![]], vec![vec![], vec![q(0), q(1)]]],
    };
    let c = gram::prove(&p, &Default::default(), &Default::default()).ok_or("singular PSD")?;
    p.lo = q(-2);
    p.hi = q(-1);
    assert!(c.check_source(&p).is_none());
    p.entries[1][0] = vec![q(1)];
    assert!(gram::prove(&p, &Default::default(), &Default::default()).is_none());
    Ok(())
}

#[test]
fn join_repeated_factors_and_close_rational_roots() -> Test {
    // x^2 (8x - 1) and y^2 both select zero.
    let a =
        Extension::new(vec![q(0), q(0), q(-1), q(8)], -q(1) / q(16), q(1) / q(16)).ok_or("a")?;
    let b = Extension::new(root(0), q(-1), q(1)).ok_or("b")?;
    let join = Join::new(&a, &b).ok_or("join")?;
    for field in [a, b] {
        let x = join
            .embed(&field.generator().ok_or("generator")?)
            .ok_or("image")?;
        assert!(x.zero_test().ok_or("zero")?);
    }
    Ok(())
}
