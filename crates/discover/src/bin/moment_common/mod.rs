use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::One;
pub(super) fn rows(n: usize, a: usize) -> Vec<Vec<Q>> {
    let mut c = Z::one();
    (0..=n)
        .map(|k| {
            if k != 0 {
                c = &c * (n + 1 - k) / k;
            }
            let mut x = c.pow(a as u32);
            (0..a)
                .map(|_| {
                    let t = Q::from_integer(x.clone());
                    x *= k;
                    t
                })
                .collect()
        })
        .collect()
}
