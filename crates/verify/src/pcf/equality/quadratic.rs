//! Adjoint integrals and finite sums for quadratic recurrences.
use super::*;
#[derive(Serialize, Deserialize, Clone, Debug)]
pub enum Quadratic {
    Log { scale: i64, cyclotomic: u8 },
    Elliptic { pullback: Vec<i64> },
    Binomial { flux: [[i64; 4]; 4] },
}
impl Quadratic {
    pub(super) fn check(&self, row: &Formula) -> Option<()> {
        let p = row.fraction()?;
        if p.b.degree() != 2 || p.a.degree() != 4 || p.a.coeffs[..3].iter().any(|v| !v.is_zero()) {
            return None;
        }
        let a = &p.b.coeffs;
        let b = p.a.neg().coeffs;
        if let Self::Binomial { flux } = self {
            if row.0 != Constant::Zeta2 || !b[3].is_zero() || a[0] != rat(2) {
                return None;
            }
            // Divide the telescoping identity by the deformed summand.
            // Multiply by N^3(N-1) to get a bivariate polynomial of degree <= 8 per variable.
            for i in 2..=11 {
                let n = rat(i);
                let g = |t: &R| {
                    flux.iter()
                        .rev()
                        .fold(rat(0), |s, r| s * &n + UniPoly::from_i64(r).eval(t))
                };
                for j in 0..=9 {
                    let t = rat(j);
                    let u = &n - &t;
                    let left = n.pow(5) * (&n - rat(1))
                        - p.b.eval_i64(i - 1) * (&n - rat(1)) * u.pow(3)
                        + &b[4] * (&u * (&u - rat(1))).pow(3);
                    if left != u.pow(3) * g(&(&t + rat(1))) - t.pow(3) * g(&t) {
                        return None;
                    }
                }
            }
            return proportional([0, 12, 3, 0].map(rat), row.3.map(rat)).then_some(());
        }
        // Require positive nondecreasing q_n and increasing r_n/q_n.
        let one = UniPoly::one();
        let h = UniPoly::from_coeffs(vec![rat(0), b[3].clone(), b[4].clone()]);
        if a[0] < rat(1)
            || !h.is_positive_from(1)
            || p.b
                .sub(&h)
                .sub(&UniPoly::from_i64(&[1, 2, 1]))
                .shift(1)
                .ok()?
                .coeffs
                .iter()
                .any(Signed::is_negative)
        {
            return None;
        }
        // D y'' + E y' + G y applied to the ordinary generating function.
        let d = UniPoly::from_coeffs(vec![rat(0), rat(1), -&a[2], b[4].clone()]);
        let e = UniPoly::from_coeffs(vec![rat(1), -&a[2] - &a[1], rat(3) * &b[4] + &b[3]]);
        let g = UniPoly::from_coeffs(vec![-&a[0], &b[4] + &b[3]]);
        let mass = match (self, row.0) {
            (Self::Log { scale, cyclotomic }, Constant::Zeta2) => {
                let k = rat(*scale);
                if k <= rat(1) {
                    return None;
                }
                let f = UniPoly::from_i64(&[1, -1]);
                let delta = one.sub(&UniPoly::from_i64(&[0, 1]).scale(&k));
                if d != f.mul(&delta).ok()?.mul(&UniPoly::from_i64(&[0, 1])).ok()?
                    || e != f
                        .mul(&one.sub(&UniPoly::from_i64(&[0, 1]).scale(&(rat(5) * &k / rat(2)))))
                        .ok()?
                    || g != f.scale(&(-&k / rat(2)))
                {
                    return None;
                }
                // 1 + (2-4/k)u + u² in the transformed logarithm.
                let middle = rat(2) - rat(4) / k;
                match cyclotomic {
                    3 if middle == rat(1) => rat(1) / rat(3),
                    4 if middle.is_zero() => rat(3) / rat(4),
                    _ => return None,
                }
            }
            (Self::Elliptic { pullback }, Constant::Catalan) => {
                if pullback.len() != 3
                    || d != UniPoly::from_i64(&[0, 1, -3, 2])
                    || e != UniPoly::from_i64(&[1, -6, 6])
                {
                    return None;
                }
                let z = UniPoly::from_i64(pullback);
                if !z.eval_i64(0).is_zero()
                    || z.eval(&(rat(1) / rat(2))) != rat(1)
                    || z.coeffs.len() != 3
                    || &z.coeffs[1] + &z.coeffs[2] != rat(0)
                {
                    return None;
                }
                for v in [z.clone(), one.sub(&z)] {
                    let dv = UniPoly::from_coeffs(vec![v.coeffs[1].clone(), rat(2) * &v.coeffs[2]]);
                    let dd = rat(2) * &v.coeffs[2];
                    let base = v.mul(&one.sub(&v)).ok()?;
                    let lead = d.mul(&dv).ok()?.mul(&dv).ok()?;
                    if lead.mul(&one.sub(&v.scale(&rat(2)))).ok()?
                        != base.mul(&d.scale(&dd).add(&e.mul(&dv).ok()?)).ok()?
                        || lead != base.mul(&g.scale(&rat(-4))).ok()?
                    {
                        return None;
                    }
                }
                rat(2)
            }
            _ => return None,
        };
        proportional([rat(0), rat(1), mass, rat(0)], row.3.map(rat)).then_some(())
    }
}
