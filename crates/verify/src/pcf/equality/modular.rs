//! Quadratic pullbacks of the normal form of the Legendre equation.
//! See tools/v7/revision/ANALYSIS.md for the limit and summation lemmas.
use super::*;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Modular {
    pub power: u32,
    pub slope: i64,
    pub intercept: i64,
    pub numerator: i64,
}

// Elements a + b z modulo z² - S z + R. No divisions at sample points.
type Pair = (I, I);
fn add(x: &Pair, y: &Pair) -> Pair {
    (&x.0 + &y.0, &x.1 + &y.1)
}
fn sub(x: &Pair, y: &Pair) -> Pair {
    (&x.0 - &y.0, &x.1 - &y.1)
}
fn scale(x: &Pair, k: i64) -> Pair {
    (&x.0 * k, &x.1 * k)
}
fn identity(n: u32, u: i64) -> bool {
    let derivative =
        |t: i64, j: u32| -> I { I::from(t).pow(n - j) * ((n - j + 1)..=n).product::<u32>() };
    let r = derivative(u, 0);
    let s = I::one() + &r - derivative(1 - u, 0);
    let mul = |x: &Pair, y: &Pair| {
        let k = &x.1 * &y.1;
        (&x.0 * &y.0 - &r * &k, &x.0 * &y.1 + &x.1 * &y.0 + &s * k)
    };
    let sq = |x: &Pair| mul(x, x);
    let one = (I::one(), I::zero());
    let z = (I::zero(), I::one());
    let d = (-&s, I::from(2));
    let term = |j: u32| {
        let v = derivative(u, j);
        let sign = if j % 2 == 1 { 1i64 } else { -1 };
        (-&v, v + derivative(1 - u, j) * sign)
    };
    let a = term(1);
    let v = term(2);
    let ad = mul(&a, &d);
    let d2 = sq(&d);
    let b = sub(
        &add(
            &mul(&v, &d2),
            &scale(&mul(&(a.1.clone(), I::zero()), &ad), 2),
        ),
        &scale(&sq(&a), 2),
    );
    let c = add(
        &mul(&term(3), &sq(&d2)),
        &add(
            &scale(&mul(&(v.1.clone(), I::zero()), &mul(&ad, &d2)), 3),
            &sub(
                &scale(&mul(&(a.1.clone(), I::zero()), &mul(&b, &d)), 3),
                &scale(&mul(&a, &b), 6),
            ),
        ),
    );
    let h = mul(&z, &sub(&one, &z));
    let numerator = add(
        &mul(&mul(&sq(&sq(&a)), &d2), &sub(&one, &h)),
        &mul(&sub(&scale(&mul(&a, &c), 2), &scale(&sq(&b), 3)), &sq(&h)),
    );
    // The common factor 4D^4 cancels between conjugate roots.
    let denominator = mul(&sq(&a), &sq(&h));
    numerator.0 * denominator.1 == numerator.1 * denominator.0
}

impl Modular {
    pub(super) fn check(&self, row: &Formula) -> Option<()> {
        let n = self.power;
        if row.0 != Constant::Pi
            || !(3..=8).contains(&n)
            || [self.slope, self.intercept, self.numerator]
                .iter()
                .any(|x| !(1..=1024).contains(x))
        {
            return None;
        }
        let [p, q, j] = [self.slope, self.intercept, self.numerator].map(rat);
        let r = R::one() / rat(1 << n);
        let t = rat(2 * n as i64) * &r;
        let delta = R::one() - rat(4) * &r;
        let h = rat((4 * n * (n - 1)) as i64) * &r - rat(2) * &t * &t;
        if &p * &p != &j * &j * rat((n - 1) as i64) * &delta
            || (&p - &q) * &delta * &t * &t != &p * &r * h
        {
            return None;
        }
        // After reduction, the determinant has degree <= 21n in u.
        if !(0..=21 * n).all(|u| identity(n, u.into())) {
            return None;
        }
        let z = UniPoly::from_i64(&[0, 1]);
        let cube = |f: &UniPoly| f.mul(f).ok()?.mul(f).ok();
        let u = cube(&UniPoly::from_i64(&[-1, 2]))?
            .mul(&UniPoly::from_coeffs(vec![q.clone(), p.clone()]))
            .ok()?;
        let v = cube(&z)?
            .scale(&rat(1 << (n + 1)))
            .mul(&UniPoly::from_coeffs(vec![&q - &p, p.clone()]))
            .ok()?;
        let f = row.fraction()?;
        if f.b != u.add(&v).shift(1).ok()? || f.a != u.shift(1).ok()?.mul(&v).ok()?.neg() {
            return None;
        }
        proportional([rat(0), (&p + &q) * &j, -q, j], row.3.map(rat)).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn pullback_is_an_identity_only_for_valid_parameters() {
        assert!((0..=168).all(|u| identity(8, u) && identity(4, u)));
        assert!(!identity(6, 3));
    }
}
