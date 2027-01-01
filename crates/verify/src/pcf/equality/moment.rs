//! Integration by parts on the unit interval. See tools/v7/replay/README.md.
use super::*;
type Function = [Vec<i64>; 2];
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Moment {
    pub phi: Function,
    pub weight: Function,
    pub h: Function,
    pub j: Function,
    pub primitive: Function,
    pub epsilon: i8,
    pub radius: [i64; 2],
    pub slope: [i64; 2],
    pub beta: [i64; 2],
    pub u: [i64; 2],
    pub v: [i64; 2],
    pub power: u8,
}
fn scalar([a, b]: [i64; 2]) -> Option<R> {
    (b > 0).then(|| R::new(a.into(), b.into()))
}
// Coefficients of (1+z)^8 P(z/(1+z)). Positive endpoints exclude endpoint poles.
fn positive(p: &UniPoly, strict: bool) -> Option<()> {
    if p.degree() > 8 {
        return None;
    }
    let mut c = vec![R::zero(); 9];
    for (i, a) in p.coeffs.iter().enumerate() {
        let mut k = 1;
        for j in 0..=8 - i {
            c[i + j] += a * rat(k);
            k = k * (8 - i - j) as i64 / (j + 1) as i64;
        }
    }
    (c.iter().all(|x| !x.is_negative()) && (!strict || (!c[0].is_zero() && !c[8].is_zero())))
        .then_some(())
}
fn value(f: &Function, x: &R) -> (R, R) {
    let [(a, b), (c, d)] = f.each_ref().map(|p| {
        p.iter().rev().fold((R::zero(), R::zero()), |(y, dy), &v| {
            (&y * x + rat(v), dy * x + y)
        })
    });
    (&a / &c, (b * &c - a * d) / (&c * &c))
}
impl Moment {
    pub(super) fn check(&self, row: &Formula) -> Option<()> {
        let p = row.fraction()?;
        if p.b.degree() != 1 || p.a.degree() > 2 {
            return None;
        }
        let t = &p.b.coeffs[1];
        let d = &p.b0;
        let c = p.a.coeffs.get(2).cloned().unwrap_or_default();
        let k = p.a.coeffs.get(1).cloned().unwrap_or_default();
        let r = p.a.eval_i64(0);
        let radius = scalar(self.radius)?;
        let l = scalar(self.slope)?;
        if l <= c.abs() * &radius || !radius.is_positive() || p.b.eval_i64(1) < l {
            return None;
        }
        // Two possible induction cones. The intercept matters for slow limits.
        let mut cone = false;
        for offset in [0, 1] {
            let lower = UniPoly::from_i64(&[offset, 1]).scale(&l);
            let diff = p.b.sub(&lower);
            let test = diff.mul(&lower.shift(-1).ok()?).ok()?.add(&p.a);
            if p.b.eval_i64(1) >= lower.eval_i64(1)
                && !diff.shift(2).ok()?.coeffs.iter().any(Signed::is_negative)
                && !test.shift(2).ok()?.coeffs.iter().any(Signed::is_negative)
            {
                cone = true
            }
        }
        if !cone {
            return None;
        }
        for [a, b] in [&self.phi, &self.weight, &self.h, &self.j, &self.primitive] {
            if a.len() > 5 || b.len() > 5 {
                return None;
            }
            positive(&UniPoly::from_i64(b), true)?;
        }
        for f in [&self.phi, &self.weight] {
            let a = UniPoly::from_i64(&f[0]);
            if a.is_zero() {
                return None;
            }
            positive(&a, false)?;
        }
        positive(
            &UniPoly::from_i64(&self.phi[1])
                .scale(&radius)
                .sub(&UniPoly::from_i64(&self.phi[0])),
            false,
        )?;
        let beta = scalar(self.beta)?;
        let eps = rat(self.epsilon.into());
        let [u, v] = [self.u, self.v].map(|[a, b]| [rat(a), rat(b)]);
        let mass = match (row.0, self.epsilon) {
            (Constant::E, -1 | 1) if beta.is_zero() => R::zero(),
            (Constant::Pi, 0) => &beta / rat(4),
            (Constant::Ln2, 0) => {
                if !(1..=60).contains(&self.power) {
                    return None;
                }
                for f in [&u, &v] {
                    if !f[0].is_positive() || !(&f[0] + &f[1]).is_positive() {
                        return None;
                    }
                }
                if (&u[0] + &u[1]) * &v[0] != rat(1_i64 << self.power) * &u[0] * (&v[0] + &v[1]) {
                    return None;
                }
                &beta * rat(self.power.into())
            }
            _ => return None,
        };
        // Clearing denominators gives polynomials of degree at most 28.
        for i in 0..=32 {
            let x = rat(i) / rat(32);
            let (a, b) = value(&self.phi, &x);
            let w = value(&self.weight, &x).0;
            let (h, dh) = value(&self.h, &x);
            let (j, dj) = value(&self.j, &x);
            let (f, df) = value(&self.primitive, &x);
            let extra = match row.0 {
                Constant::Pi => &beta / (R::one() + &x * &x),
                Constant::Ln2 => {
                    &beta * (&u[1] / (&u[0] + &x * &u[1]) - &v[1] / (&v[0] + &x * &v[1]))
                }
                _ => R::zero(),
            };
            if (i == 0 || i == 32) && !a.is_zero() && (!h.is_zero() || !j.is_zero()) {
                return None;
            }
            if df + &eps * f + extra != w
                || &b * &h != (R::one() - t * &a - &c * &a * &a) * &w
                || &b * &j + &a * (dh + &eps * h) != -(d * &a + (&c + &k) * &a * &a) * &w
                || -b * &j + &a * (dj + &eps * j) != -&r * &a * &a * w
            {
                return None;
            }
        }
        let [(g0, f0), (g1, f1)] = [rat(0), rat(1)].map(|x| {
            (
                value(&self.h, &x).0 + value(&self.j, &x).0,
                value(&self.primitive, &x).0,
            )
        });
        let target = match self.epsilon {
            1 => [-g1, g0, f1, -f0],
            -1 => [g0, -g1, -f0, f1],
            _ => [rat(0), g0 - g1, mass, f1 - f0],
        };
        proportional(target, row.3.map(rat)).then_some(())
    }
}
