//! Rational summation certificates. Each kernel has a fixed lattice,
//! order of differentiation, initial partial fractions and growth bound.
use super::*;
#[derive(Serialize, Deserialize, Clone, Copy, Debug)]
pub enum Kernel {
    Integer,
    IntegerDerivative,
    Half,
    HalfDerivative,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Sum {
    pub kernel: Kernel,
    /// Coefficients of n^i t^j. Total degree at most three.
    pub poly: [[i64; 4]; 4],
}

impl Sum {
    pub(super) fn check(&self, row: &Formula) -> Option<()> {
        use Kernel::*;
        let pcf = row.fraction()?;
        // (weight, growth lower bound, sum at 0, rational deficit at 1)
        let (p, l, mass, deficit) = match (row.0, self.kernel) {
            (Constant::Zeta2, Integer) => (2, 2, 1, 5),
            (Constant::Zeta3, IntegerDerivative) => (3, 2, 1, 6),
            (Constant::Zeta3, Half) => (3, 3, 7, 12),
            (Constant::Zeta3, HalfDerivative) => (3, 2, 7, 8),
            _ => return None,
        };
        let step0 = match self.kernel {
            Integer => 3,
            IntegerDerivative => 5,
            Half => 2,
            HalfDerivative => 1,
        };
        if pcf.b.degree() != p
            || pcf.b0 != rat(step0)
            || pcf.a.degree() != 2 * p
            || pcf.a.coeffs[..2 * p].iter().any(|v| !v.is_zero())
            || !proportional([0, deficit, mass, 0].map(rat), row.3.map(rat))
        {
            return None;
        }
        let b = &pcf.a.coeffs[2 * p];
        // U(2)/U(1), then induction on N >= 2.
        let mut monomial = vec![0; p + 1];
        monomial[p] = 1;
        let power = UniPoly::from_i64(&monomial);
        if pcf.b.eval_i64(1) + b / &pcf.b0 < rat(l) * power.eval_i64(2) {
            return None;
        }
        let bound = pcf
            .b
            .sub(&power.shift(1).ok()?.scale(&rat(l)))
            .add(&power.scale(&(b.clone().min(rat(0)) / rat(l))));
        if bound.shift(2).ok()?.coeffs.iter().any(Signed::is_negative) {
            return None;
        }
        if !matches!(self.kernel, Half) && self.poly[0][3] != 0 {
            return None;
        }
        for (i, line) in self.poly.iter().enumerate() {
            if line.iter().enumerate().any(|(j, &v)| i + j > 3 && v != 0) {
                return None;
            }
        }
        // After multiplying by all denominators, each variable has degree < 32.
        for i in 0..=32 {
            let n = rat(i);
            let one = rat(1);
            let two = rat(2);
            let half = &one / &two;
            let a = pcf.b.eval_i64(i + 1);
            let g = |x: &R| {
                self.poly
                    .iter()
                    .rev()
                    .fold(rat(0), |s, r| s * &n + UniPoly::from_i64(r).eval(x))
            };
            for j in 40..=72 {
                let t = rat(j);
                let step = |u: &R, v: &R| {
                    let h = v + u + &one;
                    match self.kernel {
                        Integer => -(u + &one) * (v - u - &one) / h.pow(2),
                        IntegerDerivative => ((v - u - &one) / h).pow(2),
                        Half => (v + u + &half) / h.pow(3),
                        HalfDerivative => ((v + u / &two) / h).pow(2),
                    }
                };
                let h = &t + &n + &one;
                let shift = match self.kernel {
                    Integer | IntegerDerivative => {
                        t.pow(p as i32 + 1) / ((&t - &n).pow(p as i32 - 1) * h.pow(2))
                    }
                    Half => (&t + &n + &half) / (&t + &half) * (&t / &h).pow(3),
                    HalfDerivative => {
                        ((&t + &n / &two) * (&t + (&n + &one) / &two) / ((&t + &half) * &h)).pow(2)
                    }
                };
                let flux = |v: &R| {
                    g(v) * match self.kernel {
                        Integer | IntegerDerivative => step(&n, v),
                        Half => (v - &half) / (v + &n + &one).pow(3),
                        HalfDerivative => ((v - &half) / (v + &n + &one)).pow(2),
                    }
                };
                let gamma = |v: &R| {
                    if matches!(self.kernel, Half) {
                        &two * v.pow(2)
                    } else {
                        one.clone()
                    }
                };
                let s = step(&n, &t);
                let lhs =
                    (&n + &two).pow(p as i32) * gamma(&(&n + &two)) * &s * step(&(&n + &one), &t)
                        - &a * &s
                        - b * (&n + &one).pow(p as i32) / gamma(&(&n + &one));
                if lhs != shift * flux(&(&t + &one)) - flux(&t) {
                    return None;
                }
            }
        }
        Some(())
    }
}
