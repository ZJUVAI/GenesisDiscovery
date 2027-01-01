//! Exact replay for geometric and binomial moment series.
//! See tools/v8/README.md and tools/v9/README.md for the analytic rules.
use crate::UniPoly as P;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

fn int(n: i64) -> Q {
    Q::from_integer(n.into())
}
fn small(x: &Q) -> bool {
    x.denom().is_positive() && x.numer().bits().max(x.denom().bits()) <= 256
}
fn bounded(p: &P, degree: usize) -> bool {
    p.coeffs.len() <= degree + 1
        && p.coeffs.iter().all(small)
        && p.coeffs.last().is_none_or(|v| !v.is_zero())
}
/// A denominator can change sign between two consecutive indices.
/// Check the finite prefix exactly, then prove the entire remaining tail.
pub fn regular(p: &P) -> bool {
    bounded(p, 16)
        && (p.is_nonzero_from(0)
            || ((0..16).all(|m| !p.eval_i64(m).is_zero()) && p.is_nonzero_from(16)))
}

fn derivative(p: &P) -> P {
    P::from_coeffs(
        p.coeffs
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, c)| c * int(i as i64))
            .collect(),
    )
}
// Multiply by (1+y)^n after x=y/(1+y). Check both endpoints separately.
fn positive(p: &P) -> bool {
    p.eval_i64(1).is_positive() && positive_before_one(p)
}
// The constant term is positive. All coefficients after substitution
// are nonnegative. Thus g(t)>0 on [0,1), including the case g(1)=0.
fn positive_before_one(p: &P) -> bool {
    if p.eval_i64(0) <= Q::zero() {
        return false;
    }
    let mut v = vec![Q::zero(); p.degree() + 1];
    for (i, c) in p.coeffs.iter().enumerate() {
        let mut k = 1;
        for j in 0..=p.degree() - i {
            v[i + j] += c * int(k);
            k = k * (p.degree() - i - j) as i64 / (j + 1) as i64;
        }
    }
    v.iter().all(|c| !c.is_negative())
}

/// Sum c(x) z(x)^m/(d m+1), starting at zero, equals ln(A(x)/B(x)).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Family {
    pub c: P,
    pub z: P,
    pub d: u8,
    pub target: [P; 2],
    pub domain: [i8; 2],
    pub start: u8,
}
impl Family {
    // c z' = d c' z makes the derivative of the N-term sum
    // c' (1-z^N)/(1-z). On every compact segment from zero, |z| < 1.
    pub fn check(&self) -> Option<()> {
        let Self {
            c,
            z,
            d,
            target: [a, b],
            domain,
            start,
        } = self;
        if *domain != [-1, 1]
            || *start != 0
            || !(1..=8).contains(d)
            || ![a, b, c, z].iter().all(|p| bounded(p, 4))
            || c.is_zero()
            || !c.eval_i64(0).is_zero()
            || z.is_zero()
            || !z.eval_i64(0).is_zero()
            || z.coeffs.iter().map(Signed::abs).sum::<Q>() > Q::one()
            || a.eval_i64(0) != b.eval_i64(0)
        {
            return None;
        }
        for p in [a, b] {
            if !p.eval_i64(0).is_positive()
                || p.coeffs.iter().skip(1).map(Signed::abs).sum::<Q>() > p.eval_i64(0)
            {
                return None;
            }
        }
        let dc = derivative(c);
        if c.mul(&derivative(z)).ok()? != dc.mul(z).ok()?.scale(&int(*d as i64)) {
            return None;
        }
        let numerator = derivative(a).mul(b).ok()?.sub(&derivative(b).mul(a).ok()?);
        (numerator.mul(&P::one().sub(z)).ok()? == dc.mul(a).ok()?.mul(b).ok()?).then_some(())
    }
    /// Exact partial sum and absolute tail bound.
    pub fn enclosure(&self, x: &Q, n: u32) -> Option<(Q, Q)> {
        self.check()?;
        if !small(x) || x.abs() >= Q::one() || n > 2048 {
            return None;
        }
        let z = self.z.eval(x);
        let mut t = self.c.eval(x);
        let mut s = Q::zero();
        for i in 0..n {
            s += &t / int(i as i64 * self.d as i64 + 1);
            t *= &z;
        }
        Some((
            s,
            t.abs() / int(n as i64 * self.d as i64 + 1) / (Q::one() - z.abs()),
        ))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum TargetKind {
    #[default]
    Log,
    PiOverRoot,
    PiSquared,
    LogSquared,
}
impl TargetKind {
    fn is_log(&self) -> bool {
        *self == Self::Log
    }
}

/// Sum of terms T_0=first, T_(m+1)=T_m * step[0](m)/step[1](m).
/// The target is ln(target), pi/sqrt(target), or its square. Indices start at zero.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Series {
    #[serde(default, skip_serializing_if = "TargetKind::is_log")]
    pub kind: TargetKind,
    pub first: Q,
    pub step: [P; 2],
    pub target: Q,
}

/// Integral of W(1-t^d) times (scale * t^(da) (1-t^d)^b)^m.
/// Primitive: ln(F/G)/k or k atan(sqrt(r) F/G)/sqrt(r).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Moment {
    /// Include the coefficient (1/2)_m / m! in each integrated term.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub half_power: bool,
    pub a: u8,
    pub b: u8,
    pub d: u8,
    pub scale: Q,
    pub weight: P,
    pub radius: Q,
    pub primitive: [P; 2],
    pub power: u8,
}
impl Moment {
    pub fn check(&self, s: &Series) -> Option<()> {
        let [u, v] = &s.step;
        let [f, g] = &self.primitive;
        if !matches!(s.kind, TargetKind::Log | TargetKind::PiOverRoot)
            || ![&s.first, &s.target, &self.scale, &self.radius]
                .into_iter()
                .all(small)
            || !s.target.is_positive()
            || s.first.is_zero()
            || ![u, v].iter().all(|p| bounded(p, 16))
            || !regular(v)
            || ![f, g].iter().all(|p| bounded(p, 5))
            || if !self.half_power && s.kind == TargetKind::PiOverRoot && self.power == 2 {
                !positive_before_one(g)
            } else {
                !positive(g)
            }
            || (!self.half_power && s.kind == TargetKind::Log && !positive(f))
            || !bounded(&self.weight, 5)
            || !(1..=12).contains(&self.power)
            || !(1..=6).contains(&self.d)
            || self.a > 6
            || self.b > 6
            || self.a + self.b == 0
            || (self.a + self.b) * self.d > 12
            || self.weight.degree() * self.d as usize > 12
            || self.scale.is_zero()
        {
            return None;
        }
        let (a, b, d) = (self.a as i64, self.b as i64, self.d as i64);
        let rho = self.scale.abs() * int(a).pow(a as i32) * int(b).pow(b as i32)
            / int(a + b).pow((a + b) as i32);
        if rho != self.radius || rho >= Q::one() {
            return None;
        }
        // J_m = B(a m + 1/d,b m + 1)/d. H_m = integral / (scale^m J_m).
        // H has numerator and denominator degrees <= weight.degree().
        let h = |m: i64| {
            let mut r = Q::one();
            let mut total = Q::zero();
            for (j, c) in self.weight.coeffs.iter().enumerate() {
                total += c * &r;
                r *= int(d * (b * m + 1 + j as i64)) / int(d * ((a + b) * m + 1 + j as i64) + 1);
            }
            total
        };
        if h(0) != s.first {
            return None;
        }
        // After clearing positive denominators the recurrence is polynomial.
        // No division by H, which can have zeros.
        let degree = u.degree().max(v.degree())
            + 2 * self.weight.degree()
            + (a + b) as usize
            + usize::from(self.half_power);
        for m in 0..=degree as i64 {
            let mut r = self.scale.clone();
            for j in 0..a {
                r *= int(d * (a * m + j) + 1)
            }
            for j in 0..b {
                r *= int(d * (b * m + 1 + j))
            }
            for j in 0..a + b {
                r /= int(d * ((a + b) * m + 1 + j) + 1)
            }
            if self.half_power {
                r *= int(2 * m + 1) / int(2 * m + 2);
            }
            if v.eval_i64(m) * r * h(m + 1) != u.eval_i64(m) * h(m) {
                return None;
            }
        }
        if self.half_power {
            return self.check_substitution(s);
        }
        let power = self.power as i32;
        let angle = s.kind == TargetKind::PiOverRoot;
        if angle {
            // tan(pi/k)^2 is rational for the following principal angles.
            let square = match power {
                // atan(sqrt(target) f/g) tends to pi/2 from below.
                2 if g.eval_i64(1).is_zero() => Q::zero(),
                3 => int(3),
                4 => Q::one(),
                6 => Q::one() / int(3),
                _ => return None,
            };
            if !f.eval_i64(0).is_zero()
                || !f.eval_i64(1).is_positive()
                || (power != 2 && &s.target * f.eval_i64(1).pow(2) != square * g.eval_i64(1).pow(2))
            {
                return None;
            }
        } else if f.eval_i64(1) * g.eval_i64(0)
            != s.target.pow(power) * g.eval_i64(1) * f.eval_i64(0)
        {
            return None;
        }
        // Clear the denominator of the derivative. Bound both squares.
        let df = derivative(f);
        let dg = derivative(g);
        let degree = 2 * f.degree().max(g.degree())
            + ((a + b) * d).max(d * self.weight.degree() as i64) as usize;
        for i in 0..=degree as i64 {
            let y = Q::one() - int(i).pow(d as i32);
            let q = &self.scale * int(i).pow((d * a) as i32) * y.pow(b as i32);
            let (l, r) = (f.eval_i64(i), g.eval_i64(i));
            let w = self.weight.eval(&y);
            let cross = (Q::one() - q) * (df.eval_i64(i) * &r - dg.eval_i64(i) * &l);
            let k = int(power as i64);
            let valid = if angle {
                w * (r.pow(2) + &s.target * l.pow(2)) == k * cross
            } else {
                k * w * l * r == cross
            };
            if !valid {
                return None;
            }
        }
        Some(())
    }
}

impl Moment {
    // For h=F/G verify q=z h^2 and W=c h' by polynomial identity.
    // The integral is c times the integral from 0 to 1 of (1-z u^2)^(-1/2).
    fn check_substitution(&self, s: &Series) -> Option<()> {
        let [f, g] = &self.primitive;
        if self.b != 0 || !f.eval_i64(0).is_zero() || f.eval_i64(1) != g.eval_i64(1) {
            return None;
        }
        let z = &self.scale;
        let c = &s.first;
        if !c.is_positive() {
            return None;
        }
        let df = derivative(f);
        let dg = derivative(g);
        let degree = 2 * f.degree().max(g.degree())
            + (self.d as usize) * (self.a as usize).max(self.weight.degree());
        for i in 0..=degree as i64 {
            let u = int(i).pow(self.d as i32);
            let l = f.eval_i64(i);
            let r = g.eval_i64(i);
            if u.pow(self.a as i32) * r.pow(2) != l.pow(2)
                || self.weight.eval(&(Q::one() - u)) * r.pow(2)
                    != c * (df.eval_i64(i) * r - dg.eval_i64(i) * l)
            {
                return None;
            }
        }
        let k = self.power as i64;
        match s.kind {
            TargetKind::Log => {
                // sinh(k log y)=(y^k-y^(-k))/2 must equal sqrt(-z).
                let y = s.target.pow(k as i32);
                let v = (&y - Q::one() / &y) / int(2);
                (v.is_positive() && v.pow(2) == -z && c * int(k) == v).then_some(())
            }
            TargetKind::PiOverRoot => {
                if c.pow(2) * &s.target != z * int(k * k) {
                    return None;
                }
                principal_angle(z, k)
            }
            _ => None,
        }
    }
}

// For theta=asin(sqrt(z)), prove k theta=pi by the first vanishing
// sine. Divide odd sines by sin(theta), even ones by sin(theta) cos(theta).
pub(crate) fn principal_angle(z: &Q, k: i64) -> Option<()> {
    if !z.is_positive() || z >= &Q::one() {
        return None;
    }
    let mut prev = Q::zero();
    let mut cur = Q::one();
    for n in 1..k {
        if !cur.is_positive() {
            return None;
        }
        let factor = if n % 2 == 1 {
            int(2)
        } else {
            int(2) * (Q::one() - z)
        };
        (prev, cur) = (cur.clone(), factor * cur - prev);
    }
    cur.is_zero().then_some(())
}

/// For Y(x)=integral_0^x (1-z t²)^(-1/2) dt, the chain rule gives
/// (1-z x²) (Y²)'' - z x (Y²)' = 2. Compare coefficients of x^(2m+2).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct IntegralSquare {
    pub scale: Q,
    pub power: u8,
}
impl IntegralSquare {
    pub fn check(&self, s: &Series) -> Option<()> {
        let [u, v] = &s.step;
        let z = &self.scale;
        if ![z, &s.first, &s.target].into_iter().all(small)
            || !s.first.is_positive()
            || !s.target.is_positive()
            || z.abs() >= Q::one()
            || z.is_zero()
            || !(1..=12).contains(&self.power)
            || !bounded(u, 16)
            || !regular(v)
        {
            return None;
        }
        let k = i64::from(self.power);
        match s.kind {
            TargetKind::PiSquared => {
                principal_angle(z, k)?;
                if &s.first * &s.target != z * int(k * k) {
                    return None;
                }
            }
            TargetKind::LogSquared => {
                // cosh(k log y) = 1 - 2z. Squaring removes the sign of log y.
                let t = s.target.pow(k as i32);
                if !z.is_negative()
                    || &t + Q::one() / &t != int(2) - int(4) * z
                    || &s.first * int(k * k) != -int(4) * z
                {
                    return None;
                }
            }
            _ => return None,
        }
        for m in 0..=(u.degree().max(v.degree()) + 2) as i64 {
            let n = 2 * m + 2;
            if u.eval_i64(m) * int((n + 1) * (n + 2)) != v.eval_i64(m) * z * int(n * n) {
                return None;
            }
        }
        Some(())
    }
}

/// A_p(n) is the coefficient of t^n in (sum t^m/(d m+1))^p.
/// The proposed multiplier of sum_(i=0)^n A_(p-1)(i) is affine over
/// affine in (n,p). The domain is n>=0, p>=2 and -1<x<1 for the parent.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PowerLaw {
    pub parent: Family,
    pub numerator: [Q; 3],
    pub denominator: [Q; 3],
}
impl PowerLaw {
    fn affine(row: &[Q; 3], n: i64, p: i64) -> Q {
        &row[0] + &row[1] * int(n) + &row[2] * int(p)
    }

    pub fn check(&self) -> Option<()> {
        self.parent.check()?;
        let den = &self.denominator;
        if !den.iter().chain(&self.numerator).all(small)
            || den[1].is_negative()
            || den[2].is_negative()
            || !Self::affine(den, 0, 2).is_positive()
        {
            return None;
        }
        // For F=sum t^n/(dn+1), d t F'+F=1/(1-t).
        // The product rule gives (d n+p) A_p(n)=p sum_(i<=n) A_(p-1)(i).
        // The cleared identity has degree at most two in each variable.
        for n in 0..=2 {
            for p in 2..=4 {
                if int(i64::from(self.parent.d) * n + p) * Self::affine(&self.numerator, n, p)
                    != int(p) * Self::affine(den, n, p)
                {
                    return None;
                }
            }
        }
        Some(())
    }

    pub fn coefficients(&self, power: usize, count: usize) -> Option<Vec<Q>> {
        self.check()?;
        if !(1..=32).contains(&power) || !(1..=128).contains(&count) {
            return None;
        }
        let mut row: Vec<_> = (0..count)
            .map(|n| Q::one() / int(i64::from(self.parent.d) * n as i64 + 1))
            .collect();
        for p in 2..=power as i64 {
            let mut sum = Q::zero();
            for (n, v) in row.iter_mut().enumerate() {
                sum += &*v;
                *v = &sum * Self::affine(&self.numerator, n as i64, p)
                    / Self::affine(&self.denominator, n as i64, p);
            }
        }
        Some(row)
    }
}

/// Sum of z^n/n times the specified combination of 1/n, H(n), H(2n).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProductSum {
    pub weights: [Q; 3],
    pub kind: TargetKind,
    pub target: Q,
    pub z: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProductProof {
    pub base: Series,
    pub proof: Moment,
    pub stride: u8,
}
impl ProductProof {
    pub fn check(&self, s: &ProductSum) -> Option<()> {
        self.proof.check(&self.base)?;
        let z = &s.z;
        if !s.weights.iter().chain([z, &s.target]).all(small)
            || z.is_zero()
            || z.abs() >= Q::one()
            || !s.target.is_positive()
            || !matches!(self.stride, 1 | 2)
        {
            return None;
        }
        let factor = match (s.kind, self.base.kind) {
            (TargetKind::LogSquared, TargetKind::Log) if self.base.target == s.target => Q::one(),
            (TargetKind::PiSquared, TargetKind::PiOverRoot) => &self.base.target / &s.target,
            _ => return None,
        };
        let d = i64::from(self.stride);
        let [u, v] = &self.base.step;
        for m in 0..=(u.degree().max(v.degree()) + 1) as i64 {
            if u.eval_i64(m) * int(d * (m + 1) + 1) != v.eval_i64(m) * z * int(d * m + 1) {
                return None;
            }
        }
        // Pair reciprocal factors by 1/(ab)=(1/a+1/b)/(a+b).
        // The common denominator sum is n for stride 1 and 2n for stride 2.
        let scale = factor * self.base.first.pow(2);
        let expected = if d == 1 {
            let t = int(2) * scale / z.pow(2);
            [-&t, t, Q::zero()]
        } else {
            let t = scale / z;
            [Q::zero(), -&t / int(2), t]
        };
        (s.weights == expected).then_some(())
    }
}

/// Coefficients of 1/n, H(n), H(2n), H2(n), H2(2n) under A_n z^n.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BinomialSum {
    pub weights: [Q; 5],
    pub kind: TargetKind,
    pub target: Q,
    pub z: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Reduction {
    Logs { a: i32, b: i32, d: i32 },
    OddSquare { power: u8 },
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BinomialProof {
    pub root: Q,
    pub reduction: Reduction,
}
impl BinomialProof {
    pub fn check(&self, s: &BinomialSum) -> Option<()> {
        let h = &self.root;
        let [u, v, w, p, q] = &s.weights;
        if !s.weights.iter().chain([h, &s.z, &s.target]).all(small)
            || !h.is_positive()
            || h.pow(2) != Q::one() - &s.z
            || s.z.abs() >= Q::one()
            || s.z.is_zero()
            || !s.target.is_positive()
        {
            return None;
        }
        match self.reduction {
            Reduction::Logs { a, b, d } => {
                if s.kind != TargetKind::Log
                    || !p.is_zero()
                    || !q.is_zero()
                    || !(1..=64).contains(&d)
                    || a.unsigned_abs() > 128
                    || b.unsigned_abs() > 128
                    || (a == 0 && b == 0)
                {
                    return None;
                }
                // The derivative in x=sqrt(1-t) of the normalized sum
                // times x(1+x) is linear. h is the fixed endpoint.
                for i in 0..=1 {
                    let x = int(i);
                    let lhs = int(a.into()) * (Q::one() + &x) + int(b.into()) * &x;
                    let rhs = -int(2) * u * &x - (int(2) * v + w * (int(2) + &x)) / h;
                    if lhs != int(d.into()) * rhs {
                        return None;
                    }
                }
                (h.pow(a) * ((Q::one() + h) / int(2)).pow(b) == s.target.pow(d)).then_some(())
            }
            Reduction::OddSquare { power } => {
                // H2(2n)-H2(n)/4 is the odd prefix. Multiplication by
                // sqrt(1-z) reduces its sum to z times the integral square / 2.
                if ![u, v, w].iter().all(|x| x.is_zero()) || int(4) * p + q != Q::zero() {
                    return None;
                }
                let g = Series {
                    kind: s.kind,
                    first: q * &s.z / (int(2) * h),
                    target: s.target.clone(),
                    step: [
                        P::from_i64(&[4, 8, 4]).scale(&s.z),
                        P::from_i64(&[12, 14, 4]),
                    ],
                };
                IntegralSquare {
                    scale: s.z.clone(),
                    power,
                }
                .check(&g)
            }
        }
    }
}

/// Sum over n>=1 of z^n/(n² A_n) times the sum over j>=1 of
/// P_j(n) e_(j-1)(1,1/2²,...,1/(n-1)²). Here A_n=binom(2n,n)/4^n
/// and e is the elementary symmetric polynomial. The target is
/// multiple * pi^exponent / sqrt(radicand).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LadderSum {
    pub z: Q,
    pub weights: Vec<[Q; 3]>,
    pub multiple: Q,
    pub exponent: u8,
    pub radicand: Q,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LadderProof {
    pub divisor: u8,
    pub constants: Vec<Q>,
}
impl LadderProof {
    pub fn check(&self, s: &LadderSum) -> Option<()> {
        let count = s.weights.len();
        if !(1..=8).contains(&count)
            || self.constants.len() != count
            || !(1..=12).contains(&self.divisor)
            || !(1..=2 * count).contains(&(s.exponent as usize))
            || !s
                .weights
                .iter()
                .flatten()
                .chain(&self.constants)
                .chain([&s.z, &s.multiple, &s.radicand])
                .all(small)
            || !s.radicand.is_positive()
            || s.multiple.is_zero()
            || s.weights.last()?.iter().all(Zero::is_zero)
        {
            return None;
        }
        let k = int(self.divisor.into());
        principal_angle(&s.z, self.divisor.into())?;
        // D=z d/dz. The coefficient recurrence gives
        // (1-z)D²F_j - D F_j/2 = z F_(j-1), F_0=1.
        // For theta=asin(sqrt(z)), the left side is z/4 d²/dtheta².
        let mut coeff = vec![Q::zero(); 2 * count + 1];
        let mut prev = Q::one();
        let gap = Q::one() - &s.z;
        for (i, ([a, b, c], constant)) in s.weights.iter().zip(&self.constants).enumerate() {
            let j = i as i64 + 1;
            if constant * int(2 * j * (2 * j - 1)) != int(4) * &prev {
                return None;
            }
            // Odd powers have a common factor tan(theta).
            coeff[2 * i] += c * &s.z / &gap * &prev;
            coeff[2 * i + 1] += (b + c / (int(2) * &gap)) * int(j) * constant;
            coeff[2 * i + 2] += a * constant;
            prev = constant.clone();
        }
        let p = s.exponent as usize;
        if coeff
            .iter()
            .enumerate()
            .any(|(i, v)| i != p && !v.is_zero())
        {
            return None;
        }
        let value = &coeff[p] / k.pow(p as i32);
        let square = if p % 2 == 1 { &s.z / gap } else { Q::one() };
        (value.signum() == s.multiple.signum()
            && value.pow(2) * square * &s.radicand == s.multiple.pow(2))
        .then_some(())
    }
}

/// Sum over n>=1 of z^n times a constant and reciprocal progressions.
/// For each stride d=1,2 use 1/(d(n-1)+1), its prefix sum, and 1/(dn+1).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Combination {
    pub z: Q,
    pub constant: Q,
    pub blocks: [[Q; 3]; 2],
    pub target: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Reuse {
    pub laws: [Family; 2],
    pub points: [Q; 2],
    pub exponents: [i32; 2],
    pub power: u8,
}
impl Reuse {
    pub fn check(&self, s: &Combination) -> Option<()> {
        if ![&s.z, &s.constant, &s.target]
            .into_iter()
            .chain(s.blocks.iter().flatten())
            .chain(&self.points)
            .all(small)
            || s.z.abs() >= Q::one()
            || !s.target.is_positive()
            || !(1..=64).contains(&self.power)
        {
            return None;
        }
        let gap = Q::one() - &s.z;
        // Shifting the reciprocal progression removes its first term.
        if &s.constant * &s.z != (&s.blocks[0][2] + &s.blocks[1][2]) * &gap {
            return None;
        }
        let mut product = Q::one();
        for (i, [plain, prefix, shifted]) in s.blocks.iter().enumerate() {
            // The prefix sum multiplies the generating function by 1/(1-z).
            let factor = &s.z * (plain + prefix / &gap) + shifted;
            let e = self.exponents[i];
            if factor.is_zero() && e == 0 {
                continue;
            }
            let x = &self.points[i];
            let f = &self.laws[i];
            f.check()?;
            if e.unsigned_abs() > 256
                || x.abs() >= Q::one()
                || f.d as usize != i + 1
                || f.z.eval(x) != s.z
                || f.c.eval(x) * int(e as i64) != factor * int(self.power as i64)
            {
                return None;
            }
            product *= (f.target[0].eval(x) / f.target[1].eval(x)).pow(e);
        }
        (product == s.target.pow(self.power as i32)).then_some(())
    }
}

/// Both forms prove geometric decay up to a polynomial factor.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(untagged)]
pub enum BaseProof {
    Moment(Box<Moment>),
    Square { square: IntegralSquare },
}
impl BaseProof {
    pub fn check(&self, s: &Series) -> Option<()> {
        match self {
            Self::Moment(w) => w.check(s),
            Self::Square { square } => square.check(s),
        }
    }
}

/// Transfer a verified series by a finite difference with vanishing endpoints.
/// For S_m from the base and B=P/Q, the proposed term is
/// S_m + B(m+1) S_(m+1) - B(m) S_m. Geometric decay of the moment
/// bounds the polynomial growth of B. No infinite normalization is assumed.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Transport {
    pub base: Series,
    pub proof: BaseProof,
    pub boundary: [P; 2],
    /// C(m) S_m sums to B(0) S_0 by the binomial theorem.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub correction: Option<P>,
}
impl Transport {
    pub fn check(&self, goal: &Series) -> Option<()> {
        self.proof.check(&self.base)?;
        let [p, q] = &self.boundary;
        let [u, v] = &self.base.step;
        let [a, b] = &goal.step;
        if !small(&goal.first)
            || !small(&goal.target)
            || goal.kind != self.base.kind
            || goal.target != self.base.target
            || ![p, q].iter().all(|x| bounded(x, 6))
            || ![a, b].iter().all(|x| bounded(x, 16))
            || !regular(q)
            || !regular(b)
        {
            return None;
        }
        let boundary = |m: i64| p.eval_i64(m) / q.eval_i64(m);
        let h = u.degree().max(v.degree());
        let extra = if let Some(c) = &self.correction {
            let BaseProof::Moment(w) = &self.proof else {
                return None;
            };
            if !bounded(c, 6) || boundary(0).is_zero() || w.scale.abs() >= Q::one() {
                return None;
            }
            let z = &w.scale;
            let root = c.eval_i64(0) / boundary(0);
            if !root.is_positive() || root.pow(2) != Q::one() - z {
                return None;
            }
            // C(m) S_m = C(0) S_0 binom(2m,m) (z/4)^m.
            for m in 0..=(h + c.degree() + 1) as i64 {
                if int(2 * m + 2) * c.eval_i64(m + 1) * u.eval_i64(m)
                    != z * int(2 * m + 1) * c.eval_i64(m) * v.eval_i64(m)
                {
                    return None;
                }
            }
            c.degree()
        } else {
            if !boundary(0).is_zero() {
                return None;
            }
            0
        };
        let r = |m: i64| {
            Q::one()
                + self
                    .correction
                    .as_ref()
                    .map_or_else(Q::zero, |c| c.eval_i64(m))
                - boundary(m)
                + boundary(m + 1) * u.eval_i64(m) / v.eval_i64(m)
        };
        if r(0) * &self.base.first != goal.first {
            return None;
        }
        // The correction adds its degree to the numerator bound for R.
        // Check b(m) R(m+1) u(m) = a(m) R(m) v(m). No division by R.
        let degree = a.degree().max(b.degree()) + extra + 3 * h + 4 * p.degree().max(q.degree());
        for m in 0..=degree as i64 {
            if b.eval_i64(m) * r(m + 1) * u.eval_i64(m) != a.eval_i64(m) * r(m) * v.eval_i64(m) {
                return None;
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn family_rejects_bad_domain_pole_and_missing_term() {
        let f = Family {
            c: P::from_i64(&[0, 2]),
            z: P::from_i64(&[0, 0, 1]),
            d: 2,
            target: [P::from_i64(&[1, 1]), P::from_i64(&[1, -1])],
            domain: [-1, 1],
            start: 0,
        };
        assert!(f.check().is_some());
        assert_eq!(f.enclosure(&Q::zero(), 1), Some((Q::zero(), Q::zero())));
        for x in [-1, 1, 2] {
            assert!(f.enclosure(&int(x), 10).is_none())
        }
        for i in 0..6 {
            let mut bad = f.clone();
            match i {
                0 => bad.domain = [-1, 2],
                1 => bad.start = 1,
                2 => bad.d = 1,
                3 => bad.z = P::from_i64(&[0, 0, 2]),
                4 => bad.target[1] = P::from_i64(&[1, -2]),
                _ => bad.c = P::from_i64(&[0, 3]),
            }
            assert!(bad.check().is_none())
        }
    }
    #[test]
    fn ladder_requires_exact_cancellation_and_sign() {
        let mut s = LadderSum {
            z: int(1) / int(2),
            weights: vec![[int(1), int(0), int(0)], [int(0), int(0), int(-1)]],
            multiple: -int(1) / int(48),
            exponent: 3,
            radicand: int(1),
        };
        let proof = LadderProof {
            divisor: 4,
            constants: vec![int(2), int(2) / int(3)],
        };
        assert!(proof.check(&s).is_some());
        s.weights[0][0] = int(0);
        assert!(proof.check(&s).is_none());
        s.weights[0][0] = int(1);
        s.multiple = -s.multiple;
        assert!(proof.check(&s).is_none());
    }

    #[test]
    fn integer_poles() {
        assert!(regular(&P::from_i64(&[-3, 2])));
        for index in [0, 1, 15, 16, 17, 99] {
            assert!(!regular(&P::from_i64(&[-index, 1])))
        }
    }
    #[test]
    fn angle_rejects_poles_branches_and_wrong_target() {
        // Integral 4/(1+t^2), expanded about (1-t^2)/2.
        let mut s = Series {
            kind: TargetKind::PiOverRoot,
            first: int(2),
            target: int(1),
            step: [P::from_i64(&[1, 1]), P::from_i64(&[3, 2])],
        };
        let w = Moment {
            half_power: false,
            a: 0,
            b: 1,
            d: 2,
            scale: int(1) / int(2),
            radius: int(1) / int(2),
            weight: P::constant(int(2)),
            power: 4,
            primitive: [P::from_i64(&[0, 1]), P::one()],
        };
        assert!(w.check(&s).is_some());
        let mut limit = w.clone();
        limit.power = 2;
        assert!(limit.check(&s).is_none());
        limit.primitive = [P::from_i64(&[0, 2]), P::from_i64(&[1, 0, -1])];
        assert!(limit.check(&s).is_some());
        // A common factor with an interior zero passes the derivative
        // identity but must fail the domain test.
        limit.primitive = [P::from_i64(&[0, 2, -8, 8]), P::from_i64(&[1, -4, 3, 4, -4])];
        assert!(limit.check(&s).is_none());
        for i in 0..4 {
            let mut b = w.clone();
            match i {
                0 => b.primitive[0] = b.primitive[0].neg(),
                1 => b.power = 6,
                2 => b.primitive[1] = P::from_i64(&[1, -4, 4]),
                _ => b.primitive[0] = P::from_i64(&[0, 2, -1]),
            }
            assert!(b.check(&s).is_none());
        }
        s.kind = TargetKind::Log;
        assert!(w.check(&s).is_none());
    }
    #[test]
    fn binomial_rejects_repeated_angle_and_wrong_series() {
        // 3 asin(1/2)/(1/2) = pi.
        let mut s = Series {
            kind: TargetKind::PiOverRoot,
            first: int(3),
            target: int(1),
            step: [P::from_i64(&[1, 4, 4]), P::from_i64(&[24, 40, 16])],
        };
        let mut w = Moment {
            half_power: true,
            a: 1,
            b: 0,
            d: 2,
            scale: int(1) / int(4),
            radius: int(1) / int(4),
            weight: P::constant(int(3)),
            power: 6,
            primitive: [P::from_i64(&[0, 1]), P::one()],
        };
        assert!(w.check(&s).is_some());
        w.half_power = false;
        assert!(w.check(&s).is_none());
        w.half_power = true;
        s.target = int(4);
        assert!(w.check(&s).is_none());
        w.power = 12;
        assert!(w.check(&s).is_none());
    }
    #[test]
    fn moment_binds_recurrence_and_endpoint() {
        let half = int(1) / int(2);
        let s = Series {
            kind: TargetKind::Log,
            first: half.clone(),
            step: [P::from_i64(&[1, 1]), P::from_i64(&[4, 2])],
            target: int(2),
        };
        let w = Moment {
            half_power: false,
            a: 1,
            b: 0,
            d: 1,
            scale: half.clone(),
            radius: half.clone(),
            weight: P::constant(half),
            primitive: [P::one(), P::from_i64(&[2, -1]).scale(&(int(1) / int(2)))],
            power: 1,
        };
        assert!(w.check(&s).is_some());
        for i in 0..11 {
            let mut t = s.clone();
            let mut p = w.clone();
            match i {
                0 => t.first = int(2),
                1 => t.step[0].coeffs[1] = int(7),
                2 => t.target = int(3),
                3 => p.weight = P::one(),
                4 => p.radius = int(1),
                5 => p.scale = int(1),
                6 => p.primitive[0] = P::from_i64(&[1, -5, 5]),
                7 => p.a = 255,
                8 => t.step[1] = P::from_i64(&[1, -1]),
                9 => p.power = 2,
                _ => p.primitive[0] = P::from_i64(&[1, 1, -1]),
            }
            assert!(p.check(&t).is_none(), "{i}");
        }
    }
}
