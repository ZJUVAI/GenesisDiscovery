//! Verify polynomial transformations for three hypergeometric parameters.
//! The analytic justification and branch selection are in tools/v9/MODULAR.md.
pub mod simple;
pub mod trace;
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub signature: u8,
    pub rate: Q,
    pub weights: [Q; 2],
    pub radical: u32,
    pub multiple: Q,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Curve {
    pub degree: u8,
    /// P=x^m+y^m+sum coeffs[i-1][j-1] x^i y^j, m=degree+1.
    pub coeffs: Vec<Vec<Z>>,
    /// Trace factors. The remaining polynomial must be positive on X>0.
    pub traces: Vec<i64>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub chain: Vec<Curve>,
    /// Optional independent lower bound for the first curve only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub log_bound: Option<u32>,
}

// Store y first for division by a monic polynomial in y.
#[derive(Default, Clone)]
struct Poly(BTreeMap<(usize, usize), Z>);
impl Poly {
    fn term(x: usize, y: usize, c: i64) -> Self {
        Self(BTreeMap::from([((y, x), Z::from(c))]))
    }
    fn add_scaled(&mut self, rhs: &Self, k: &Z, dy: usize, dx: usize) {
        for (&(y, x), v) in &rhs.0 {
            let key = (y + dy, x + dx);
            let cell = self.0.entry(key).or_default();
            *cell += k * v;
            if cell.is_zero() {
                self.0.remove(&key);
            }
        }
    }
    fn plus(mut self, b: &Self) -> Self {
        self.add_scaled(b, &Z::one(), 0, 0);
        self
    }
    fn sub(mut self, b: &Self) -> Self {
        self.add_scaled(b, &Z::from(-1), 0, 0);
        self
    }
    fn scale(mut self, n: i64) -> Self {
        for v in self.0.values_mut() {
            *v *= n;
        }
        self
    }
    fn shape(&self) -> (usize, usize) {
        self.0
            .keys()
            .fold((0, 0), |(h, w), &(y, x)| (h.max(y + 1), w.max(x + 1)))
    }
    fn mul(&self, b: &Self) -> Self {
        if self.0.is_empty() || b.0.is_empty() {
            return Self::default();
        }
        let (h, w) = self.shape();
        let (bh, bw) = b.shape();
        let stride = w + bw - 1;
        let mut cells = vec![Z::zero(); (h + bh - 1) * stride];
        let terms =
            b.0.iter()
                .map(|(&(y, x), v)| (y * stride + x, v))
                .collect::<Vec<_>>();
        for (&(y, x), c) in &self.0 {
            let start = y * stride + x;
            for &(k, v) in &terms {
                cells[start + k] += c * v;
            }
        }
        Self(
            cells
                .into_iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(k, v)| ((k / stride, k % stride), v))
                .collect(),
        )
    }
    fn sq(&self) -> Self {
        self.mul(self)
    }
    fn delta(&self, x_axis: bool) -> Self {
        Self(
            self.0
                .iter()
                .filter_map(|(&(y, x), v)| {
                    let power = if x_axis { x } else { y };
                    (power != 0).then(|| ((y, x), v * power))
                })
                .collect(),
        )
    }
    fn divisible(self, p: &Self, m: usize) -> bool {
        let (h, w) = self.shape();
        if h == 0 {
            return true;
        }
        // P is monic in Y and has X-degree m. In an exact product
        // the quotient has X-degree at most deg_X(dividend)-m.
        if w <= m || h <= m {
            return false;
        }
        let mut cells = vec![Z::zero(); h * w];
        for ((y, x), v) in self.0 {
            cells[y * w + x] = v;
        }
        let terms =
            p.0.iter()
                .filter(|((y, _), _)| *y < m)
                .map(|(&(y, x), v)| (y * w + x, v))
                .collect::<Vec<_>>();
        for y in (m..h).rev() {
            for x in 0..w {
                if cells[y * w + x].is_zero() {
                    continue;
                }
                if x + m >= w {
                    return false;
                }
                let scale = std::mem::take(&mut cells[y * w + x]);
                let start = (y - m) * w + x;
                for &(k, v) in &terms {
                    cells[start + k] -= &scale * v;
                }
            }
        }
        cells[..m * w].iter().all(Zero::is_zero)
    }
    fn schwarzian(&self, m: usize, r: i64) -> bool {
        let a = self.delta(true);
        let b = self.delta(false);
        let tangent = |p: &Self| b.mul(&p.delta(true)).sub(&a.mul(&p.delta(false)));
        let da = tangent(&a);
        let db = tangent(&b);
        let n = b.mul(&da).sub(&a.mul(&db));
        let ab = a.mul(&b);
        let dm = b.mul(&da).plus(&a.mul(&db).scale(2));
        let s = ab
            .mul(&tangent(&n))
            .sub(&n.mul(&dm))
            .scale(2 * r * r)
            .sub(&n.sq().scale(r * r));
        let x = Self::term(1, 0, 1);
        let y = Self::term(0, 1, 1);
        let x2 = Self::term(0, 0, 1).plus(&x).sq();
        let y2 = Self::term(0, 0, 1).plus(&y).sq();
        let rhs = y.mul(&a.sq()).mul(&x2).sub(&x.mul(&b.sq()).mul(&y2));
        s.mul(&x2)
            .mul(&y2)
            .sub(&ab.sq().mul(&rhs).scale(4 * (r - 1)))
            .divisible(self, m)
    }
    // Evaluate X^m P(X,1/X) modulo X^2 - trace X + 1.
    fn at(&self, m: usize, t: i64) -> [Z; 2] {
        let mut coeffs = vec![Z::zero(); 2 * m + 1];
        for (&(y, x), v) in &self.0 {
            coeffs[m + x - y] += v;
        }
        coeffs
            .into_iter()
            .rev()
            .fold([Z::zero(), Z::zero()], |[a, b], c| [c - &b, a + b * t])
    }
}

impl Curve {
    fn complementary(&self, signature: u8, simple: bool) -> Option<(Poly, Vec<Z>)> {
        let constant = match signature {
            2 => 16,
            3 => 27,
            4 => 64,
            _ => return None,
        };
        let d = usize::from(self.degree);
        let m = d + 1;
        let max_bits = match d {
            2..=31 if simple => 512,
            17 | 19 => 224,
            11 | 13 => 136,
            _ => 96,
        };
        let large = matches!(d, 11 | 13 | 17 | 19);
        if !(large || (2..=7).contains(&d) || (simple && (2..=31).contains(&d)))
            || self.coeffs.len() != d
            || self.traces.len() > m
            || self
                .coeffs
                .iter()
                .any(|r| r.len() != d || r.iter().any(|v| v.bits() > max_bits))
            || self.traces.iter().any(|t| t.unsigned_abs() > 1_000_000)
            || self.coeffs[0][0] != -Z::from(constant).pow((d - 1) as u32)
        {
            return None;
        }
        let mut p = Poly::term(m, 0, 1).plus(&Poly::term(0, m, 1));
        for (i, r) in self.coeffs.iter().enumerate() {
            for (j, v) in r.iter().enumerate() {
                if !v.is_zero() {
                    p.0.insert((j + 1, i + 1), v.clone());
                }
            }
        }
        let mut complementary = vec![Z::zero(); 2 * m + 1];
        for (&(y, x), v) in &p.0 {
            complementary[m + x - y] += v;
        }

        for &t in &self.traces {
            // Divide out X^2 - t X + 1 exactly, highest power first.
            for j in (2..complementary.len()).rev() {
                let c = complementary[j].clone();
                complementary[j - 1] += &c * t;
                complementary[j - 2] -= c;
            }
            if !complementary[0].is_zero() || !complementary[1].is_zero() {
                return None;
            }
            complementary.drain(..2);
        }
        Some((p, complementary))
    }
    fn validate(&self, previous: i64, signature: u8) -> Option<(Poly, i64)> {
        let (p, complementary) = self.complementary(signature, false)?;
        let m = usize::from(self.degree) + 1;
        let mut roots = self.traces.iter().copied().filter(|&t| t > previous);
        let t = roots.next()?;
        if roots.next().is_some() {
            return None;
        }
        if complementary.iter().any(|v| v.is_negative())
            || complementary.last() != Some(&Z::one())
            || !p.schwarzian(m, signature.into())
        {
            return None;
        }
        Some((p, t))
    }
}
impl Proof {
    pub fn check(&self, g: &Goal) -> Option<()> {
        let [a, b] = &g.weights;
        if self.chain.is_empty()
            || self.chain.len() > 6
            || g.radical == 0
            || [a, b, &g.multiple, &g.rate]
                .iter()
                .any(|x| !x.denom().is_positive() || x.numer().bits().max(x.denom().bits()) > 128)
            || b.is_zero()
            || g.multiple.is_zero()
            || b.is_positive() != g.multiple.is_positive()
        {
            return None;
        }
        let (mut d, mut t, mut p) = (1i64, 2i64, Poly::default());
        if let Some(lower) = self.log_bound {
            log_cutoff(g.signature, self.chain[0].degree, lower)?;
            t = i64::from(lower);
        }
        for c in &self.chain {
            if i64::from(c.degree) <= d {
                return None;
            }
            (p, t) = c.validate(t, g.signature)?;
            d = i64::from(c.degree);
        }
        let q = |x: i64| Q::from_integer(Z::from(x));
        let sine = match g.signature {
            2 => 4,
            3 => 3,
            4 => 2,
            _ => return None,
        };
        if g.rate != q(4) / q(t + 2)
            || b * b * q(t + 2) * q(sine)
                != g.multiple.pow(2) * q(4 * d) * q(t - 2) * q(g.radical.into())
        {
            return None;
        }
        let m = d as usize + 1;
        let px = p.delta(true);
        let py = p.delta(false);
        let sum = px.plus(&py);
        let zero = [Z::zero(), Z::zero()];
        if py.at(m, t) == zero || sum.at(m, t) != zero {
            return None;
        }
        let second = sum.delta(true).plus(&sum.delta(false));
        let [u, v] = second.at(m, t);
        let [w, h] = py.at(m, t);
        // b(X+1)(Dx+Dy)^2 P = 2a(X-1)Dy P.
        let rat = Q::from_integer;
        if b * rat(&u - &v) != q(2) * a * rat(-&w - &h)
            || b * rat(u + v * (t + 1)) != q(2) * a * rat(w + h * (t - 1))
        {
            return None;
        }
        Some(())
    }
}
fn log_cutoff(signature: u8, degree: u8, lower: u32) -> Option<()> {
    cutoff(signature, degree, lower, 700)
}

fn cutoff(signature: u8, degree: u8, lower: u32, milli: u64) -> Option<()> {
    // If T <= lower then sqrt(degree) < sin(pi/h) log(K(1+lower))/pi.
    // Use the proved upper bound milli/1000 and pi > 3. See tools/v9/MODULAR.md.
    let (constant, sine) = match signature {
        2 => (16u64, 4),
        3 => (27, 3),
        4 => (64, 2),
        _ => return None,
    };
    if !(3..=if degree >= 17 { 4_194_304 } else { 1_000_000 }).contains(&lower) {
        return None;
    }
    let n = (constant * (u64::from(lower) + 1))
        .next_power_of_two()
        .ilog2();
    // For the two largest degrees use pi > 3.14 and log(2) < 0.694.
    let (pi, milli) = if degree >= 17 {
        (3140u64, 694)
    } else {
        (3000, milli)
    };
    if milli * milli * sine * u64::from(n * n) >= 4 * pi * pi * u64::from(degree) {
        return None;
    }
    Some(())
}

/// T is the positive root of T^2 - linear*T - constant. A pair
/// [a,b] denotes a+bT. The sum uses weight n+offset and rate 4/(T+2).
/// Its value is the positive square root of square divided by pi.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuadraticGoal {
    pub signature: u8,
    pub linear: i64,
    pub constant: i64,
    pub offset: [Q; 2],
    pub square: [Q; 2],
}

/// T is the unique positive root of T^3 = a T^2 + b T + c.
/// Coordinates use the basis 1, T, T^2.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CubicGoal {
    pub signature: u8,
    pub quadratic: i64,
    pub linear: i64,
    pub constant: i64,
    pub offset: [Q; 3],
    pub square: [Q; 3],
}

/// T^4 = a T^3 + b T^2 + c T + d. Store [d,c,b,a].
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuarticGoal {
    pub signature: u8,
    pub coefficients: [i64; 4],
    pub offset: [Q; 4],
    pub square: [Q; 4],
}

// A reducible monic quartic has a monic linear or quadratic
// divisor over the integers. Test all reductions modulo small primes.
fn quartic_irreducible([d, c, b, a]: [i64; 4]) -> bool {
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
        .into_iter()
        .any(|p| {
            if (0..p).any(|x| ((((x - a) * x - b) * x - c) * x - d) % p == 0) {
                return false;
            }
            for u in 0..p {
                for v in 0..p {
                    // T^2 = u T + v. Reduce the quartic by Horner's rule.
                    let (mut x, mut y) = (1i64, 0i64);
                    for k in [a, b, c, d] {
                        (x, y) = ((y * v - k) % p, (x + y * u) % p);
                    }
                    if x == 0 && y == 0 {
                        return false;
                    }
                }
            }
            true
        })
}

/// Reuse a smaller degree at the same signature. With no parent,
/// only T>2 is available. This path never tries a direct log bound
/// for the target curve.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CubicTransfer {
    pub curve: Curve,
    pub parent: Option<(Goal, Proof)>,
}

impl CubicTransfer {
    pub fn check(&self, g: &CubicGoal) -> Option<()> {
        let bound = if let Some((goal, proof)) = &self.parent {
            let last = proof.chain.last()?;
            if goal.signature != g.signature || last.degree >= self.curve.degree {
                return None;
            }
            proof.check(goal)?;
            *last.traces.iter().max()?
        } else {
            2
        };
        self.curve.cubic_with_bound(g, Route::Prior(bound))
    }
}

fn vanishes(mut p: Vec<Q>, factor: &[i64]) -> bool {
    let n = factor.len() - 1;
    for j in (n..p.len()).rev() {
        let t = p[j].clone();
        for (i, m) in factor[..n].iter().enumerate() {
            p[j - n + i] -= &t * Z::from(*m);
        }
    }
    p.iter().take(n).all(Zero::is_zero)
}

/// An independent route through a smaller verified curve of the
/// same signature. See TRACE_LAW.md for the analytic argument.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Anchored {
    pub seed: (Goal, Proof),
    pub curve: Curve,
}

#[derive(Clone, Copy)]
enum Route<'a> {
    Direct,
    Prior(i64),
    Anchor(&'a (Goal, Proof)),
    Simple(&'a (Goal, Proof)),
}

fn eligible(h: u8, d: u8) -> bool {
    (2..=4).contains(&h)
        && d >= 2
        && !(6 - h).is_multiple_of(d)
        && (2..d).all(|j| !d.is_multiple_of(j))
}

impl Anchored {
    pub fn quadratic(&self, g: &QuadraticGoal) -> Option<()> {
        self.curve.quadratic_route(g, Route::Anchor(&self.seed))
    }
    pub fn cubic(&self, g: &CubicGoal) -> Option<()> {
        self.curve.cubic_with_bound(g, Route::Anchor(&self.seed))
    }
    pub fn quartic(&self, g: &QuarticGoal) -> Option<()> {
        self.curve.quartic_route(g, Route::Anchor(&self.seed))
    }
}

impl Curve {
    pub fn check_quartic(&self, g: &QuarticGoal) -> Option<()> {
        self.quartic_route(g, Route::Direct)
    }

    fn quartic_route(&self, g: &QuarticGoal, route: Route<'_>) -> Option<()> {
        if !matches!(self.degree, 17 | 19)
            || g.coefficients
                .iter()
                .any(|v| !(1..=1_000_000_000).contains(v))
            || !quartic_irreducible(g.coefficients)
        {
            return None;
        }
        self.check_algebraic(g.signature, &g.coefficients, &g.offset, &g.square, route)
    }

    pub fn check_quadratic(&self, g: &QuadraticGoal) -> Option<()> {
        self.quadratic_route(g, Route::Direct)
    }

    fn quadratic_route(&self, g: &QuadraticGoal, route: Route<'_>) -> Option<()> {
        let (l, c) = (g.linear, g.constant);
        let cap = if self.degree >= 17 {
            1_000_000_000
        } else {
            1_000_000
        };
        if !(1..=cap).contains(&l) || !(1..=cap).contains(&c) {
            return None;
        }
        let disc = Z::from(l * l + 4 * c);
        if disc.sqrt().pow(2) == disc {
            return None;
        }
        self.check_algebraic(g.signature, &[c, l], &g.offset, &g.square, route)
    }

    pub fn check_cubic(&self, g: &CubicGoal) -> Option<()> {
        self.cubic_with_bound(g, Route::Direct)
    }

    fn cubic_with_bound(&self, g: &CubicGoal, route: Route<'_>) -> Option<()> {
        let (a, b, c) = (g.quadratic, g.linear, g.constant);
        let cap = if self.degree >= 17 {
            1_000_000_000
        } else {
            10_000_000
        };
        if [a, b, c].iter().any(|v| !(1..=cap).contains(v)) {
            return None;
        }
        // A reducible monic cubic has an integer root. Its residue
        // must be a root modulo every positive integer.
        if !(2..=47).any(|m| (0..m).all(|x| (((x - a) * x - b) * x - c) % m != 0)) {
            return None;
        }
        self.check_algebraic(g.signature, &[c, b, a], &g.offset, &g.square, route)
    }

    fn check_algebraic(
        &self,
        signature: u8,
        coeff: &[i64],
        offset: &[Q],
        square: &[Q],
        route: Route<'_>,
    ) -> Option<()> {
        let simple = matches!(route, Route::Simple(_));
        if offset.iter().chain(square).any(|x| {
            !x.denom().is_positive()
                || x.numer().bits().max(x.denom().bits()) > if simple { 512 } else { 256 }
        }) {
            return None;
        }
        // X^k F(X+1/X) and X^(k-1) offset(X+1/X).
        let (factor, weight) = if simple {
            simple::lift(coeff, offset)
        } else {
            match (coeff, offset) {
                ([c, l], [a, b]) => (
                    vec![1, -l, 2 - c, -l, 1],
                    vec![b.clone(), a.clone(), b.clone()],
                ),
                ([c, b, a], [u, v, w]) => (
                    vec![1, -a, 3 - b, -2 * a - c, 3 - b, -a, 1],
                    vec![w.clone(), v.clone(), u + w + w, v.clone(), w.clone()],
                ),
                ([d, c, b, a], [u, v, w, z]) => (
                    vec![
                        1,
                        -a,
                        4 - b,
                        -3 * a - c,
                        6 - 2 * b - d,
                        -3 * a - c,
                        4 - b,
                        -a,
                        1,
                    ],
                    vec![
                        z.clone(),
                        w.clone(),
                        v + z + z + z,
                        u + w + w,
                        v + z + z + z,
                        w.clone(),
                        z.clone(),
                    ],
                ),
                _ => return None,
            }
        };
        let n = factor.len() - 1;
        let (p, mut quotient) = self.complementary(signature, simple)?;
        if simple && !simple::simple_roots(&quotient, &factor) {
            return None;
        }
        if (!simple && self.degree <= 7 && quotient.len() != n + 1)
            || quotient.len() <= n
            || quotient.last() != Some(&Z::one())
        {
            return None;
        }
        for j in (n..quotient.len()).rev() {
            let t = quotient[j].clone();
            for (i, v) in factor[..n].iter().enumerate() {
                quotient[j - n + i] -= &t * *v;
            }
        }
        if quotient[..n].iter().any(|x| !x.is_zero()) {
            return None;
        }
        let lower = self.traces.iter().copied().max().unwrap_or(2).max(2);
        // On the X>1 branch, T>B implies X>B-1. Nonnegative
        // coefficients after translation exclude all other roots.
        let prior = if let Route::Prior(t) = route {
            Some(t)
        } else {
            None
        };
        let mut bounds = vec![prior.unwrap_or(lower)];
        if prior.is_none() {
            bounds.extend((2..=19).map(|n| 1i64 << n));
            if self.degree >= 17 {
                bounds.extend((3..=22).map(|n| (1i64 << n) - 1));
            }
        }
        let isolated = simple
            || bounds.into_iter().any(|bound| {
                if bound < lower
                    || coeff
                        .iter()
                        .rev()
                        .fold(1i128, |v, x| v * i128::from(bound) - i128::from(*x))
                        >= 0
                    || (prior.is_none()
                        && bound > 2
                        && cutoff(
                            signature,
                            self.degree,
                            bound as u32,
                            if n == 6 { 694 } else { 700 },
                        )
                        .is_none())
                {
                    return false;
                }
                let mut q = quotient[n..].to_vec();
                for i in (0..q.len() - 1).rev() {
                    for j in i..q.len() - 1 {
                        let v = &q[j + 1] * (bound - 1);
                        q[j] += v;
                    }
                }
                q.iter().all(|v| !v.is_negative())
            });
        if !isolated {
            return None;
        }
        // Symmetry makes B(1/X)=A(X) on the complementary line.
        for (i, row) in self.coeffs.iter().enumerate() {
            if row.iter().enumerate().any(|(j, v)| v != &self.coeffs[j][i]) {
                return None;
            }
        }
        let m = usize::from(self.degree) + 1;
        let mut slope = vec![Q::zero(); 2 * m + 1];
        let mut first = slope.clone();
        let mut identity = vec![Q::zero(); 2 * m + n];
        let shift = coeff.len() - 1;
        for (&(j, i), v) in &p.0 {
            let k = m + i - j;
            let w = Q::from_integer(v * j);
            slope[k] += &w;
            first[k] += Q::from_integer(v * (i + j));
            let second = Q::from_integer(v * (i + j).pow(2));
            identity[k + shift] += &second;
            identity[k + shift + 1] += second;
            // Clear negative powers before testing the weight identity.
            for (h, t) in weight.iter().enumerate() {
                let term = (&w * t) * Z::from(2);
                identity[k + h] += &term;
                identity[k + h + 1] -= term;
            }
        }
        // In the simple-root route A+B=0 and A-B is nonzero by the
        // derivative gcd. On the other routes use irreducibility.
        // If B vanished at X, symmetry and the first identity would
        // give the reciprocal root too. Irreducibility in T then
        // gives divisibility by the full lifted factor in X.
        if !vanishes(first, &factor) || vanishes(slope, &factor) || !vanishes(identity, &factor) {
            return None;
        }
        let sine = match signature {
            2 => 4,
            3 => 3,
            4 => 2,
            _ => return None,
        };
        // Reduce 4d(T-2) square - 4 sin^2(pi/h) (T+2) modulo F(T).
        let scale = Z::from(4 * i64::from(self.degree));
        let mut test = vec![Q::zero(); square.len() + 1];
        for (j, v) in square.iter().enumerate() {
            test[j] -= v * &scale * Z::from(2);
            test[j + 1] += v * &scale;
        }
        test[0] -= Q::from_integer(Z::from(2 * sine));
        test[1] -= Q::from_integer(Z::from(sine));
        let lead = test.pop()?;
        if test
            .iter()
            .zip(coeff)
            .any(|(x, v)| !(x + &lead * Z::from(*v)).is_zero())
        {
            return None;
        }
        if let Route::Anchor((goal, proof)) | Route::Simple((goal, proof)) = route {
            let [base] = proof.chain.as_slice() else {
                return None;
            };
            if goal.signature != signature
                || base.degree >= self.degree
                || !eligible(signature, base.degree)
                || !eligible(signature, self.degree)
            {
                return None;
            }
            proof.check(goal)?;
            base.check_coefficients(signature)?;
            self.check_coefficients(signature)
        } else {
            p.schwarzian(m, signature.into()).then_some(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent sparse arithmetic for differential tests. Keep the
    // dictionaries free of zero coefficients after every operation.
    fn sparse_product(a: &Poly, b: &Poly) -> Poly {
        let mut out = Poly::default();
        for (&(y, x), c) in &a.0 {
            for (&(j, i), v) in &b.0 {
                *out.0.entry((j + y, i + x)).or_default() += v * c;
            }
        }
        out.0.retain(|_, v| !v.is_zero());
        out
    }

    fn sparse_divisible(mut a: Poly, b: &Poly) -> bool {
        let Some((&(dy, dx), lead)) = b.0.last_key_value() else {
            return false;
        };
        assert!(lead.is_one() && dx == 0);
        while let Some((&(y, x), v)) = a.0.last_key_value() {
            if y < dy {
                return false;
            }
            let scale = v.clone();
            for (&(j, i), c) in &b.0 {
                let key = (j + y - dy, i + x);
                let cell = a.0.entry(key).or_default();
                *cell -= c * &scale;
                if cell.is_zero() {
                    a.0.remove(&key);
                }
            }
        }
        true
    }

    #[test]
    fn dense_arithmetic_matches_sparse_reference() {
        let mut seed = 81u64;
        let mut sample = |m: usize| {
            let mut a = Poly::default();
            for y in 0..m {
                for x in 0..m {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let k = ((seed >> 32) % 11) as i64 - 5;
                    if k != 0 && !seed.is_multiple_of(3) {
                        a.0.insert((y, x), Z::from(k) << ((seed >> 16) % 224) as usize);
                    }
                }
            }
            a
        };
        for m in 2..=7 {
            for n in 0..=8 {
                let p = sample(m)
                    .plus(&Poly::term(m, 0, 1))
                    .plus(&Poly::term(0, m, 1));
                let q = sample(n);
                let product = sparse_product(&p, &q);
                assert_eq!(p.mul(&q).0, product.0);
                for (case, expected) in [
                    (product.clone(), true),
                    (product.clone().plus(&Poly::term(0, 0, 1)), false),
                    (product.plus(&Poly::term(n + m + 1, m, 1)), false),
                ] {
                    assert_eq!(sparse_divisible(case.clone(), &p), expected);
                    assert_eq!(case.divisible(&p, m), expected);
                }
            }
        }
    }

    #[test]
    fn modular_degree_requires_coprime_prime() {
        assert!(!eligible(2, 2));
        assert!(!eligible(3, 3));
        assert!(!eligible(4, 9));
        assert!(!eligible(5, 7));
        assert!(eligible(3, 2) && eligible(2, 3) && eligible(4, 19));
    }

    #[test]
    fn quartic_rejects_both_factor_shapes() {
        assert!(quartic_irreducible([1259504, 943136, 209384, 26376]));
        // (T-1)(T^3+T+1), (T^2+1)(T^2+2)
        assert!(!quartic_irreducible([1, 0, -1, 1]));
        assert!(!quartic_irreducible([-2, 0, -3, 0]));
    }

    #[test]
    fn cubic_bound_needs_sharper_estimate() {
        assert!(log_cutoff(4, 13, 39202).is_none());
        assert!(cutoff(4, 13, 39202, 694).is_some());
        assert!(cutoff(4, 13, 65536, 694).is_none());
        assert!(log_cutoff(2, 11, 254).is_some());
    }
}
