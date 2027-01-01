//! Independent binding to the frozen catalog. No imports from the search.
use num_rational::BigRational as Q;
use num_traits::Zero;
use serde::Deserialize;
use verify::series::{Combination, Series};

#[derive(Clone, Deserialize)]
pub struct Row(
    [i8; 4],
    i32,
    i32,
    u8,
    u8,
    u8,
    i32,
    i32,
    bool,
    String,
    i32,
    i32,
    #[serde(default)] u8,
    #[serde(default)] i32,
);
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
impl Row {
    fn valid(&self, target: &Q, kind: verify::series::TargetKind) -> bool {
        (!self.8 || (self.3 == 0 && self.4 == 0 && self.5 == 1 && self.13 == 0))
            && self.2 > 0
            && self.10 != 0
            && self.11 > 0
            && self.3 <= 4
            && self.0.iter().all(|k| k.unsigned_abs() <= 2)
            && match (self.9.as_str(), kind) {
                ("pi2", verify::series::TargetKind::PiSquared) => target == &q(1),
                ("ln2sq", verify::series::TargetKind::LogSquared) => target == &q(2),
                ("pi", verify::series::TargetKind::PiOverRoot) => target == &q(1),
                ("pi/r2", verify::series::TargetKind::PiOverRoot) => target == &q(2),
                ("pi/r3", verify::series::TargetKind::PiOverRoot) => target == &q(3),
                ("ln2", verify::series::TargetKind::Log) => target == &q(2),
                ("ln3", verify::series::TargetKind::Log) => target == &q(3),
                _ => false,
            }
    }
    pub fn composition(&self, s: &Combination) -> Option<()> {
        if self.8
            || self.13 != 0
            || !self.valid(&s.target, verify::series::TargetKind::Log)
            || self.0 != [0; 4]
            || self.3 != 0
            || s.z != q(self.1.into()) / q(self.2.into())
        {
            return None;
        }
        let mut blocks = [
            [Q::zero(), Q::zero(), Q::zero()],
            [Q::zero(), Q::zero(), Q::zero()],
        ];
        let mut constant = Q::zero();
        for (id, c) in [(self.4, self.6), (self.5, self.7)] {
            let v = q(c.into()) * q(self.11.into()) / q(self.10.into());
            match id {
                1 => constant += v,
                2 => blocks[0][0] += v,
                7 => blocks[0][1] += v,
                8 => {
                    blocks[0][1] += &v / q(2);
                    blocks[1][1] += v
                }
                19 => blocks[0][2] += v,
                20 => blocks[1][0] += v,
                21 => blocks[1][2] += v,
                _ => return None,
            }
        }
        (blocks == s.blocks && constant == s.constant).then_some(())
    }

    // K(n+1)/K(n) from the four normalized factorial ratios.
    fn ratio(&self, n: i64) -> Q {
        let mut z = q(self.1.into()) / q(self.2.into());
        for (d, e) in [2, 3, 4, 6].into_iter().zip(self.0) {
            for j in 1..d {
                if j == 1 || j == d - 1 {
                    z *= (q(d * n + j) / q(d * (n + 1))).pow(e.into());
                }
            }
        }
        z
    }
    fn weight(&self, n: i64) -> Option<Q> {
        let mut v = Q::zero();
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let atom = match id {
                0 => q(n),
                1 => q(1),
                2..=6 if n > 0 => q(1) / q(n).pow(i32::from(id) - 1),
                19..=42 if n > 0 => {
                    let (a, b) = [
                        (1, 1),
                        (2, -1),
                        (2, 1),
                        (3, -2),
                        (3, -1),
                        (3, 1),
                        (3, 2),
                        (4, -3),
                        (4, -1),
                        (4, 1),
                        (6, -5),
                        (6, -1),
                    ][usize::from((id - 19) % 12)];
                    q(1) / q(a * n + b).pow(1 + i32::from((id - 19) / 12))
                }
                _ => return None,
            };
            v += q(c.into()) * atom;
        }
        Some(v * q(self.11.into()) / q(self.10.into()) / q(n).pow(self.3.into()))
    }
    // Sum H_(2n) by separating even and odd terms. After exchanging
    // absolutely convergent sums, require the ordinary part to vanish.
    fn prefix_sum(&self, s: &Series) -> Option<()> {
        let z = q(self.1.into()) / q(self.2.into());
        if self.0 != [0; 4] || self.8 || self.13 != 0 || self.3 != 0 || z <= q(-1) || z >= q(1) {
            return None;
        }
        let mut plain = q(0);
        let mut even = q(0);
        let mut odd = q(0);
        for (id, c) in [(self.4, self.6), (self.5, self.7)] {
            let w = q(c.into()) * q(self.11.into()) / q(self.10.into());
            match id {
                2 => plain += w,
                7 => even += w,
                8 => {
                    even += &w / q(2);
                    odd += w;
                }
                _ => return None,
            }
        }
        if !(plain * (q(1) - &z) + even).is_zero() || s.first != odd * &z / (q(1) - &z) {
            return None;
        }
        let [a, b] = &s.step;
        for m in 0..=(a.degree().max(b.degree()) as i64 + 1) {
            if a.eval_i64(m) * q(2 * m + 3) != b.eval_i64(m) * &z * q(2 * m + 1) {
                return None;
            }
        }
        Some(())
    }
    pub fn product(&self, s: &verify::series::ProductSum) -> Option<()> {
        if !self.valid(&s.target, s.kind)
            || self.0 != [0; 4]
            || self.8
            || self.3 != 1
            || self.13 != 0
            || s.z != q(self.1.into()) / q(self.2.into())
        {
            return None;
        }
        let mut weights: [Q; 3] = Default::default();
        for (id, c) in [(self.4, self.6), (self.5, self.7)] {
            let i = [2, 7, 8].iter().position(|&j| j == id)?;
            weights[i] += q(c.into()) * q(self.11.into()) / q(self.10.into());
        }
        (weights == s.weights).then_some(())
    }
    pub fn binomial(&self, s: &verify::series::BinomialSum) -> Option<()> {
        if !self.valid(&s.target, s.kind)
            || self.0 != [1, 0, 0, 0]
            || self.8
            || self.3 != 0
            || self.13 != 0
            || s.z != q(self.1.into()) / q(self.2.into())
        {
            return None;
        }
        let mut weights: [Q; 5] = Default::default();
        for (id, c) in [(self.4, self.6), (self.5, self.7)] {
            let i = [2, 7, 8, 11, 12].iter().position(|&j| j == id)?;
            weights[i] += q(c.into()) * q(self.11.into()) / q(self.10.into());
        }
        (weights == s.weights).then_some(())
    }
    pub fn ladder(&self, s: &verify::series::LadderSum) -> Option<()> {
        if self.0 != [-1, 0, 0, 0]
            || self.2 <= 0
            || self.3 > 2
            || self.4 != 3
            || self.5 != 11
            || self.8
            || self.11 <= 0
            || self.13 != 0
            || s.weights.len() != 2
        {
            return None;
        }
        let (power, r) = match self.9.as_str() {
            "pi3" => (3, 1),
            "pi3/r3" => (3, 3),
            "pi4" => (4, 1),
            _ => return None,
        };
        if s.z != q(self.1.into()) / q(self.2.into())
            || s.exponent != power
            || s.radicand != q(r)
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        // H2(n)=H2(n-1)+1/n². Compare both polynomial coefficients.
        for i in 0..3 {
            if s.weights[0][i]
                != (if i == 0 {
                    q(self.6.into()) + q(self.7.into())
                } else {
                    q(0)
                })
                || s.weights[1][i]
                    != (if i == 2 - self.3 as usize {
                        q(self.7.into())
                    } else {
                        q(0)
                    })
            {
                return None;
            }
        }
        if self.3 != 0 && q(self.6.into()) + q(self.7.into()) != q(0) {
            return None;
        }
        Some(())
    }
    pub fn recurrence(&self, s: &Series) -> Option<()> {
        if !self.valid(&s.target, s.kind) {
            return None;
        }
        if matches!(self.4, 7 | 8) || matches!(self.5, 7 | 8) {
            return self.prefix_sum(s);
        }
        let start = if self.8 { 0 } else { 1 };
        let first = if self.8 { q(1) } else { self.ratio(0) };
        if first * self.weight(start)? != s.first {
            return None;
        }
        // Three atoms each contribute denominator degree at most five.
        // W has degrees at most 16 and 19 including n^s. The kernel step
        // has degree at most 14. Cleared degree <=14+16+19+16=65.
        // At n=0 only the linear start is allowed.
        for m in 0..=65 {
            let n = m + start;
            if self.ratio(n) * self.weight(n + 1)? * s.step[1].eval_i64(m)
                != self.weight(n)? * s.step[0].eval_i64(m)
            {
                return None;
            }
        }
        Some(())
    }
}

impl Row {
    pub fn harmonic(&self, s: &verify::harmonic::Sum) -> Option<()> {
        if self.8
            || self.2 <= 0
            || self.11 <= 0
            || self.10 == 0
            || self.0 != [if s.inverse { -1 } else { 0 }, 0, 0, 0]
            || self.3 != s.power
            || self.9 != s.target
            || s.z != q(self.1.into()) / q(self.2.into())
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0), q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c != 0 {
                weights[match id {
                    2 if !s.inverse_square => 0,
                    3 if s.inverse_square => 0,
                    7 => 1,
                    8 => 2,
                    11 => 3,
                    _ => return None,
                }] += q(c.into());
            }
        }
        (weights == s.weights).then_some(())
    }
}

impl Row {
    pub fn wz(&self, s: &verify::wz::Goal) -> Option<()> {
        let order = match self.9.as_str() {
            "pi2" => 2,
            "zeta3" => 3,
            "pi4" => 4,
            "zeta5" => 5,
            _ => return None,
        };
        if self.8
            || self.0 != [-1, 0, 0, 0]
            || self.2 <= 0
            || self.11 <= 0
            || s.order != order
            || q(self.1.into()) * q(4) != q(self.2.into()) * q(if s.alternating { -1 } else { 1 })
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let index = match id {
                1..=6 if u16::from(self.3) + u16::from(id) - 1 == u16::from(order) => 0,
                11 if order >= 4 && self.3 == order - 2 => 1,
                _ => return None,
            };
            weights[index] += q(c.into());
        }
        (weights == s.weights).then_some(())
    }
}

impl Row {
    pub fn binomial_log(&self, s: &verify::binomial_log::Goal) -> Option<()> {
        if self.8
            || self.3 != 0
            || self.0 != [-1, 1, 0, 0]
            || s.h != 1
            || !self.valid(&s.argument, verify::series::TargetKind::Log)
            || !s.offset.is_zero()
            || s.multiple != q(self.10.into()) / q(self.11.into())
            || s.z != q(4) * q(self.1.into()) / (q(27) * q(self.2.into()))
        {
            return None;
        }
        let mut weights = [q(0), q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let i = match id {
                1 => 0,
                20 => 1,
                21 => 2,
                _ => return None,
            };
            weights[i] += q(c.into());
        }
        (s.weights == weights).then_some(())
    }
}

impl Row {
    pub fn dilog(&self, s: &verify::dilog::Goal) -> Option<()> {
        if self.8
            || self.3 != 1
            || self.0 != [-1, 0, 0, 0]
            || self.9 != "pi2"
            || self.2 <= 0
            || self.11 <= 0
            || s.multiple != q(self.10.into()) / q(self.11.into())
            || s.scale.pow(2) * q(self.2.into()) != -q(4) * q(self.1.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let i = match id {
                2 => 0,
                20 => 1,
                _ => return None,
            };
            weights[i] += q(c.into());
        }
        (s.weights == weights).then_some(())
    }
}

impl Row {
    pub fn shifted_wz(&self, s: &verify::shifted_wz::Goal) -> Option<()> {
        let (powers, order, target, factor) = match s.kernel {
            verify::shifted_wz::Kernel::HalfAlternating => ([0, 0, -1, 0], 1, "G", 4),
            verify::shifted_wz::Kernel::HalfOrdinary => ([0, 0, -1, 0], 1, "pi2", -4),
            verify::shifted_wz::Kernel::Square => ([-2, 0, 0, 0], 2, "zeta3", 16),
            verify::shifted_wz::Kernel::Triple => ([0, -1, 0, 0], 1, "pi2", -27),
        };
        if self.8
            || self.3 != order
            || self.0 != powers
            || self.9 != target
            || self.2 <= 0
            || self.11 <= 0
            || i64::from(self.1) * factor != i64::from(self.2)
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let i = match id {
                2 => 0,
                20 => 1,
                _ => return None,
            };
            weights[i] += q(c.into());
        }
        (weights == s.weights).then_some(())
    }
}

impl Row {
    pub fn inverse_pi(&self, s: &verify::inverse_pi::Goal) -> Option<()> {
        use verify::inverse_pi::Kernel;
        let (powers, rate, target) = match s.kernel {
            Kernel::ShiftedThird => ([1, 1, 0, 0], 16, "r3/pi"),
            Kernel::Third => ([1, 1, 0, 0], 2, "r3/pi"),
            Kernel::Quarter => ([1, 0, 1, 0], 9, "r3/pi"),
            Kernel::AlternatingCube => ([3, 0, 0, 0], -8, "r2/pi"),
            Kernel::PositiveCube => ([3, 0, 0, 0], 4, "invpi"),
        };
        if !self.8
            || self.3 != 0
            || self.0 != powers
            || self.9 != target
            || self.2 <= 0
            || self.11 <= 0
            || i64::from(self.1) * rate
                != i64::from(self.2)
                    * if s.kernel == Kernel::ShiftedThird {
                        -9
                    } else {
                        1
                    }
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c != 0 {
                weights[match id {
                    0 => 1,
                    1 => 0,
                    _ => return None,
                }] += q(c.into());
            }
        }
        (s.weights == weights).then_some(())
    }
}

impl Row {
    pub fn modular_series(&self, s: &verify::modular_series::Goal) -> Option<()> {
        let radical = match self.9.as_str() {
            "r2/pi" => 2,
            "r3/pi" => 3,
            "invpi" => 1,
            _ => return None,
        };
        if !self.8
            || self.3 != 0
            || self.0
                != match s.signature {
                    2 => [3, 0, 0, 0],
                    3 => [1, 1, 0, 0],
                    4 => [1, 0, 1, 0],
                    _ => return None,
                }
            || s.radical != radical
            || self.2 <= 0
            || self.11 <= 0
            || q(self.1.into()) / q(self.2.into()) != s.rate
            || q(self.10.into()) / q(self.11.into()) != s.multiple
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c != 0 {
                weights[match id {
                    0 => 1,
                    1 => 0,
                    _ => return None,
                }] += q(c.into());
            }
        }
        (weights == s.weights).then_some(())
    }
}

impl Row {
    /// Bind a difference of two full conjectures. Neither parent needs a proof.
    pub fn harmonic_difference(&self, other: &Row, goal: &verify::harmonic::Sum) -> Option<()> {
        let unpack = |row: &Row| {
            if row.11 <= 0 {
                return None;
            }
            let mut s = goal.clone();
            s.multiple = q(row.10.into()) / q(row.11.into());
            s.weights.fill(q(0));
            for (id, c) in [(row.4, row.6), (row.5, row.7), (row.12, row.13)] {
                if c != 0 {
                    let slot = match id {
                        2 => 0,
                        7 => 1,
                        8 => 2,
                        _ => return None,
                    };
                    s.weights[slot] += q(c.into());
                }
            }
            row.harmonic(&s)?;
            Some(s)
        };
        let a = unpack(self)?;
        let b = unpack(other)?;
        (a.multiple - b.multiple == goal.multiple
            && std::array::from_fn(|i| &a.weights[i] - &b.weights[i]) == goal.weights)
            .then_some(())
    }
}

impl Row {
    pub fn pair_target(&self, g: &verify::wz::transfer::Target) -> Option<()> {
        let (order, scale) = match self.9.as_str() {
            "pi2" => (2, 6),
            "zeta3" => (3, 1),
            "pi4" => (4, 90),
            "zeta5" => (5, 1),
            _ => return None,
        };
        if self.8
            || self.0 != [-1, 0, 0, 0]
            || self.2 <= 0
            || self.11 <= 0
            || self.10 == 0
            || order != g.order
            || i64::from(self.1) * 4 != i64::from(self.2) * if g.alternating { -1 } else { 1 }
        {
            return None;
        }
        let mut row = std::collections::BTreeMap::<Vec<u8>, Q>::new();
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let (power, tags) = match id {
                2..=4 => (id - 1, vec![]),
                7 => (1, vec![1]),
                8 => (1, vec![2]),
                11 => (2, vec![3]),
                _ => return None,
            };
            if self.3.checked_add(power)? != order {
                return None;
            }
            *row.entry(tags).or_default() +=
                q(c.into()) * q(self.11.into()) / (q(self.10.into()) * q(scale));
        }
        row.retain(|_, v| !v.is_zero());
        row.into_iter().eq(g.terms.iter().cloned()).then_some(())
    }
}

pub type RatioGoal = ([verify::UniPoly; 2], Option<[verify::UniPoly; 2]>);

impl Row {
    // In the harmonic case the common n^(-s) moves to the product.
    // The increment of the remaining weight is rational.
    fn increment(&self, n: i64) -> Option<Q> {
        let mut plain = self.clone();
        plain.3 = 0;
        plain.10 = 1;
        plain.11 = 1;
        let mut extra = Q::zero();
        for (id, c) in [
            (self.4, &mut plain.6),
            (self.5, &mut plain.7),
            (self.12, &mut plain.13),
        ] {
            if (7..19).contains(&id) {
                let m = [1, 2, 3, 6][usize::from((id - 7) % 4)];
                let power = i32::from((id - 7) / 4) + 1;
                for j in 1..=m {
                    extra += q((*c).into()) / q(m * n + j).pow(power);
                }
                *c = 0;
            }
        }
        Some(extra + plain.weight(n + 1)? - plain.weight(n)?)
    }

    pub fn ratio_goal(&self, (step, first): &RatioGoal) -> Option<()> {
        let harmonic = [(self.4, self.6), (self.5, self.7), (self.12, self.13)]
            .iter()
            .any(|&(i, c)| c != 0 && (7..19).contains(&i));
        if self.1 == 0
            || self.2 <= 0
            || self.10 == 0
            || self.11 <= 0
            || self.3 > 4
            || self.0.iter().any(|e| e.unsigned_abs() > 3)
            || harmonic != first.is_some()
        {
            return None;
        }
        let scaled = |n| self.ratio(n) * (q(n) / q(n + 1)).pow(self.3.into());
        if let Some([a, b]) = first
            && (a.degree() != b.degree()
                || [a, b].iter().any(|p| {
                    p.degree() > 16
                        || p.coeffs.last().is_none_or(Zero::is_zero)
                        || p.coeffs
                            .iter()
                            .any(|t| t.numer().bits() > 512 || t.denom().bits() > 512)
                })
                || a.coeffs.last()? * q(self.2.into())
                    != b.coeffs.last()? * q(2) * q(self.1.into()))
        {
            return None;
        }
        // The product ratio has degree <= 24 on each side. Including
        // n^(-s) gives <= 28. A weight increment sums at most three
        // rational functions of degree <= 18 each. Allow 55 per side.
        // The cleared identity has degree <= 16 + 2*28 + 2*55 = 182.
        let mut nonzero = false;
        for n in 1..=183 {
            let (x, y, r) = if let Some([a, b]) = first {
                let g = self.increment(n)?;
                let h = self.increment(n + 1)?;
                if a.eval_i64(n) * &g != b.eval_i64(n) * scaled(n + 1) * (&g + &h) {
                    return None;
                }
                (g, h, scaled(n) * scaled(n + 1))
            } else {
                (self.weight(n)?, self.weight(n + 1)?, self.ratio(n))
            };
            nonzero |= !x.is_zero();
            if step[0].eval_i64(n) * x != step[1].eval_i64(n) * r * y {
                return None;
            }
        }
        nonzero.then_some(())
    }
}

impl Row {
    pub fn tail_goal(&self, (step, initial, _): &verify::series_product::TailGoal) -> Option<()> {
        if self.8 {
            return None;
        }
        self.ratio_goal(&(step.clone(), None))?;
        (self.ratio(0) * self.weight(1)? == *initial).then_some(())
    }
}

pub type DecimalGoal = (verify::series_product::TailGoal, num_bigint::BigInt);

impl Row {
    /// Bound the proposed constant by a separate Euler series.
    pub fn target_cell(&self, (goal, cell): &DecimalGoal) -> Option<()> {
        self.tail_goal(goal)?;
        let (d, power, divisor, factor) = match self.9.as_str() {
            "ln2" => (1, 1, 2, q(1)),
            "pi2" => (1, 2, 2, q(12)),
            "zeta3" => (1, 3, 2, q(4) / q(3)),
            "G" => (2, 2, 2, q(1)),
            "pi/r3" => (2, 1, 4, q(2)),
            _ => return None,
        };
        let ratio = q(1) / q(divisor);
        let mut next = q(1);
        let mut sum = q(0);
        let mut diff = [q(0), q(0), q(0), q(0)];
        // Difference k of (1+d*j)^(-s) is a moment in [0,1].
        // (1+d*k) D(k,s) = d*k D(k-1,s) + D(k,s-1).
        for k in 0..(4 * i64::from(goal.2) + 16) {
            diff[0] = q(i64::from(k == 0));
            for s in 1..=power {
                diff[s] = (q(d * k) * &diff[s] + &diff[s - 1]) / q(1 + d * k);
            }
            sum += &next * &diff[power];
            next *= &ratio;
        }
        let scaled = factor * Q::from_integer(num_bigint::BigInt::from(10).pow(goal.2));
        let lower = Q::from_integer(cell.clone());
        let partial = sum * (q(1) - ratio);
        (&partial * &scaled > lower && (partial + next) * scaled < lower + q(1)).then_some(())
    }
}

impl Row {
    pub fn dougall(&self, request: &verify::dougall::walk::Request) -> Option<()> {
        use verify::dougall::walk::Request;
        let g = match request {
            Request::Direct(old) => old,
            Request::Ratio(g) => {
                if self.9 != if g.log { "ln2" } else { "G" } {
                    return None;
                }
                return self.tail_goal(&(g.ratio.clone(), g.initial.clone(), 1));
            }
        };
        let (powers, order, name, num, den, atoms) = if g.quadratic {
            ([2, 0, -1, 0], 1, "ln2", 1, 4, [20, 32])
        } else {
            ([0, 0, 0, -1], 2, "G", 16, 27, [1, 20])
        };
        if self.8
            || self.0 != powers
            || self.3 != order
            || self.9 != name
            || self.2 <= 0
            || den * i64::from(self.1) != num * i64::from(self.2)
            || self.11 <= 0
            || g.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let i = atoms.iter().position(|a| *a == id)?;
            weights[i] += q(c.into());
        }
        (g.weights == weights).then_some(())
    }
}

impl Row {
    pub fn central(
        &self,
        (target, initial, step): &verify::series_product::central::Goal,
    ) -> Option<()> {
        if !self.valid(target, verify::series::TargetKind::Log) {
            return None;
        }
        self.tail_goal(&(step.clone(), initial.clone(), 1))
    }
}

impl Row {
    pub fn diagonal(&self, g: &verify::shifted_wz::diagonal::Goal) -> Option<()> {
        if self.8
            || self.3 != 1
            || self.0 != [-1, -1, 1, 0]
            || self.9 != "pi2"
            || self.2 <= 0
            || self.11 <= 0
            || i64::from(self.1) * 27 != i64::from(self.2) * 16
            || g.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut w = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c == 0 {
                continue;
            }
            let index = match id {
                2 => 0,
                27 => 1,
                _ => return None,
            };
            w[index] += q(c.into());
        }
        (g.weights == w).then_some(())
    }
}

impl Row {
    pub fn half_origin(&self, s: &verify::inverse_pi::origin::Goal) -> Option<()> {
        if self.8
            || self.3 != 1
            || self.0 != [-3, 0, 1, 0]
            || self.9 != "pi/r3"
            || self.2 <= 0
            || self.11 <= 0
            || i64::from(self.1) * 9 != i64::from(self.2)
            || s.multiple != q(self.10.into()) / q(self.11.into())
        {
            return None;
        }
        let mut weights = [q(0), q(0)];
        for (id, c) in [(self.4, self.6), (self.5, self.7), (self.12, self.13)] {
            if c != 0 {
                weights[match id {
                    1 => 0,
                    27 => 1,
                    _ => return None,
                }] += q(c.into());
            }
        }
        (weights == s.weights).then_some(())
    }
}
