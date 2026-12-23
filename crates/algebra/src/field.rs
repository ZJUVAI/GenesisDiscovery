//! Fallible exact arithmetic. Failure indicates an invalid operation or a budget limit.
use expr::Algebraic;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::cmp::Ordering;

pub trait Ring: Clone {
    fn integer(n: i64) -> Option<Self>;
    fn plus(&self, r: &Self) -> Option<Self>;
    fn minus(&self, r: &Self) -> Option<Self>;
    fn times(&self, r: &Self) -> Option<Self>;
    fn zero_test(&self) -> Option<bool>;
}
pub trait Field: Ring {
    fn quotient(&self, r: &Self) -> Option<Self>;
}
pub trait OrderedField: Field {
    fn signum(&self) -> Option<Ordering>;
}
impl Ring for Q {
    fn integer(n: i64) -> Option<Self> {
        Some(Q::from_integer(n.into()))
    }
    fn plus(&self, r: &Self) -> Option<Self> {
        Some(self + r)
    }
    fn minus(&self, r: &Self) -> Option<Self> {
        Some(self - r)
    }
    fn times(&self, r: &Self) -> Option<Self> {
        Some(self * r)
    }
    fn zero_test(&self) -> Option<bool> {
        Some(self.is_zero())
    }
}
impl Field for Q {
    fn quotient(&self, r: &Self) -> Option<Self> {
        (!r.is_zero()).then(|| self / r)
    }
}
impl OrderedField for Q {
    fn signum(&self) -> Option<Ordering> {
        Some(self.cmp(&Q::zero()))
    }
}
impl Ring for Algebraic {
    fn integer(n: i64) -> Option<Self> {
        Self::rational(Q::integer(n)?)
    }
    fn plus(&self, r: &Self) -> Option<Self> {
        self.add(r)
    }
    fn minus(&self, r: &Self) -> Option<Self> {
        self.sub(r)
    }
    fn times(&self, r: &Self) -> Option<Self> {
        self.mul(r)
    }
    fn zero_test(&self) -> Option<bool> {
        Some(self.sign()?.is_eq())
    }
}
impl Field for Algebraic {
    fn quotient(&self, r: &Self) -> Option<Self> {
        self.div(r)
    }
}
impl OrderedField for Algebraic {
    fn signum(&self) -> Option<Ordering> {
        self.sign()
    }
}

#[derive(Clone, Debug)]
pub struct Polynomial<C>(Vec<C>);
impl<C: Ring> Polynomial<C> {
    pub fn new(mut v: Vec<C>) -> Option<Self> {
        if v.len() > 257 {
            return None;
        }
        while let Some(a) = v.last() {
            if !a.zero_test()? {
                break;
            }
            v.pop();
        }
        Some(Self(v))
    }
    pub fn coefficients(&self) -> &[C] {
        &self.0
    }
    pub fn eval(&self, x: &C) -> Option<C> {
        self.0
            .iter()
            .rev()
            .try_fold(C::integer(0)?, |a, b| a.times(x)?.plus(b))
    }
    fn combine(&self, r: &Self, op: fn(&C, &C) -> Option<C>) -> Option<Self> {
        let z = C::integer(0)?;
        Self::new(
            (0..self.0.len().max(r.0.len()))
                .map(|i| op(self.0.get(i).unwrap_or(&z), r.0.get(i).unwrap_or(&z)))
                .collect::<Option<_>>()?,
        )
    }
}
impl<C: Ring> Ring for Polynomial<C> {
    fn integer(n: i64) -> Option<Self> {
        Self::new(vec![C::integer(n)?])
    }
    fn plus(&self, r: &Self) -> Option<Self> {
        self.combine(r, C::plus)
    }
    fn minus(&self, r: &Self) -> Option<Self> {
        self.combine(r, C::minus)
    }
    fn zero_test(&self) -> Option<bool> {
        Some(self.0.is_empty())
    }
    fn times(&self, r: &Self) -> Option<Self> {
        if self.0.is_empty() || r.0.is_empty() {
            return Self::new(vec![]);
        }
        let n = self.0.len() + r.0.len() - 1;
        if n > 257 {
            return None;
        }
        let mut v = vec![C::integer(0)?; n];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in r.0.iter().enumerate() {
                v[i + j] = v[i + j].plus(&a.times(b)?)?
            }
        }
        Self::new(v)
    }
}
impl<C: Field> Polynomial<C> {
    pub fn div_rem(&self, b: &Self) -> Option<(Self, Self)> {
        let lead = b.0.last()?;
        let mut rem = self.clone();
        let mut q = vec![C::integer(0)?; self.0.len()];
        while rem.0.len() >= b.0.len() {
            let k = rem.0.len() - b.0.len();
            q[k] = rem.0.last()?.quotient(lead)?;
            for (j, c) in b.0.iter().enumerate() {
                rem.0[k + j] = rem.0[k + j].minus(&q[k].times(c)?)?
            }
            rem = Self::new(rem.0)?;
            if rem.0.len() >= k + b.0.len() {
                return None;
            }
        }
        Some((Self::new(q)?, rem))
    }
}

/// A formal fraction. Keep the source expression's domain separately.
#[derive(Clone, Debug)]
pub struct Fraction<C>(Polynomial<C>, Polynomial<C>);
impl<C: Field> Fraction<C> {
    pub fn new(n: Polynomial<C>, d: Polynomial<C>) -> Option<Self> {
        (!d.zero_test()?).then_some(Self(n, d))
    }
    pub fn eval(&self, x: &C) -> Option<C> {
        self.0.eval(x)?.quotient(&self.1.eval(x)?)
    }
}
impl<C: Field> Ring for Fraction<C> {
    fn integer(n: i64) -> Option<Self> {
        Self::new(Polynomial::integer(n)?, Polynomial::integer(1)?)
    }
    fn plus(&self, b: &Self) -> Option<Self> {
        Self::new(
            self.0.times(&b.1)?.plus(&b.0.times(&self.1)?)?,
            self.1.times(&b.1)?,
        )
    }
    fn minus(&self, b: &Self) -> Option<Self> {
        Self::new(
            self.0.times(&b.1)?.minus(&b.0.times(&self.1)?)?,
            self.1.times(&b.1)?,
        )
    }
    fn times(&self, b: &Self) -> Option<Self> {
        Self::new(self.0.times(&b.0)?, self.1.times(&b.1)?)
    }
    fn zero_test(&self) -> Option<bool> {
        self.0.zero_test()
    }
}
impl<C: Field> Field for Fraction<C> {
    fn quotient(&self, b: &Self) -> Option<Self> {
        Self::new(self.0.times(&b.1)?, self.1.times(&b.0)?)
    }
}

pub struct Ldlt<C> {
    pub lower: Vec<Vec<C>>,
    pub diagonal: Vec<C>,
}
pub fn ldlt<C: OrderedField>(matrix: &[Vec<C>]) -> Option<Ldlt<C>> {
    let n = matrix.len();
    if n > 16 || matrix.iter().any(|row| row.len() != n) {
        return None;
    }
    for (i, row) in matrix.iter().enumerate() {
        for (j, v) in row.iter().take(i).enumerate() {
            if !v.minus(&matrix[j][i])?.zero_test()? {
                return None;
            }
        }
    }
    let mut a = matrix.to_vec();
    let mut lower = vec![vec![C::integer(0)?; n]; n];
    let mut diagonal = vec![];
    for k in 0..n {
        lower[k][k] = C::integer(1)?;
        let pivot = a[k][k].clone();
        let sign = pivot.signum()?;
        if sign.is_lt() {
            return None;
        }
        for i in k + 1..n {
            if a[i][k].zero_test()? {
                continue;
            }
            if sign.is_eq() {
                return None;
            }
            lower[i][k] = a[i][k].quotient(&pivot)?;
            for j in k + 1..=i {
                if !a[j][k].zero_test()? {
                    a[i][j] = a[i][j].minus(&lower[i][k].times(&a[j][k])?)?
                }
            }
        }
        diagonal.push(pivot);
    }
    Some(Ldlt { lower, diagonal })
}
