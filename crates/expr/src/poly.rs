//! Sparse multivariate polynomials over exact BigRational with hard DoS caps.

use crate::ast::Expr;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;
use thiserror::Error;

/// Hard resource limits to prevent exponential blowup / DoS in polynomial expansion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolyLimits {
    pub max_degree: u32,
    pub max_monomials: usize,
}

impl Default for PolyLimits {
    fn default() -> Self {
        Self {
            max_degree: 24,
            max_monomials: 50_000,
        }
    }
}

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum PolyError {
    #[error("power exceeds the coefficient size limit")]
    PowerLimitExceeded,
    #[error("polynomial degree {0} exceeds limit {1}")]
    DegreeLimitExceeded(u32, u32),
    #[error("monomial count {0} exceeds limit {1}")]
    MonomialLimitExceeded(usize, usize),
    #[error("expression is not a polynomial: {0}")]
    NotAPolynomial(String),
    #[error("division by zero polynomial")]
    DivisionByZero,
}

/// Canonical monomial: sorted map from variable name to positive exponent.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
pub struct Monomial(BTreeMap<String, u32>);

impl Monomial {
    pub fn one() -> Self {
        Self(BTreeMap::new())
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut m = BTreeMap::new();
        m.insert(name.into(), 1);
        Self(m)
    }

    pub fn from_powers(powers: BTreeMap<String, u32>) -> Self {
        let filtered = powers.into_iter().filter(|(_, e)| *e > 0).collect();
        Self(filtered)
    }

    pub fn powers(&self) -> &BTreeMap<String, u32> {
        &self.0
    }

    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    pub fn degree(&self) -> u32 {
        self.0.values().copied().fold(0u32, u32::saturating_add)
    }

    pub fn mul(&self, other: &Self, limits: PolyLimits) -> Result<Self, PolyError> {
        let deg = self.degree().saturating_add(other.degree());
        if deg > limits.max_degree {
            return Err(PolyError::DegreeLimitExceeded(deg, limits.max_degree));
        }
        let mut out = self.0.clone();
        for (v, e) in &other.0 {
            *out.entry(v.clone()).or_insert(0) += *e;
        }
        Ok(Self(out))
    }

    pub fn eval_rational(&self, env: &BTreeMap<String, BigRational>) -> Option<BigRational> {
        let mut acc = BigRational::one();
        for (v, &e) in &self.0 {
            let val = env.get(v)?;
            if !crate::ast::power_fits(val, e) {
                return None;
            }
            acc *= val.pow(i32::try_from(e).ok()?);
        }
        Some(acc)
    }
}

/// Sparse multivariate polynomial over `BigRational`.
/// Invariant: no zero coefficients are stored.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Serialize, Deserialize)]
pub struct Poly {
    terms: BTreeMap<Monomial, BigRational>,
}

impl Poly {
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub fn one() -> Self {
        Self::constant(BigRational::one())
    }

    pub fn constant(c: BigRational) -> Self {
        if c.is_zero() {
            return Self::zero();
        }
        let mut terms = BTreeMap::new();
        terms.insert(Monomial::one(), c);
        Self { terms }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::constant(BigRational::from_integer(BigInt::from(n)))
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(Monomial::var(name), BigRational::one());
        Self { terms }
    }

    pub fn terms(&self) -> &BTreeMap<Monomial, BigRational> {
        &self.terms
    }

    pub fn from_terms(mut terms: BTreeMap<Monomial, BigRational>) -> Self {
        terms.retain(|_, c| !c.is_zero());
        Self { terms }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn num_terms(&self) -> usize {
        self.terms.len()
    }

    pub fn degree(&self) -> u32 {
        self.terms.keys().map(Monomial::degree).max().unwrap_or(0)
    }

    pub fn is_homogeneous(&self) -> Option<u32> {
        if self.is_zero() {
            return Some(0);
        }
        let mut iter = self.terms.keys().map(Monomial::degree);
        let first = iter.next()?;
        if iter.all(|d| d == first) {
            Some(first)
        } else {
            None
        }
    }

    pub fn as_constant(&self) -> Option<BigRational> {
        if self.terms.is_empty() {
            return Some(BigRational::zero());
        }
        if self.terms.len() == 1 {
            return self.terms.get(&Monomial::one()).cloned();
        }
        None
    }

    pub fn neg(&self) -> Self {
        let terms = self
            .terms
            .iter()
            .map(|(m, c)| (m.clone(), -c.clone()))
            .collect();
        Self { terms }
    }

    pub fn scale(&self, factor: &BigRational) -> Self {
        if factor.is_zero() || self.is_zero() {
            return Self::zero();
        }
        let terms = self
            .terms
            .iter()
            .map(|(m, c)| (m.clone(), c * factor))
            .collect();
        Self { terms }
    }

    pub fn add(&self, other: &Self, limits: PolyLimits) -> Result<Self, PolyError> {
        let mut terms = self.terms.clone();
        for (m, c) in &other.terms {
            let entry = terms.entry(m.clone()).or_insert_with(BigRational::zero);
            *entry += c;
            if entry.is_zero() {
                terms.remove(m);
            } else if terms.len() > limits.max_monomials {
                return Err(PolyError::MonomialLimitExceeded(
                    terms.len(),
                    limits.max_monomials,
                ));
            }
        }
        Ok(Self { terms })
    }

    pub fn sub(&self, other: &Self, limits: PolyLimits) -> Result<Self, PolyError> {
        self.add(&other.neg(), limits)
    }

    pub fn mul(&self, other: &Self, limits: PolyLimits) -> Result<Self, PolyError> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let max_deg = self.degree().saturating_add(other.degree());
        if max_deg > limits.max_degree {
            return Err(PolyError::DegreeLimitExceeded(max_deg, limits.max_degree));
        }
        let mut terms: BTreeMap<Monomial, BigRational> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let m = m1.mul(m2, limits)?;
                let prod = c1 * c2;
                let entry = terms.entry(m.clone()).or_insert_with(BigRational::zero);
                *entry += prod;
                if entry.is_zero() {
                    terms.remove(&m);
                } else if terms.len() > limits.max_monomials {
                    return Err(PolyError::MonomialLimitExceeded(
                        terms.len(),
                        limits.max_monomials,
                    ));
                }
            }
        }
        Ok(Self { terms })
    }

    pub fn pow(&self, exp: u32, limits: PolyLimits) -> Result<Self, PolyError> {
        if exp == 0 {
            return Ok(Self::one());
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let target_deg = self.degree().saturating_mul(exp);
        if target_deg > limits.max_degree {
            return Err(PolyError::DegreeLimitExceeded(
                target_deg,
                limits.max_degree,
            ));
        }
        if self.terms.values().any(|q| !crate::ast::power_fits(q, exp)) {
            return Err(PolyError::PowerLimitExceeded);
        }
        let mut result = Self::one();
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base, limits)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base, limits)?;
            }
        }
        Ok(result)
    }

    pub fn eval_rational(&self, env: &BTreeMap<String, BigRational>) -> Option<BigRational> {
        let mut sum = BigRational::zero();
        for (m, c) in &self.terms {
            sum += c * m.eval_rational(env)?;
        }
        Some(sum)
    }

    /// Convert a polynomial `Expr` to sparse `Poly` under strict DoS limits.
    pub fn from_expr(expr: &Expr, limits: PolyLimits) -> Result<Self, PolyError> {
        match expr {
            Expr::Num(r) => Ok(Self::constant(r.clone())),
            Expr::Var(name) => Ok(Self::var(name.clone())),
            Expr::Neg(inner) => Ok(Self::from_expr(inner, limits)?.neg()),
            Expr::Add(a, b) => {
                Self::from_expr(a, limits)?.add(&Self::from_expr(b, limits)?, limits)
            }
            Expr::Sub(a, b) => {
                Self::from_expr(a, limits)?.sub(&Self::from_expr(b, limits)?, limits)
            }
            Expr::Mul(a, b) => {
                Self::from_expr(a, limits)?.mul(&Self::from_expr(b, limits)?, limits)
            }
            Expr::Div(a, b) => {
                let p = Self::from_expr(a, limits)?;
                let q = Self::from_expr(b, limits)?;
                if let Some(c) = q.as_constant() {
                    if c.is_zero() {
                        return Err(PolyError::DivisionByZero);
                    }
                    Ok(p.scale(&c.recip()))
                } else {
                    Err(PolyError::NotAPolynomial(format!("division by {b}")))
                }
            }
            Expr::Pow(base, exp) => {
                let exp_poly = Self::from_expr(exp, limits)?;
                let Some(c) = exp_poly.as_constant() else {
                    return Err(PolyError::NotAPolynomial(format!(
                        "non-constant exponent {exp}"
                    )));
                };
                if !c.is_integer() || c.is_negative() {
                    return Err(PolyError::NotAPolynomial(format!(
                        "non-natural exponent {c}"
                    )));
                }
                let Some(n) = c.numer().to_u32() else {
                    return Err(PolyError::DegreeLimitExceeded(u32::MAX, limits.max_degree));
                };
                Self::from_expr(base, limits)?.pow(n, limits)
            }
            Expr::Call(name, _) => Err(PolyError::NotAPolynomial(format!("function call {name}"))),
        }
    }

    /// Convert a rational expression (containing `+`, `-`, `*`, `/`, integer `^`) into
    /// `(numerator, denominator)` polynomials without cancelling common factors.
    /// The denominator is strictly the product of syntactic denominators encountered.
    pub fn rational_from_expr(expr: &Expr, limits: PolyLimits) -> Result<(Self, Self), PolyError> {
        match expr {
            Expr::Num(r) => Ok((Self::constant(r.clone()), Self::one())),
            Expr::Var(name) => Ok((Self::var(name.clone()), Self::one())),
            Expr::Neg(inner) => {
                let (n, d) = Self::rational_from_expr(inner, limits)?;
                Ok((n.neg(), d))
            }
            Expr::Add(a, b) => {
                let (n1, d1) = Self::rational_from_expr(a, limits)?;
                let (n2, d2) = Self::rational_from_expr(b, limits)?;
                if d1 == d2 {
                    Ok((n1.add(&n2, limits)?, d1))
                } else {
                    let num = n1.mul(&d2, limits)?.add(&n2.mul(&d1, limits)?, limits)?;
                    let den = d1.mul(&d2, limits)?;
                    Ok((num, den))
                }
            }
            Expr::Sub(a, b) => {
                let (n1, d1) = Self::rational_from_expr(a, limits)?;
                let (n2, d2) = Self::rational_from_expr(b, limits)?;
                if d1 == d2 {
                    Ok((n1.sub(&n2, limits)?, d1))
                } else {
                    let num = n1.mul(&d2, limits)?.sub(&n2.mul(&d1, limits)?, limits)?;
                    let den = d1.mul(&d2, limits)?;
                    Ok((num, den))
                }
            }
            Expr::Mul(a, b) => {
                let (n1, d1) = Self::rational_from_expr(a, limits)?;
                let (n2, d2) = Self::rational_from_expr(b, limits)?;
                Ok((n1.mul(&n2, limits)?, d1.mul(&d2, limits)?))
            }
            Expr::Div(a, b) => {
                let (n1, d1) = Self::rational_from_expr(a, limits)?;
                let (n2, d2) = Self::rational_from_expr(b, limits)?;
                if n2.is_zero() {
                    return Err(PolyError::DivisionByZero);
                }
                Ok((n1.mul(&d2, limits)?, d1.mul(&n2, limits)?))
            }
            Expr::Pow(base, exp) => {
                let exp_poly = Self::from_expr(exp, limits)?;
                let Some(c) = exp_poly.as_constant() else {
                    return Err(PolyError::NotAPolynomial(format!(
                        "non-constant exponent {exp}"
                    )));
                };
                if !c.is_integer() {
                    return Err(PolyError::NotAPolynomial(format!(
                        "non-integer exponent {c}"
                    )));
                }
                let (n, d) = Self::rational_from_expr(base, limits)?;
                let Some(abs_e) = c.numer().abs().to_u32() else {
                    return Err(PolyError::DegreeLimitExceeded(u32::MAX, limits.max_degree));
                };
                if c.is_negative() {
                    if n.is_zero() {
                        return Err(PolyError::DivisionByZero);
                    }
                    Ok((d.pow(abs_e, limits)?, n.pow(abs_e, limits)?))
                } else {
                    Ok((n.pow(abs_e, limits)?, d.pow(abs_e, limits)?))
                }
            }
            Expr::Call(name, _) => Err(PolyError::NotAPolynomial(format!("function call {name}"))),
        }
    }

    pub fn to_expr(&self) -> Expr {
        if self.terms.is_empty() {
            return Expr::Num(BigRational::zero());
        }
        let terms: Vec<Expr> = self
            .terms
            .iter()
            .map(|(m, c)| monomial_term_to_expr(m, c))
            .collect();
        balanced_add(&terms)
    }
}

fn balanced_add(terms: &[Expr]) -> Expr {
    match terms.len() {
        0 => Expr::Num(BigRational::zero()),
        1 => terms[0].clone(),
        n => {
            let mid = n / 2;
            Expr::Add(
                Box::new(balanced_add(&terms[..mid])),
                Box::new(balanced_add(&terms[mid..])),
            )
        }
    }
}

fn monomial_term_to_expr(m: &Monomial, c: &BigRational) -> Expr {
    if m.is_one() {
        return Expr::Num(c.clone());
    }
    let mut factors: Vec<Expr> = Vec::new();
    if !c.is_one() {
        factors.push(Expr::Num(c.clone()));
    }
    for (v, &e) in m.powers() {
        if e == 1 {
            factors.push(Expr::Var(v.clone()));
        } else {
            factors.push(Expr::Pow(
                Box::new(Expr::Var(v.clone())),
                Box::new(Expr::Num(BigRational::from_integer(BigInt::from(e)))),
            ));
        }
    }
    let mut iter = factors.into_iter();
    let Some(first) = iter.next() else {
        return Expr::Num(BigRational::one());
    };
    iter.fold(first, |acc, f| Expr::Mul(Box::new(acc), Box::new(f)))
}

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_expr())
    }
}
