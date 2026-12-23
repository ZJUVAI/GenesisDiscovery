//! Safe mathematical expression AST, canonical printing, exact & interval evaluation.

use crate::interval::{Interval, IntervalError};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use thiserror::Error;

const TRANSCENDENTAL_FNS: &[&str] = &[
    "ln", "log", "exp", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh",
];

/// A constant power has polynomial degree zero. Bound the size of its
/// numerator and denominator before exact exponentiation.
pub(crate) fn power_fits(q: &BigRational, exponent: u32) -> bool {
    let bits = q.numer().bits().max(q.denom().bits());
    bits <= 1 || bits.saturating_mul(u64::from(exponent)) <= 65_536
}

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum EvalError {
    #[error("unbound variable: {0}")]
    UnboundVar(String),
    #[error("division by zero")]
    DivisionByZero,
    #[error("non-rational or unsupported operation in exact rational evaluation: {0}")]
    NonRational(String),
    #[error("unsupported transcendental function in exact evaluation: {0}")]
    UnsupportedTranscendental(String),
    #[error("interval error: {0}")]
    Interval(#[from] IntervalError),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Expr {
    Num(BigRational),
    Var(String),
    Neg(Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Pow(Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
}

/// A direct root or a composition of two root lifts. Both degrees stay
/// within the verifier limit. The second degree is 1 for a direct lift.
pub(crate) fn root_degrees(q: u32) -> Option<(u32, u32)> {
    if (2..=8).contains(&q) {
        return Some((q, 1));
    }
    (2..=8)
        .find(|&d| q.is_multiple_of(d) && (2..=8).contains(&(q / d)))
        .map(|d| (d, q / d))
}

impl Expr {
    pub fn int(n: i64) -> Self {
        Self::Num(BigRational::from_integer(BigInt::from(n)))
    }

    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub fn mk_add(a: Self, b: Self) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }

    pub fn mk_sub(a: Self, b: Self) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }

    pub fn mk_mul(a: Self, b: Self) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }

    pub fn mk_div(a: Self, b: Self) -> Self {
        Self::Div(Box::new(a), Box::new(b))
    }

    pub fn mk_pow(a: Self, b: Self) -> Self {
        Self::Pow(Box::new(a), Box::new(b))
    }

    pub fn mk_neg(a: Self) -> Self {
        Self::Neg(Box::new(a))
    }

    pub fn free_vars(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    fn collect_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::Num(_) => {}
            Self::Var(v) => {
                out.insert(v.clone());
            }
            Self::Neg(a) => a.collect_vars(out),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Pow(a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            Self::Call(_, args) => {
                for a in args {
                    a.collect_vars(out);
                }
            }
        }
    }

    /// Collect all syntactic denominators appearing anywhere in this expression.
    /// Includes `b` in `a / b` and `base` in `base ^ exp` when `exp` is a negative constant.
    pub fn denominators(&self) -> Vec<Expr> {
        let mut out = Vec::new();
        self.collect_denominators(&mut out);
        out
    }

    fn collect_denominators(&self, out: &mut Vec<Expr>) {
        match self {
            Self::Num(_) | Self::Var(_) => {}
            Self::Neg(a) => a.collect_denominators(out),
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) => {
                a.collect_denominators(out);
                b.collect_denominators(out);
            }
            Self::Div(a, b) => {
                a.collect_denominators(out);
                b.collect_denominators(out);
                out.push((**b).clone());
            }
            Self::Pow(base, exp) => {
                base.collect_denominators(out);
                exp.collect_denominators(out);
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && r.is_negative()
                {
                    out.push((**base).clone());
                }
            }
            Self::Call(_, args) => {
                for a in args {
                    a.collect_denominators(out);
                }
            }
        }
    }

    /// Collect all `sqrt(arg)` radicands appearing anywhere in this expression.
    pub fn sqrt_radicands(&self) -> Vec<Expr> {
        let mut out = Vec::new();
        self.collect_sqrt_radicands(&mut out);
        out
    }

    fn collect_sqrt_radicands(&self, out: &mut Vec<Expr>) {
        match self {
            Self::Num(_) | Self::Var(_) => {}
            Self::Neg(a) => a.collect_sqrt_radicands(out),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Pow(a, b) => {
                a.collect_sqrt_radicands(out);
                b.collect_sqrt_radicands(out);
            }
            Self::Call(name, args) => {
                if name == "sqrt" && args.len() == 1 {
                    out.push(args[0].clone());
                }
                for a in args {
                    a.collect_sqrt_radicands(out);
                }
            }
        }
    }

    pub fn has_radicals(&self) -> bool {
        match self {
            Self::Num(_) | Self::Var(_) => false,
            Self::Neg(a) => a.has_radicals(),
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Div(a, b) => {
                a.has_radicals() || b.has_radicals()
            }
            Self::Pow(base, exp) => {
                let frac_exp =
                    matches!(exp.eval_rational(&BTreeMap::new()), Ok(r) if !r.is_integer());
                frac_exp || base.has_radicals() || exp.has_radicals()
            }
            Self::Call(name, args) => name == "sqrt" || args.iter().any(Self::has_radicals),
        }
    }

    pub fn has_transcendental(&self) -> bool {
        match self {
            Self::Num(_) | Self::Var(_) => false,
            Self::Neg(a) => a.has_transcendental(),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Pow(a, b) => a.has_transcendental() || b.has_transcendental(),
            Self::Call(name, args) => {
                TRANSCENDENTAL_FNS.contains(&name.as_str())
                    || args.iter().any(Self::has_transcendental)
            }
        }
    }

    pub fn has_abs(&self) -> bool {
        match self {
            Self::Num(_) | Self::Var(_) => false,
            Self::Neg(a) => a.has_abs(),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Pow(a, b) => a.has_abs() || b.has_abs(),
            Self::Call(name, args) => {
                (name == "abs" && args.len() == 1) || args.iter().any(Self::has_abs)
            }
        }
    }

    /// Collect all arguments `arg` of `abs(arg)` in innermost-first (post-order) traversal.
    pub fn abs_args(&self) -> Vec<Expr> {
        let mut out = Vec::new();
        self.collect_abs_args(&mut out);
        out
    }

    fn collect_abs_args(&self, out: &mut Vec<Expr>) {
        match self {
            Self::Num(_) | Self::Var(_) => {}
            Self::Neg(a) => a.collect_abs_args(out),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::Div(a, b)
            | Self::Pow(a, b) => {
                a.collect_abs_args(out);
                b.collect_abs_args(out);
            }
            Self::Call(name, args) => {
                for a in args {
                    a.collect_abs_args(out);
                }
                if name == "abs" && args.len() == 1 && !out.contains(&args[0]) {
                    out.push(args[0].clone());
                }
            }
        }
    }

    /// Replace every `abs(target_arg)` with `replacement` (bottom-up).
    pub fn replace_abs(&self, target_arg: &Self, replacement: &Self) -> Self {
        match self {
            Self::Num(_) | Self::Var(_) => self.clone(),
            Self::Neg(a) => Self::Neg(Box::new(a.replace_abs(target_arg, replacement))),
            Self::Add(a, b) => Self::Add(
                Box::new(a.replace_abs(target_arg, replacement)),
                Box::new(b.replace_abs(target_arg, replacement)),
            ),
            Self::Sub(a, b) => Self::Sub(
                Box::new(a.replace_abs(target_arg, replacement)),
                Box::new(b.replace_abs(target_arg, replacement)),
            ),
            Self::Mul(a, b) => Self::Mul(
                Box::new(a.replace_abs(target_arg, replacement)),
                Box::new(b.replace_abs(target_arg, replacement)),
            ),
            Self::Div(a, b) => Self::Div(
                Box::new(a.replace_abs(target_arg, replacement)),
                Box::new(b.replace_abs(target_arg, replacement)),
            ),
            Self::Pow(a, b) => Self::Pow(
                Box::new(a.replace_abs(target_arg, replacement)),
                Box::new(b.replace_abs(target_arg, replacement)),
            ),
            Self::Call(name, args) => {
                let new_args: Vec<Self> = args
                    .iter()
                    .map(|a| a.replace_abs(target_arg, replacement))
                    .collect();
                if name == "abs" && new_args.len() == 1 && &new_args[0] == target_arg {
                    replacement.clone()
                } else {
                    Self::Call(name.clone(), new_args)
                }
            }
        }
    }

    /// Replace every exact subtree equal to `target` with `replacement`.
    pub fn replace_subtree(&self, target: &Self, replacement: &Self) -> Self {
        if self == target {
            return replacement.clone();
        }
        match self {
            Self::Num(_) | Self::Var(_) => self.clone(),
            Self::Neg(a) => Self::Neg(Box::new(a.replace_subtree(target, replacement))),
            Self::Add(a, b) => Self::Add(
                Box::new(a.replace_subtree(target, replacement)),
                Box::new(b.replace_subtree(target, replacement)),
            ),
            Self::Sub(a, b) => Self::Sub(
                Box::new(a.replace_subtree(target, replacement)),
                Box::new(b.replace_subtree(target, replacement)),
            ),
            Self::Mul(a, b) => Self::Mul(
                Box::new(a.replace_subtree(target, replacement)),
                Box::new(b.replace_subtree(target, replacement)),
            ),
            Self::Div(a, b) => Self::Div(
                Box::new(a.replace_subtree(target, replacement)),
                Box::new(b.replace_subtree(target, replacement)),
            ),
            Self::Pow(a, b) => Self::Pow(
                Box::new(a.replace_subtree(target, replacement)),
                Box::new(b.replace_subtree(target, replacement)),
            ),
            Self::Call(name, args) => Self::Call(
                name.clone(),
                args.iter()
                    .map(|a| a.replace_subtree(target, replacement))
                    .collect(),
            ),
        }
    }

    /// Collect all `(radicand, root_degree)` pairs for fractional powers `base^(p/k)`
    /// where the denominator fits one or two root lifts.
    pub fn frac_power_radicands(&self) -> Vec<(Expr, u32)> {
        let mut out = Vec::new();
        self.collect_frac_powers(&mut out);
        out
    }

    fn collect_frac_powers(&self, out: &mut Vec<(Expr, u32)>) {
        match self {
            Self::Num(_) | Self::Var(_) => {}
            Self::Neg(a) => a.collect_frac_powers(out),
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Div(a, b) => {
                a.collect_frac_powers(out);
                b.collect_frac_powers(out);
            }
            Self::Pow(base, exp) => {
                base.collect_frac_powers(out);
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && !r.is_integer()
                    && r.is_positive()
                    && let Some((inner, outer)) = r.denom().to_u32().and_then(root_degrees)
                {
                    out.push((base.as_ref().clone(), inner));
                    if outer > 1 {
                        let root = Self::mk_pow(
                            base.as_ref().clone(),
                            Self::mk_div(Self::int(1), Self::int(i64::from(inner))),
                        );
                        out.push((root, outer));
                    }
                }
            }
            Self::Call(_, args) => {
                for a in args {
                    a.collect_frac_powers(out);
                }
            }
        }
    }

    /// Replace all occurrences of `radicand^(p/deg)` (and `sqrt(radicand)` when `deg == 2`)
    /// with `var` (when `p == 1`) or `var^p` (when `p > 1`).
    pub fn replace_frac_power(&self, radicand: &Expr, deg: u32, var: &str) -> Self {
        match self {
            Self::Num(_) | Self::Var(_) => self.clone(),
            Self::Neg(a) => Self::Neg(Box::new(a.replace_frac_power(radicand, deg, var))),
            Self::Add(a, b) => Self::Add(
                Box::new(a.replace_frac_power(radicand, deg, var)),
                Box::new(b.replace_frac_power(radicand, deg, var)),
            ),
            Self::Sub(a, b) => Self::Sub(
                Box::new(a.replace_frac_power(radicand, deg, var)),
                Box::new(b.replace_frac_power(radicand, deg, var)),
            ),
            Self::Mul(a, b) => Self::Mul(
                Box::new(a.replace_frac_power(radicand, deg, var)),
                Box::new(b.replace_frac_power(radicand, deg, var)),
            ),
            Self::Div(a, b) => Self::Div(
                Box::new(a.replace_frac_power(radicand, deg, var)),
                Box::new(b.replace_frac_power(radicand, deg, var)),
            ),
            Self::Pow(base, exp) => {
                let b_rep = base.replace_frac_power(radicand, deg, var);
                if b_rep == *radicand
                    && let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && !r.is_integer()
                    && r.is_positive()
                    && let Some((inner, outer)) = r.denom().to_u32().and_then(root_degrees)
                    && inner == deg
                    && let Some(p) = r.numer().to_u32()
                    && (1..=8).contains(&p)
                {
                    if outer > 1 {
                        return Self::mk_pow(
                            Self::var(var),
                            Self::mk_div(Self::int(i64::from(p)), Self::int(i64::from(outer))),
                        );
                    }
                    return if p == 1 {
                        Self::Var(var.to_string())
                    } else {
                        Self::mk_pow(Self::Var(var.to_string()), Self::int(p as i64))
                    };
                }
                Self::Pow(
                    Box::new(b_rep),
                    Box::new(exp.replace_frac_power(radicand, deg, var)),
                )
            }
            Self::Call(name, args) => {
                if deg == 2 && name == "sqrt" && args.len() == 1 {
                    let a_rep = args[0].replace_frac_power(radicand, deg, var);
                    if a_rep == *radicand {
                        return Self::Var(var.to_string());
                    }
                    return Self::Call(name.clone(), vec![a_rep]);
                }
                Self::Call(
                    name.clone(),
                    args.iter()
                        .map(|a| a.replace_frac_power(radicand, deg, var))
                        .collect(),
                )
            }
        }
    }

    pub fn substitute(&self, map: &BTreeMap<String, Expr>) -> Self {
        match self {
            Self::Num(_) => self.clone(),
            Self::Var(v) => map.get(v).cloned().unwrap_or_else(|| self.clone()),
            Self::Neg(a) => Self::Neg(Box::new(a.substitute(map))),
            Self::Add(a, b) => Self::Add(Box::new(a.substitute(map)), Box::new(b.substitute(map))),
            Self::Sub(a, b) => Self::Sub(Box::new(a.substitute(map)), Box::new(b.substitute(map))),
            Self::Mul(a, b) => Self::Mul(Box::new(a.substitute(map)), Box::new(b.substitute(map))),
            Self::Div(a, b) => Self::Div(Box::new(a.substitute(map)), Box::new(b.substitute(map))),
            Self::Pow(a, b) => Self::Pow(Box::new(a.substitute(map)), Box::new(b.substitute(map))),
            Self::Call(name, args) => Self::Call(
                name.clone(),
                args.iter().map(|a| a.substitute(map)).collect(),
            ),
        }
    }

    /// Exact `BigRational` evaluation (no radicals or transcendentals).
    pub fn eval_rational(
        &self,
        env: &BTreeMap<String, BigRational>,
    ) -> Result<BigRational, EvalError> {
        match self {
            Self::Num(r) => Ok(r.clone()),
            Self::Var(v) => env
                .get(v)
                .cloned()
                .ok_or_else(|| EvalError::UnboundVar(v.clone())),
            Self::Neg(a) => Ok(-a.eval_rational(env)?),
            Self::Add(a, b) => Ok(a.eval_rational(env)? + b.eval_rational(env)?),
            Self::Sub(a, b) => Ok(a.eval_rational(env)? - b.eval_rational(env)?),
            Self::Mul(a, b) => Ok(a.eval_rational(env)? * b.eval_rational(env)?),
            Self::Div(a, b) => {
                let denom = b.eval_rational(env)?;
                if denom.is_zero() {
                    return Err(EvalError::DivisionByZero);
                }
                Ok(a.eval_rational(env)? / denom)
            }
            Self::Pow(base, exp) => {
                let b = base.eval_rational(env)?;
                let e = exp.eval_rational(env)?;
                if !e.is_integer() {
                    return Err(EvalError::NonRational(format!("fractional exponent {e}")));
                }
                let Some(ei) = e.numer().to_i32() else {
                    return Err(EvalError::NonRational(format!("exponent out of range {e}")));
                };
                if ei.unsigned_abs() > 256 {
                    return Err(EvalError::NonRational(format!("exponent too large {ei}")));
                }
                if b.is_zero() && ei < 0 {
                    return Err(EvalError::DivisionByZero);
                }
                if !power_fits(&b, ei.unsigned_abs()) {
                    return Err(EvalError::NonRational("power size limit".into()));
                }
                Ok(b.pow(ei))
            }
            Self::Call(name, args) => {
                if name == "abs" && args.len() == 1 {
                    return Ok(args[0].eval_rational(env)?.abs());
                }
                if TRANSCENDENTAL_FNS.contains(&name.as_str()) {
                    return Err(EvalError::UnsupportedTranscendental(name.clone()));
                }
                Err(EvalError::NonRational(format!("function {name}")))
            }
        }
    }

    /// Exact certified `BigRational` interval evaluation (supports `sqrt`, `abs`, and integer powers).
    pub fn eval_interval(
        &self,
        env: &BTreeMap<String, Interval>,
        precision_bits: u32,
    ) -> Result<Interval, EvalError> {
        match self {
            Self::Num(r) => Ok(Interval::point(r.clone())),
            Self::Var(v) => env
                .get(v)
                .cloned()
                .ok_or_else(|| EvalError::UnboundVar(v.clone())),
            Self::Neg(a) => Ok(a.eval_interval(env, precision_bits)?.neg()),
            Self::Add(a, b) => Ok(a
                .eval_interval(env, precision_bits)?
                .add(&b.eval_interval(env, precision_bits)?)),
            Self::Sub(a, b) => Ok(a
                .eval_interval(env, precision_bits)?
                .sub(&b.eval_interval(env, precision_bits)?)),
            Self::Mul(a, b) => Ok(a
                .eval_interval(env, precision_bits)?
                .mul(&b.eval_interval(env, precision_bits)?)),
            Self::Div(a, b) => {
                let lhs = a.eval_interval(env, precision_bits)?;
                let rhs = b.eval_interval(env, precision_bits)?;
                Ok(lhs.div(&rhs)?)
            }
            Self::Pow(base, exp) => {
                let b = base.eval_interval(env, precision_bits)?;
                let e = exp.eval_interval(env, precision_bits)?;
                if e.lo() != e.hi() {
                    return Err(EvalError::Interval(IntervalError::UnsupportedExponent));
                }
                let r = e.lo();
                if r.is_integer() {
                    let Some(ei) = r.numer().to_i32() else {
                        return Err(EvalError::Interval(IntervalError::UnsupportedExponent));
                    };
                    if ei.unsigned_abs() > 256 {
                        return Err(EvalError::Interval(IntervalError::UnsupportedExponent));
                    }
                    return Ok(b.pow_i32(ei)?);
                }
                // Handle rational exponents p/q (q in 2..=256) via exact certified nth_root + pow.
                if let Some(q) = r.denom().to_u32()
                    && (2..=256).contains(&q)
                {
                    let Some(p) = r.numer().to_i32() else {
                        return Err(EvalError::Interval(IntervalError::UnsupportedExponent));
                    };
                    if p.unsigned_abs() > 256 {
                        return Err(EvalError::Interval(IntervalError::UnsupportedExponent));
                    }
                    let root = b.nth_root(q, precision_bits)?;
                    return Ok(root.pow_i32(p)?);
                }
                Err(EvalError::Interval(IntervalError::UnsupportedExponent))
            }
            Self::Call(name, args) => {
                if name == "sqrt" && args.len() == 1 {
                    let inner = args[0].eval_interval(env, precision_bits)?;
                    return Ok(inner.sqrt(precision_bits)?);
                }
                if name == "abs" && args.len() == 1 {
                    let inner = args[0].eval_interval(env, precision_bits)?;
                    return Ok(inner.abs());
                }
                if TRANSCENDENTAL_FNS.contains(&name.as_str()) {
                    return Err(EvalError::UnsupportedTranscendental(name.clone()));
                }
                Err(EvalError::NonRational(format!("function {name}")))
            }
        }
    }

    /// Floating-point evaluation for numerical search ONLY (never for accept/reject).
    pub fn eval_f64(&self, env: &BTreeMap<String, f64>) -> Option<f64> {
        let val = match self {
            Self::Num(r) => r.to_f64()?,
            Self::Var(v) => *env.get(v)?,
            Self::Neg(a) => -a.eval_f64(env)?,
            Self::Add(a, b) => a.eval_f64(env)? + b.eval_f64(env)?,
            Self::Sub(a, b) => a.eval_f64(env)? - b.eval_f64(env)?,
            Self::Mul(a, b) => a.eval_f64(env)? * b.eval_f64(env)?,
            Self::Div(a, b) => {
                let d = b.eval_f64(env)?;
                if d == 0.0 {
                    return None;
                }
                a.eval_f64(env)? / d
            }
            Self::Pow(base, exp) => base.eval_f64(env)?.powf(exp.eval_f64(env)?),
            Self::Call(name, args) => match (name.as_str(), args.as_slice()) {
                ("sqrt", [a]) => a.eval_f64(env)?.sqrt(),
                ("abs", [a]) => a.eval_f64(env)?.abs(),
                ("ln" | "log", [a]) => a.eval_f64(env)?.ln(),
                ("exp", [a]) => a.eval_f64(env)?.exp(),
                ("sin", [a]) => a.eval_f64(env)?.sin(),
                ("cos", [a]) => a.eval_f64(env)?.cos(),
                ("tan", [a]) => a.eval_f64(env)?.tan(),
                _ => return None,
            },
        };
        val.is_finite().then_some(val)
    }

    fn precedence(&self) -> u8 {
        match self {
            Self::Add(_, _) | Self::Sub(_, _) => 1,
            Self::Mul(_, _) | Self::Div(_, _) => 2,
            Self::Neg(_) => 3,
            Self::Pow(_, _) => 4,
            Self::Num(r) if !r.is_integer() || r.is_negative() => 2,
            Self::Num(_) | Self::Var(_) | Self::Call(_, _) => 5,
        }
    }

    fn fmt_with_prec(
        &self,
        f: &mut fmt::Formatter<'_>,
        parent_prec: u8,
        right_child: bool,
    ) -> fmt::Result {
        let my_prec = self.precedence();
        let need_parens = my_prec < parent_prec || (right_child && my_prec == parent_prec);
        if need_parens {
            write!(f, "(")?;
        }
        match self {
            Self::Num(r) => {
                if r.is_integer() {
                    write!(f, "{}", r.numer())?;
                } else {
                    write!(f, "{}/{}", r.numer(), r.denom())?;
                }
            }
            Self::Var(v) => write!(f, "{v}")?,
            Self::Neg(a) => {
                write!(f, "-")?;
                a.fmt_with_prec(f, 4, false)?;
            }
            Self::Add(a, b) => {
                a.fmt_with_prec(f, 1, false)?;
                write!(f, " + ")?;
                b.fmt_with_prec(f, 1, false)?;
            }
            Self::Sub(a, b) => {
                a.fmt_with_prec(f, 1, false)?;
                write!(f, " - ")?;
                b.fmt_with_prec(f, 1, true)?;
            }
            Self::Mul(a, b) => {
                a.fmt_with_prec(f, 2, false)?;
                write!(f, "*")?;
                b.fmt_with_prec(f, 2, false)?;
            }
            Self::Div(a, b) => {
                a.fmt_with_prec(f, 2, false)?;
                write!(f, "/")?;
                b.fmt_with_prec(f, 2, true)?;
            }
            Self::Pow(a, b) => {
                a.fmt_with_prec(f, 5, false)?;
                write!(f, "^")?;
                b.fmt_with_prec(f, 4, true)?;
            }
            Self::Call(name, args) => {
                write!(f, "{name}(")?;
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    arg.fmt_with_prec(f, 0, false)?;
                }
                write!(f, ")")?;
            }
        }
        if need_parens {
            write!(f, ")")?;
        }
        Ok(())
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_with_prec(f, 0, false)
    }
}
