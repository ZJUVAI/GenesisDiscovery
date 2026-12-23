//! Arithmetic in Q(alpha) for one specified real embedding.
//! The defining polynomial need not be irreducible. Test zero at the selected
//! root before division. Remove factors disjoint from this root.
use crate::field::{Field, OrderedField, Polynomial, Ring};
use expr::{Algebraic, Interval, Sturm};
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::{cmp::Ordering, sync::Arc};

type P = Polynomial<Q>;
#[derive(Debug)]
pub struct Extension {
    root: Algebraic,
    modulus: P,
}
#[derive(Clone, Debug)]
pub struct Element {
    field: Option<Arc<Extension>>,
    value: P,
}
impl Extension {
    pub fn new(coefficients: Vec<Q>, lo: Q, hi: Q) -> Option<Arc<Self>> {
        let root = Algebraic::isolate(coefficients.clone(), lo, hi)?;
        // Remove repeated factors before constructing a tensor power basis.
        let polynomial = P::new(coefficients)?;
        let mut gcd = polynomial.clone();
        let mut derivative = P::new(
            polynomial
                .coefficients()
                .iter()
                .enumerate()
                .skip(1)
                .map(|(i, c)| c * Q::from_integer(i.into()))
                .collect(),
        )?;
        while !derivative.zero_test()? {
            let rem = gcd.div_rem(&derivative)?.1;
            gcd = derivative;
            derivative = rem;
        }
        let modulus = if gcd.coefficients().len() > 1 {
            polynomial.div_rem(&gcd)?.0
        } else {
            polynomial
        };
        Some(Arc::new(Self { root, modulus }))
    }
    pub fn element(self: &Arc<Self>, coefficients: Vec<Q>) -> Option<Element> {
        Element::reduce(Some(self.clone()), P::new(coefficients)?)
    }
    pub fn generator(self: &Arc<Self>) -> Option<Element> {
        self.element(vec![Q::zero(), Q::integer(1)?])
    }
}
impl Element {
    pub fn coefficients(&self) -> &[Q] {
        self.value.coefficients()
    }
    fn reduce(field: Option<Arc<Extension>>, value: P) -> Option<Self> {
        let value = if let Some(f) = &field {
            value.div_rem(&f.modulus)?.1
        } else {
            value
        };
        if value
            .coefficients()
            .iter()
            .any(|q| q.numer().bits() > 4096 || q.denom().bits() > 4096)
        {
            return None;
        }
        Some(Self { field, value })
    }
    fn common(&self, b: &Self) -> Option<Option<Arc<Extension>>> {
        match (&self.field, &b.field) {
            (Some(a), Some(b)) if !Arc::ptr_eq(a, b) => None,
            _ => Some(self.field.clone().or_else(|| b.field.clone())),
        }
    }
    fn inverse(&self) -> Option<Self> {
        if self.zero_test()? {
            return None;
        }
        let one = P::integer(1)?;
        let Some(f) = &self.field else {
            return Self::reduce(None, one.div_rem(&self.value)?.0);
        };
        let mut modulus = f.modulus.clone();
        loop {
            let (mut a, mut b) = (modulus.clone(), self.value.clone());
            let (mut u, mut v) = (P::integer(0)?, one.clone());
            while !b.zero_test()? {
                let (q, r) = a.div_rem(&b)?;
                (a, b) = (b, r);
                (u, v) = (v.clone(), u.minus(&q.times(&v)?)?);
            }
            if a.coefficients().len() == 1 {
                return Self::reduce(self.field.clone(), u.div_rem(&a)?.0);
            }
            // The selected root is not a zero of the divisor.
            modulus = modulus.div_rem(&a)?.0;
            if modulus.coefficients().len() < 2 {
                return None;
            }
        }
    }
}
impl Ring for Element {
    fn integer(n: i64) -> Option<Self> {
        Self::reduce(None, P::integer(n)?)
    }
    fn plus(&self, b: &Self) -> Option<Self> {
        Self::reduce(self.common(b)?, self.value.plus(&b.value)?)
    }
    fn minus(&self, b: &Self) -> Option<Self> {
        Self::reduce(self.common(b)?, self.value.minus(&b.value)?)
    }
    fn times(&self, b: &Self) -> Option<Self> {
        Self::reduce(self.common(b)?, self.value.times(&b.value)?)
    }
    fn zero_test(&self) -> Option<bool> {
        if self.value.zero_test()? {
            return Some(true);
        }
        if self.coefficients().len() == 1 {
            return Some(false);
        }
        let f = self.field.as_ref()?;
        let (mut a, mut b) = (f.modulus.clone(), self.value.clone());
        while !b.zero_test()? {
            let r = a.div_rem(&b)?.1;
            a = b;
            b = r
        }
        if a.coefficients().len() == 1 {
            return Some(false);
        }
        let i = f.root.interval();
        Some(Sturm::new(a.coefficients().to_vec())?.count(i.lo(), i.hi())? == 1)
    }
}
impl Field for Element {
    fn quotient(&self, b: &Self) -> Option<Self> {
        self.times(&b.inverse()?)
    }
}
impl OrderedField for Element {
    fn signum(&self) -> Option<Ordering> {
        if self.zero_test()? {
            return Some(Ordering::Equal);
        }
        if let [a] = self.coefficients() {
            return Some(a.cmp(&Q::zero()));
        }
        let mut root = self.field.as_ref()?.root.clone();
        for _ in 0..256 {
            let r = self
                .coefficients()
                .iter()
                .rev()
                .fold(Interval::point(Q::zero()), |acc, c| {
                    acc.mul(root.interval()).add(&Interval::point(c.clone()))
                });
            if r.is_strictly_pos() {
                return Some(Ordering::Greater);
            }
            if r.is_strictly_neg() {
                return Some(Ordering::Less);
            }
            root.refine()?;
        }
        None
    }
}

/// A common real embedding. The two images are polynomials in the new generator.
pub struct Join {
    pub field: Arc<Extension>,
    left: Arc<Extension>,
    right: Arc<Extension>,
    images: [Element; 2],
}
impl Join {
    /// Compute a primitive element alpha + k beta in the tensor basis.
    /// A singular power basis requires another value of k.
    pub fn new(a: &Arc<Extension>, b: &Arc<Extension>) -> Option<Self> {
        let m = a.modulus.coefficients().len() - 1;
        let n = b.modulus.coefficients().len() - 1;
        let d = m * n;
        if d > 24 {
            return None;
        }
        let mut ax = vec![P::integer(1)?];
        let mut by = ax.clone();
        let x = P::new(vec![Q::zero(), Q::integer(1)?])?;
        for _ in 0..d {
            ax.push(ax.last()?.times(&x)?.div_rem(&a.modulus)?.1);
            by.push(by.last()?.times(&x)?.div_rem(&b.modulus)?.1);
        }
        for k in 1..=16 {
            let scale = Q::integer(k)?;
            // Columns are 1, gamma, ..., gamma^d, alpha and beta.
            let mut mat = vec![vec![Q::zero(); d + 3]; d];
            for l in 0..=d {
                let mut weight = Q::integer(1)?;
                for j in 0..=l {
                    for (u, v) in ax[l - j].coefficients().iter().enumerate() {
                        for (w, z) in by[j].coefficients().iter().enumerate() {
                            mat[u * n + w][l] += v * z * &weight;
                        }
                    }
                    weight *=
                        Q::from_integer((l - j).into()) * &scale / Q::from_integer((j + 1).into());
                }
            }
            for (i, v) in ax[1].coefficients().iter().enumerate() {
                mat[i * n][d + 1] = v.clone()
            }
            for (i, v) in by[1].coefficients().iter().enumerate() {
                mat[i][d + 2] = v.clone()
            }
            let basis = crate::rational_nullspace_basis(mat, d + 3)?;
            if basis.len() != 3
                || basis
                    .iter()
                    .enumerate()
                    .any(|(i, v)| v[d + i] != Q::from_integer(1.into()))
            {
                continue;
            }
            let modulus = basis[0][..=d].to_vec();
            let mut l = a.root.clone();
            let mut r = b.root.clone();
            let mut radius = Q::integer(1)?;
            for _ in 0..192 {
                let i = l
                    .interval()
                    .add(&r.interval().mul(&Interval::point(scale.clone())));
                let (lo, hi) = if i.lo() == i.hi() {
                    radius /= Q::integer(2)?;
                    (i.lo() - &radius, i.hi() + &radius)
                } else {
                    (i.lo().clone(), i.hi().clone())
                };
                if let Some(field) = Extension::new(modulus.clone(), lo, hi) {
                    let image =
                        |j: usize| field.element(basis[j][..d].iter().map(|v| -v).collect());
                    let images = [image(1)?, image(2)?];
                    return Some(Self {
                        field,
                        left: a.clone(),
                        right: b.clone(),
                        images,
                    });
                }
                l.refine()?;
                r.refine()?;
            }
        }
        None
    }
    pub fn embed(&self, e: &Element) -> Option<Element> {
        let Some(src) = &e.field else {
            return Some(e.clone());
        };
        let x = if Arc::ptr_eq(src, &self.left) {
            &self.images[0]
        } else if Arc::ptr_eq(src, &self.right) {
            &self.images[1]
        } else {
            return None;
        };
        e.coefficients()
            .iter()
            .rev()
            .try_fold(Element::integer(0)?, |v, c| {
                v.times(x)?.plus(&self.field.element(vec![c.clone()])?)
            })
    }
}
impl Extension {
    pub fn root(&self) -> &Algebraic {
        &self.root
    }
}
