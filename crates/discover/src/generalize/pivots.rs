//! Generate a sequence of rank tests by reducing successive minors.
use expr::{Monomial, Poly};
use verify::observation_tree::{Branch, System, Tree, limits};

fn determinant(a: &[Vec<Poly>]) -> Option<Poly> {
    // Subset expansion appends one column to a partial permutation.
    let mut table = vec![Poly::zero(); 1 << a.len()];
    table[0] = Poly::one();
    for mask in 1usize..table.len() {
        let row = &a[mask.count_ones() as usize - 1];
        for (j, p) in row.iter().enumerate() {
            if mask & (1 << j) == 0 {
                continue;
            }
            let term = p.mul(&table[mask ^ (1 << j)], limits()).ok()?;
            table[mask] = if (mask >> (j + 1)).count_ones() % 2 == 0 {
                table[mask].add(&term, limits())
            } else {
                table[mask].sub(&term, limits())
            }
            .ok()?;
        }
    }
    table.pop()
}

fn print(p: &Poly) -> String {
    p.to_expr().to_string()
}

pub fn search(s: &System) -> Option<Tree> {
    let r = s.transition.len();
    let matrices = s.matrices(7)?;
    let mut t: Vec<Vec<Poly>> = (0..r)
        .map(|i| (0..r).map(|j| Poly::from_i64(i64::from(i == j))).collect())
        .collect();
    let mut rows = vec![t[0].clone()];
    let mut tests = vec![];
    let mut tree = Tree { branches: vec![] };
    for m in matrices {
        let mut next = vec![vec![Poly::zero(); r]; r];
        for (dst, row) in next.iter_mut().zip(m) {
            for (a, source) in row.iter().zip(&t) {
                for (v, b) in dst.iter_mut().zip(source) {
                    *v = v.add(&a.mul(b, limits()).ok()?, limits()).ok()?;
                }
            }
        }
        t = next;
        rows.push(t[0].clone());
        if rows.len() < r {
            continue;
        }
        let mut rem = determinant(&rows)?;
        rows.pop();
        let mut quotients = vec![];
        for test in &tests {
            let (q, left) = if test == &Poly::zero() {
                (Poly::zero(), rem)
            } else {
                algebra::divide(&rem, test, limits())?
            };
            quotients.push(print(&q));
            rem = left;
        }
        let common = algebra::common_factor([&rem]);
        let mut powers = common.terms().keys().next()?.powers().clone();
        powers.retain(|x, _| s.nonzero.contains(x));
        let coefficient = rem
            .terms()
            .values()
            .next()
            .cloned()
            .unwrap_or_else(num_traits::One::one);
        let unit = Poly::from_terms([(Monomial::from_powers(powers), coefficient)].into());
        let (test, rest) = algebra::divide(&rem, &unit, limits())?;
        if !rest.is_zero() {
            return None;
        }
        tree.branches.push(Branch {
            quotients,
            unit: print(&unit),
            test: print(&test),
        });
        if test.degree() == 0 && !test.is_zero() {
            return tree.check(s).map(|()| tree);
        }
        tests.push(test);
    }
    None
}
