//! Independent finite checks on universal rational separators.
//! Test code only. No new inference rule.
use expr::{Poly, PolyError, PolyLimits};
use std::collections::BTreeMap;

fn monomials(k: usize, d: u8, prefix: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
    if k == 1 {
        prefix.push(d);
        out.push(prefix.clone());
        prefix.pop();
        return;
    }
    for e in 0..=d {
        prefix.push(e);
        monomials(k - 1, d - e, prefix, out);
        prefix.pop();
    }
}

// A pivot modulo two proves a nonzero integer minor. The resulting
// rank is a lower bound for the rank over the reals.
fn rank(m: usize, n: usize, d: u8) -> (usize, usize) {
    let mut basis = vec![];
    monomials(m + n, d, &mut vec![], &mut basis);
    let len = basis.len();
    let mut pivots = vec![Vec::<u64>::new(); len];
    let mut rank = 0;
    for i in 0..m {
        for k in i + 1..m {
            for j in m..m + n {
                for l in m..m + n {
                    if j == l {
                        continue;
                    }
                    let mut classes = BTreeMap::new();
                    for (idx, e) in basis.iter().enumerate() {
                        // Set L_i=U_j and L_k=U_l. Equal monomials
                        // after substitution have a common row.
                        let mut key = e.clone();
                        key[j] += key[i];
                        key[i] = 0;
                        key[l] += key[k];
                        key[k] = 0;
                        classes.entry(key).or_insert_with(Vec::new).push(idx);
                    }
                    for class in classes.into_values() {
                        let mut row = vec![0u64; len.div_ceil(64)];
                        for i in class {
                            row[i / 64] |= 1 << (i % 64);
                        }
                        while let Some((a, b)) = row.iter().enumerate().find(|(_, v)| **v != 0) {
                            let col = a * 64 + b.trailing_zeros() as usize;
                            if pivots[col].is_empty() {
                                pivots[col] = row;
                                rank += 1;
                                break;
                            }
                            for (v, w) in row.iter_mut().zip(&pivots[col]).skip(a) {
                                *v ^= w;
                            }
                        }
                    }
                }
            }
        }
    }
    (len, rank)
}

// Enumerate complete paths by bit masks, independently of the
// planner's recurrence. Every term is a product of nonnegative gaps.
fn paths(g: &[Vec<Poly>], rows: &[usize], cols: &[usize]) -> Result<Poly, PolyError> {
    let cap = PolyLimits::default();
    let steps = rows.len() + cols.len() - 2;
    let mut result = Poly::zero();
    for mask in (0usize..1 << steps).filter(|v| v.count_ones() as usize == rows.len() - 1) {
        let mut term = Poly::one();
        for (a, &i) in rows.iter().enumerate() {
            for (b, &j) in cols.iter().enumerate() {
                if (mask & ((1 << (a + b)) - 1)).count_ones() as usize != a {
                    term = term.mul(&g[i][j], cap)?;
                }
            }
        }
        result = result.add(&term, cap)?;
    }
    Ok(result)
}

#[test]
fn universal_degree() -> Result<(), PolyError> {
    let cap = PolyLimits::default();
    for (m, n) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)] {
        let degree = (m - 1) * (n - 1);
        let (dim, r) = rank(m, n, degree as u8);
        println!("{m}x{n} degree {degree} columns {dim} rank at least {r}");
        assert_eq!(r + 1, dim);
        let rows = (0..m).collect::<Vec<_>>();
        let cols = (0..n).collect::<Vec<_>>();
        let mut g = vec![];
        for i in 0..m {
            let mut row = vec![];
            for j in 0..n {
                row.push(Poly::var(format!("u{j}")).sub(&Poly::var(format!("l{i}")), cap)?);
            }
            g.push(row);
        }
        let den = paths(&g, &rows, &cols)?;
        assert_eq!(den.is_homogeneous(), Some(degree as u32));
        assert!(!den.is_zero());
        for &i in &rows {
            let mut rr = rows.clone();
            rr.remove(i);
            let mut a = paths(&g, &rr, &cols)?;
            for &j in &cols {
                a = a.mul(&g[i][j], cap)?;
            }
            for &j in &cols {
                let mut cc = cols.clone();
                cc.remove(j);
                let mut b = paths(&g, &rows, &cc)?;
                for &k in &rows {
                    b = b.mul(&g[k][j], cap)?;
                }
                assert_eq!(a.add(&b, cap)?, den.mul(&g[i][j], cap)?);
            }
        }
    }
    Ok(())
}
