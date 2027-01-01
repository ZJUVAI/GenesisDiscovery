//! Enumerate inclusion-minimal supports of combinations of six-term relations.
use std::collections::{BTreeMap, BTreeSet};
type Vector = [i64; 6];
fn dot(a: Vector, b: Vector) -> i64 {
    a.into_iter().zip(b).map(|(x, y)| x * y).sum()
}
// Signed minors by expansion along the last row.
fn det(rows: &[Vector], cols: usize) -> i64 {
    let Some((last, rest)) = rows.split_last() else {
        return 1;
    };
    let mut d = 0;
    let mut s = 1;
    for (i, &x) in last.iter().enumerate().rev() {
        if cols & (1 << i) != 0 {
            if x != 0 {
                d += s * x * det(rest, cols ^ (1 << i));
            }
            s = -s;
        }
    }
    d
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let coords: Vec<_> = (0usize..32).filter(|x| x.count_ones() % 2 == 0).collect();
    let mut rows = vec![];
    for a in (0usize..32).filter(|x| x.count_ones() % 2 == 1) {
        let mut row = [0; 16];
        for i in 0..6 {
            let m = a ^ (1 << i);
            let j = coords
                .iter()
                .position(|&x| x == m.min(m ^ 63))
                .ok_or("missing variable")?;
            row[j] = if i % 2 == 0 { 1 } else { -1 };
        }
        rows.push(row);
    }
    // Use the six expansions along a single index, with the complementary
    // representative for index 6. Check their span against every generator.
    let basis = [0, 1, 2, 4, 8, 15];
    let cols: [Vector; 16] = std::array::from_fn(|j| basis.map(|i| rows[i][j]));
    let mut counts = BTreeMap::new();
    let mut supports = BTreeSet::new();
    let mut inverse = None;
    for mask in (0usize..65536).filter(|m| m.count_ones() == 5) {
        let list: Vec<_> = (0..16).filter(|&i| mask >> i & 1 != 0).collect();
        let selected: Vec<_> = list.iter().map(|&i| cols[i]).collect();
        let normal = std::array::from_fn(|j| {
            det(&selected, 63 ^ (1 << j)) * if j % 2 == 0 { 1 } else { -1 }
        });
        if normal == [0; 6] {
            continue;
        }
        let mut support = 0usize;
        for (i, &col) in cols.iter().enumerate() {
            if dot(col, normal) != 0 {
                support |= 1 << i;
                if inverse.is_none() {
                    let mut pivots = list.clone();
                    pivots.push(i);
                    inverse = Some(pivots);
                }
            }
        }
        if support == 0 || support & mask != 0 {
            return Err("bad normal".into());
        }
        supports.insert(support);
    }
    let pivots = inverse.ok_or("rank below six")?;
    let matrix: Vec<_> = pivots.iter().map(|&i| cols[i]).collect();
    let den = det(&matrix, 63);
    if den == 0 {
        return Err("singular".into());
    }
    for row in &rows {
        let coefs = std::array::from_fn(|i| {
            let mut m = matrix.clone();
            for (r, &j) in m.iter_mut().zip(&pivots) {
                r[i] = row[j];
            }
            det(&m, 63)
        });
        if cols
            .iter()
            .zip(row)
            .any(|(&v, &x)| dot(v, coefs) != x * den)
        {
            return Err("span mismatch".into());
        }
    }
    let orig: BTreeSet<_> = rows
        .iter()
        .map(|r| {
            r.iter()
                .enumerate()
                .fold(0usize, |s, (i, &x)| s | (usize::from(x != 0) << i))
        })
        .collect();
    let mut pairs = BTreeSet::new();
    for &a in &orig {
        for &b in &orig {
            if a != b {
                pairs.insert(a ^ b);
            }
        }
    }
    for &s in &supports {
        *counts.entry(s.count_ones()).or_insert(0) += 1;
        if (s.count_ones() == 6) != orig.contains(&s) || (s.count_ones() == 8) != pairs.contains(&s)
        {
            return Err("unexpected short support".into());
        }
    }
    println!("{den} {counts:?} {}", pairs.len());
    Ok(())
}
