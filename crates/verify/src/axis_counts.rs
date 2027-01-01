//! Check a finite certificate that weighted counts distinguish binary choices.
//! Each column is a list of queried subsets that contain one coordinate.

/// Transform rows by subset differences. At the highest row where
/// choices differ, the largest changed coefficient must dominate.
pub fn separates(weights: &[u64], columns: &[Vec<bool>]) -> Option<()> {
    let m = columns.first()?.len();
    if !(1..=255).contains(&m) || weights.len() != columns.len() || weights.len() > 1024 {
        return None;
    }
    let mut groups = vec![vec![]; m + 1];
    for (&w, col) in weights.iter().zip(columns) {
        if w == 0 || col.len() != m {
            return None;
        }
        let mut v = vec![0_i128];
        v.extend(col.iter().map(|&yes| if yes { i128::from(w) } else { 0 }));
        let mut bit = 1;
        while bit <= m {
            for j in 1..=m {
                if j & bit != 0 {
                    v[j] -= v[j ^ bit];
                }
            }
            bit *= 2;
        }
        let pivot = v.iter().rposition(|&z| z != 0)?;
        groups[pivot].push(v[pivot].abs());
    }
    for group in &mut groups {
        group.sort_unstable();
        let mut sum = 0;
        for &v in group.iter() {
            if v <= sum {
                return None;
            }
            sum += v;
        }
    }
    Some(())
}
