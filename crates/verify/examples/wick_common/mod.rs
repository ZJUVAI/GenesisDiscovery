use std::collections::BTreeSet;
pub fn audit(weights: &[u8; 64]) -> Option<Vec<usize>> {
    let mut seen = BTreeSet::new();
    let mut ties = vec![0; 7];
    for u in 0usize..64 {
        if u.count_ones() % 2 == 0 {
            continue;
        }
        for v in 0usize..u {
            if v.count_ones() % 2 == 0 {
                continue;
            }
            let mut terms = vec![];
            for i in 0..6 {
                let bit = 1 << i;
                if (u ^ v) & bit != 0 {
                    let mut pair = [u ^ bit, v ^ bit];
                    pair.sort_unstable();
                    terms.push(pair);
                }
            }
            if terms.len() <= 2 {
                continue;
            }
            terms.sort_unstable();
            let mut values: Vec<_> = terms
                .iter()
                .map(|&[p, q]| weights[p] + weights[q])
                .collect();
            values.sort_unstable();
            if values[0] != values[1] {
                return None;
            }
            if seen.insert(terms) {
                ties[values.iter().take_while(|&&w| w == values[0]).count()] += 1;
            }
        }
    }
    if seen.len() != 76 {
        return None;
    }
    Some(ties)
}
