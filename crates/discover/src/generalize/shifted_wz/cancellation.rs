//! Recover a polynomial difference by elimination in descending powers.
use super::{Goal, Kernel, Proof, search};
use verify::shifted_wz::cancellation::{Cancellation, Change};

type Matrix = [[i128; 9]; 6];

// Add c (x+n) [x^2 (x+1)^j - (x+2n)^2 x^j] n^i.
// Cancel the two leading x powers before updating the matrix.
fn add(p: &mut Matrix, kernel: Kernel, j: usize, i: usize, c: i128) {
    let choose = [[1, 0, 0], [1, 0, 0], [1, 2, 0], [1, 3, 3]][j];
    if kernel == Kernel::Triple {
        // (x+n)(x+n+1) [(x+2)^j - x^j] - 2n(2x+4n+1)x^j.
        for (k, &binomial) in choose.iter().take(j).enumerate() {
            let v = c * binomial * (1i128 << (j - k));
            p[k + 2][i] += v;
            p[k + 1][i + 1] += 2 * v;
            p[k + 1][i] += v;
            p[k][i + 2] += v;
            p[k][i + 1] += v;
        }
        p[j + 1][i + 1] -= 4 * c;
        p[j][i + 2] -= 8 * c;
        p[j][i + 1] -= 2 * c;
        return;
    }
    let mut term = |x: usize, n: usize, v: i128| {
        p[x + 1][n] += v;
        p[x][n + 1] += v;
    };
    for (k, &binomial) in choose.iter().take(j).enumerate() {
        term(k + 2, i, c * binomial);
    }
    term(j + 1, i + 1, -4 * c);
    term(j, i + 2, -4 * c);
}

pub fn recover(g: &Change) -> Option<Cancellation> {
    // The largest Smith factors of the two integer maps are 4 and 2.
    // A miss is never a proof of inequivalence.
    let scales: &[u8] = match g.parent.kernel {
        Kernel::HalfOrdinary | Kernel::HalfAlternating => return None,
        Kernel::Square => &[1, 2, 4],
        Kernel::Triple => &[1, 2],
    };
    scales.iter().find_map(|&scale| recover_scaled(g, scale))
}

fn recover_scaled(g: &Change, scale: u8) -> Option<Cancellation> {
    let mut p = g.numerator.map(|row| row.map(i128::from));
    for (v, d) in p[0].iter_mut().zip(g.denominator) {
        *v -= i128::from(d);
    }
    for x in p.iter_mut().flatten() {
        *x *= i128::from(scale);
    }
    let mut correction = [[0; 6]; 4];
    // At the highest remaining x power the coefficient is
    // (step*j-4n) times the unknown row. The highest n term fixes it.
    let shift = match g.parent.kernel {
        Kernel::HalfOrdinary | Kernel::HalfAlternating => return None,
        Kernel::Square => 2,
        Kernel::Triple => 1,
    };
    for j in (0..4).rev() {
        for i in (0..6).rev() {
            let lead = p[j + shift][i + 1];
            if lead % 4 != 0 {
                return None;
            }
            correction[j][i] = i64::try_from(-lead / 4).ok()?;
            add(&mut p, g.parent.kernel, j, i, lead / 4);
        }
    }
    if p != [[0; 9]; 6] {
        return None;
    }
    let result = Cancellation {
        parent: search(&g.parent)?,
        scale,
        correction,
    };
    result.check(g)?;
    Some(result)
}

/// Generate a different representation from a replayed parent.
/// The caller must keep it in the same class as the parent.
pub fn generate(
    parent: Goal,
    proof: Proof,
    start: [u16; 2],
    denominator: [i64; 9],
    correction: [[i64; 6]; 4],
) -> Option<Change> {
    let mut p = [[0; 9]; 6];
    p[0] = denominator.map(i128::from);
    for (j, row) in correction.iter().enumerate() {
        for (i, &v) in row.iter().enumerate() {
            add(&mut p, parent.kernel, j, i, i128::from(v));
        }
    }
    let mut numerator = [[0; 9]; 6];
    for (row, values) in numerator.iter_mut().zip(p) {
        for (v, value) in row.iter_mut().zip(values) {
            *v = value.try_into().ok()?;
        }
    }
    let g = Change {
        parent,
        start,
        numerator,
        denominator,
    };
    Cancellation {
        parent: proof,
        scale: 1,
        correction,
    }
    .check(&g)?;
    Some(g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::shifted_wz::{infer, reverse};

    #[test]
    fn reduced_denominators_need_fractional_corrections() -> crate::Result<()> {
        for (kernel, scale, start) in [(Kernel::Square, 4, [1, 4]), (Kernel::Triple, 2, [1, 1])] {
            let p = infer(kernel).ok_or("missing proof")?;
            let g = reverse(&p).ok_or("missing goal")?;
            let mut r = [[0; 6]; 4];
            r[0][0] = -1;
            r[1][0] = i64::from(start[1]);
            let mut change =
                generate(g, p, start, [scale, 0, 0, 0, 0, 0, 0, 0, 0], r).ok_or("generation")?;
            for v in change
                .numerator
                .iter_mut()
                .flatten()
                .chain(&mut change.denominator)
            {
                assert_eq!(*v % scale, 0);
                *v /= scale;
            }
            assert!(recover_scaled(&change, 1).is_none());
            let mut cert = recover(&change).ok_or("fractional recovery")?;
            assert_eq!(i64::from(cert.scale), scale);
            assert_eq!(cert.correction, r);
            for bad in [0, 1, 3, 255] {
                cert.scale = bad;
                assert!(cert.check(&change).is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn step_two_checks_the_infinite_endpoint() -> crate::Result<()> {
        let p = infer(Kernel::Triple).ok_or("missing proof")?;
        let g = reverse(&p).ok_or("missing goal")?;
        let d = [1, 2, 0, 0, 0, 0, 0, 0, 0];
        for j in 0..3 {
            for i in 0..(if j == 0 { 6 } else { 5 }) {
                let mut r = [[0; 6]; 4];
                r[j][i] = -2;
                r[j + 1][i] = 3;
                if j > 0 {
                    // At n=1 these would leave a constant or growing H.
                    assert!(generate(g.clone(), p.clone(), [2, 3], d, r).is_none());
                    r[j][i + 1] = 2;
                    r[j + 1][i + 1] = -3;
                }
                let goal = generate(g.clone(), p.clone(), [2, 3], d, r).ok_or("generation")?;
                let cert = recover(&goal).ok_or("recovery")?;
                assert_eq!(cert.correction, r);
                let mut wrong = goal;
                wrong.start = [1, 1];
                assert!(cert.check(&wrong).is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn reverse_then_recover_all_basis_directions() -> crate::Result<()> {
        let p = infer(Kernel::Square).ok_or("missing parent")?;
        let g = reverse(&p).ok_or("missing goal")?;
        let den = [1, 0, 1, 0, 1, 0, 0, 0, 1];
        for j in 0..3 {
            for i in 0..6 {
                let mut r = [[0; 6]; 4];
                r[j][i] = -2;
                r[j + 1][i] = 3;
                let change = generate(g.clone(), p.clone(), [2, 3], den, r).ok_or("generation")?;
                let cert = recover(&change).ok_or("recovery")?;
                assert_eq!(cert.correction, r);
                let mut wrong = change.clone();
                wrong.start = [1, 1];
                assert!(cert.check(&wrong).is_none());
                wrong = change.clone();
                wrong.numerator[5][8] += 1;
                assert!(cert.check(&wrong).is_none());
                assert!(recover(&wrong).is_none());
            }
        }
        // The cleared identity holds in these cases, but the denominator
        // is either identically zero or zero at n=10, beyond the grid.
        for bad in [[0; 9], [10, -1, 0, 0, 0, 0, 0, 0, 0]] {
            assert!(generate(g.clone(), p.clone(), [1, 1], bad, [[0; 6]; 4]).is_none());
        }
        let mut large = [[0; 6]; 4];
        large[0][0] = i64::MIN;
        assert!(generate(g, p, [1, 1], den, large).is_none());
        Ok(())
    }
}
