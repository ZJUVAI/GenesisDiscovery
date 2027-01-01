//! Check an integer left inverse for the two bounded difference maps.
//! Rebuild monomial images by multiplying linear factors in Z[x,n].
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Certificate {
    step: u8,
    scale: i128,
    diagonal: [i128; 24],
    inverse: Vec<(usize, usize, i128)>,
}

type Poly = [[i128; 10]; 7];

// Multiply by x + a*n + b. Each product has degree at most
// six in x and eight in n before the leading terms cancel.
fn mul(p: Poly, a: i128, b: i128) -> Poly {
    let mut q = [[0; 10]; 7];
    for (j, row) in p.into_iter().enumerate() {
        for (i, v) in row.into_iter().enumerate() {
            if v != 0 {
                q[j + 1][i] += v;
                q[j][i + 1] += a * v;
                q[j][i] += b * v;
            }
        }
    }
    q
}

fn image(step: u8, col: usize) -> [i128; 54] {
    let mut p = [[0; 10]; 7];
    p[0][col % 6] = 1;
    let mut r = p;
    for _ in 0..col / 6 {
        p = mul(p, 0, step.into());
        r = mul(r, 0, 0);
    }
    if step == 1 {
        p = mul(mul(mul(p, 0, 0), 0, 0), 1, 0);
        r = mul(mul(mul(r, 2, 0), 2, 0), 1, 0);
    } else {
        p = mul(mul(p, 1, 0), 1, 1);
        r = mul(mul(r, 3, 0), 3, 1);
    }
    assert_eq!(p[6], r[6]);
    std::array::from_fn(|k| p[k / 9][k % 9] - r[k / 9][k % 9])
}

impl Certificate {
    fn check(&self, step: u8, scale: i128) -> Option<()> {
        if self.step != step || self.scale != scale || self.inverse.len() > 54 * 24 {
            return None;
        }
        // The diagonal is a search diagnostic. Only L M = scale I
        // establishes the denominator bound.
        if self.diagonal.iter().any(|&d| d <= 0 || scale % d != 0) {
            return None;
        }
        for j in 0..24 {
            let column = image(step, j);
            let mut product = [0i128; 24];
            for &(row, k, value) in &self.inverse {
                let v = product.get_mut(row)?;
                *v = v.checked_add(value.checked_mul(*column.get(k)?)?)?;
            }
            let mut expected = [0; 24];
            expected[j] = scale;
            if product != expected {
                return None;
            }
        }
        Some(())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cases: [Certificate; 2] = serde_json::from_reader(std::io::stdin().lock())?;
    for (case, (step, scale)) in cases.iter().zip([(1, 4), (2, 2)]) {
        case.check(step, scale).ok_or("invalid left inverse")?;
        println!("step {step}, scale {scale}, 24 columns checked");
    }
    Ok(())
}
