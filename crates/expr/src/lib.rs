//! Safe mathematical AST, parser (no eval), canonical printing, exact rationals,
//! rational intervals, and sparse multivariate polynomials.

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smoke() {
        assert!(!version().is_empty());
    }
}
