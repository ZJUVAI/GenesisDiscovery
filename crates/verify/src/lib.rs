//! Minimal 100% pure-Rust trusted L0 DAG certificate verifier (zero C deps).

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
