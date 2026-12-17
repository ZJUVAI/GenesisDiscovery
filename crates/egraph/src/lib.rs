//! Native egglog 3.0.0 integration: AST <-> e-graph bridge, demand-gated L0
//! equality and partial-order rules, explicit derivation-step table.

pub fn smoke_egraph() -> Result<(), egglog::Error> {
    let mut egraph = egglog::EGraph::default();
    egraph.parse_and_run_program(None, "(datatype Math (Num i64))")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn egglog_smoke() {
        assert!(smoke_egraph().is_ok());
    }
}
