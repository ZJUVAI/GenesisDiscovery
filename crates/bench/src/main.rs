//! CLI and parallel competition-level benchmark runner.

use clap::Parser;

#[derive(Parser)]
#[command(name = "bench", about = "GenesisDiscovery v2 benchmark runner")]
struct Cli {
    /// Print crate versions and exit.
    #[arg(long)]
    doctor: bool,
}

fn main() {
    let cli = Cli::parse();
    if cli.doctor {
        println!(
            "expr={} verify={} prover={}",
            expr::version(),
            verify::version(),
            prover::version()
        );
    }
}
