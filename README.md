# GenesisDiscovery

A pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
built on [`egglog`](https://github.com/egraphs-good/egglog) (equality saturation + Datalog)
and a minimal trusted L0 verifier.

> **Status (2026-12-21):** v2 pure-Rust proving, discovery, and neuro-symbolic search engine is
> active on `main` (see [PLAN.md](PLAN.md)). The archived Python v1 constants engine
> (PCF / CMF / 3F2) is on branch `legacy-python-2026-12` (commit `b68a60f`).

## Core Architecture

- **Minimal Trusted Kernel (`crates/verify`)**: 100% pure Rust with zero C dependencies and zero
  FFI. It replays L0 DAG proof certificates built from ordered-field axioms, $x^2 \ge 0$, exact
  `BigRational` / interval / polynomial arithmetic, denominator well-definedness guards
  ($Q \neq 0$), `RadicalLift`, `Homogenize` (with origin check), and `CaseSplitCert`.
- **Strict `prover` / `verify` Separation**: `prover` (including `clarabel` SDP, heuristics,
  and future AI models) is untrusted. Every `proved` or `disproved` result must pass independent
  replay in `verify`. False proof rate is **0%**.
- **Pure-Symbolic Proving Engine (`crates/prover`)**: combines exact-snapped counterexample
  search, `egglog` conditional equality reasoning, pure-L0 SOS (`clarabel` SDP + Facial Reduction
  + exact rational $LDL^T$ + positive-orthant weights), rational radical envelopes, Hölder /
  Cauchy-Schwarz / Titu / AM-GM reductions, constraint-driven homogenization, Buffalo Way,
  and a stateless JSON-RPC `StepEnv` for interactive multi-step search.
- **Leak-Free Mathematical Discovery (`crates/discover`)**: operates with zero benchmark access.
  Includes reusable L1 lemma discovery (`l1.rs`), parametric sharp-constant discovery
  (`parametric.rs`), evolutionary Conjecture-Refutation + multi-zero SOS synthesis (`evo.rs`),
  and zero-leakage forward-wrapped synthetic trace generation (`synth_data.rs`).

## Workspace Layout

```text
crates/
  expr/      # Safe AST (no eval), parser, canonical printing, BigRational, rational intervals, sparse polynomials
  egraph/    # Native egglog (3.0.0) integration, L0 equality & order rules, CertBuilder
  verify/    # 100% pure-Rust minimal trusted L0 DAG certificate & counterexample verifier
  prover/    # Untrusted pure-symbolic solver, Strategy trait, and StepEnv JSON-RPC server
  discover/  # Leak-free L1 lemma, parametric sharp-constant, evolutionary, and synthetic data engines
  bench/     # CLI, parallel benchmark runner (rayon, <= 48 threads), and independent L0 replay
ai/          # Optional neuro-symbolic search harness and vLLM client over StepEnv
benchmarks/  # Unified JSONL suites (Suites 0-6) and gzip-compressed L0-verified solutions (.jsonl.gz)
```

## Pure-Symbolic Benchmark Results (Zero AI, 100% L0 Verified)

Every solved item below carries a saved certificate in `benchmarks/*_solution.jsonl.gz` that
passes independent `bench replay` through `crates/verify` (**0% false proof rate**).

| Suite | Description | Problems | Pure Symbolic Solved |
| --- | --- | ---: | ---: |
| **Suite 0** | Soundness & Counterexample Traps | 200 | 195 disproved (97.5%) |
| **Suite 1** | Algebraic Identities & Equivalence | 200 | 200 proved (100.0%) |
| **Suite 2** | Competition Inequalities (IneqMath) | 1,300 | 1,054 proved (81.1%) |
| **Suite 3** | Constants & Polynomial Continued Fractions | 300 | 300 proved (100.0%) |
| **Suite 4** | National & International Olympiad Inequalities | 500 | 306 proved (61.2%) + 2 disproved |
| **Suite 5** | Research-Level & Literature Inequalities | 500 | 249 proved (49.8%) |
| **Suite 6** | LIPS (ICLR 2025) Benchmark (`ChenNEQ` + `MO-INT` + `567NEQ`) | 161 | **109 proved (67.7%)** |

## Evidence Levels

Every result carries exactly one mutually exclusive evidence level:
- `proved`: exact L0 DAG certificate replayed by `verify`.
- `disproved`: exact rational or rational-interval counterexample replayed by `verify`.
- `numeric`: numerical evidence at stated precision (not a proof).
- `known`: exact equivalence certificate to a known entry.
- `checked`: literature search completed (records sources; not a proof).
- `unknown`: neither proved nor disproved within budget.

## Quick Start

Requires Rust (`rustc` / `cargo`) and `libopenblas-dev` (for `prover`'s `clarabel` SDP backend;
`verify` has zero C dependencies).

```sh
export PATH="$HOME/.cargo/bin:$PATH"

# Build, lint, and test
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release --workspace

# Run a benchmark suite and independently replay all L0 certificates
OMP_NUM_THREADS=1 cargo run --release -p bench -- run --threads 48 \
  --solutions-dir benchmarks benchmarks/suite6_lips.jsonl
cargo run --release -p bench -- replay benchmarks/suite6_lips_solution.jsonl.gz
```

See [PLAN.md](PLAN.md) for architecture, milestones, and experiment results, and
[AGENTS.md](AGENTS.md) for engineering rules.

## License

MIT. See [LICENSE](LICENSE).
