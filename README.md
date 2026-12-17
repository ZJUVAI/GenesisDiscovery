# GenesisDiscovery

A pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
built on [`egglog`](https://github.com/egraphs-good/egglog) (equality saturation + Datalog)
and a minimal trusted verifier.

> **Status (2026-12-18):** Transitioning to the v2 pure-Rust rewrite (see [PLAN.md](PLAN.md)).
> The previous Python v1 constants engine (PCF / CMF / 3F2) is archived on local branch
> `legacy-python-2026-12` (commit `b68a60f`).

## Design Overview

- **Proving + Discovery Loop**: proving deduplicates discovered candidates and builds reusable
  L0-certified lemmas; discovery proposes tight bounds, local inequalities, and substitutions
  that help prove hard problems.
- **Minimalist Axioms (L0-First)**: the trusted kernel uses only ordered-field axioms,
  $x^2 \ge 0$, and exact rational/polynomial arithmetic. Complex Olympiad theorems are not
  hardcoded as unverified black boxes.
- **Strict `prover` / `verify` Separation**: `prover` searches freely (using `egglog`, numerical
  optimization, heuristics, and later AI). `verify` is a small, independent exact kernel that
  replays every proof or counterexample certificate. False proof rate must stay at **0%**.
- **AI-Ready (Deterministic First)**: the POC runs without AI, exposes a clean `Strategy` trait,
  and logs verified `(state, action, certificate)` proof traces for future MCTS / GNN / LLM
  integration.

## Planned Workspace Layout

```text
crates/
  expr/      # Safe AST, parser (no eval), canonical printing, BigRational, multivariate polynomials
  egraph/    # Native egglog integration (AST <-> e-graph, L0 equality & le/lt/pos rules)
  verify/    # Minimal trusted L0 certificate verifier (identity, SOS, counterexample)
  prover/    # Baseline solver + Strategy trait (counterexamples, egglog, homogenization + SOS, bounds)
  bench/     # CLI + parallel competition-level benchmark runner (rayon, <= 48 threads)
benchmarks/  # Unified JSONL suites (Suite 0 Soundness, Suite 1 Algebraic, Suite 2 Competition Inequalities / IneqMath)
```

## Evidence Levels

Every output carries exactly one evidence level:
- `proved`: exact L0 certificate replayed by `verify`.
- `disproved`: exact rational counterexample replayed by `verify`.
- `numeric`: numerical evidence at stated precision (not a proof).
- `known`: exact equivalence certificate to an entry in the known store.
- `checked`: literature search completed (records sources; does not prove truth).
- `unknown`: neither proved nor disproved within budget.

## Development

Requires Rust (`rustc` / `cargo` via `rustup`).

```sh
export PATH="$HOME/.cargo/bin:$PATH"
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
```

See [PLAN.md](PLAN.md) for the full architecture, benchmark plan, and milestones, and
[AGENTS.md](AGENTS.md) for project rules.

## License

MIT. See [LICENSE](LICENSE).
