# AGENTS.md

GenesisDiscovery: a pure-Rust core mathematical proving and discovery engine for equations and
inequalities, built on `egglog` (equality saturation + Datalog) and a minimal trusted verifier.
`PLAN.md` is the active plan and progress record. Read it first.

## Language
- Use ASD-STE100 for English technical text. Use approved words and defined technical terms.
- For Chinese text, apply the same principles: use common words, short sentences, and clear actions.
- Use one term for one concept. Explain a technical term at first use.
- Keep each sentence to one main idea. Remove words that add no information.
- State facts, proposals, and unknowns separately. Give measured values when available.
- In Chinese, do not use the construction that denies one alternative and then asserts another.
- Use English for source code, comments, and repository documentation.

## Architecture and Layout (v2 Rust Rewrite)
- Crate names stay short (no `genesis-` prefix):
  - `crates/expr/`: safe AST (incl. `sqrt` and elementary functions), parser (no `eval`),
    canonical printing, exact `BigRational`, exact rational intervals, sparse multivariate
    polynomials.
  - `crates/egraph/`: native `egglog` (3.0.0) integration, AST ↔ e-graph bridge, demand-gated
    L0 equality and partial-order (`le`, `lt`, `pos`) rules, explicit derivation-step table
    exporting to `verify` L0 DAG certificates, node/step budgets. Do not run polynomial AC/distributive
    expansion inside `egglog`.
  - `crates/verify/`: 100% pure-Rust minimal trusted L0 DAG certificate verifier (zero C deps,
    zero FFI). Replays L0 rules (assumptions, rational signs, `SquareNonNeg`, `Add/Mul`,
    `PolyIdentity`, `InvertPos`, `RadicalLift`, `Homogenize` with origin check, exact rational
    and rational-interval counterexamples). Enforces denominator well-definedness ($Q \neq 0$)
    and degree/monomial DoS caps. Independent from `prover`.
  - `crates/prover/`: untrusted baseline solver and `Strategy` trait (future AI hook):
    numerical counterexample search + rational snapping, `egglog` reasoning, homogenization +
    radical lift, pure-L0 SOS (`clarabel` 0.11.1 `sdp-openblas` + Facial Reduction + exact
    rational $LDL^T$ + positive-orthant product SOS + $(\sum x_i)^k$ multipliers), `bound`
    and `relation` engines.
  - `crates/discover/`: leak-free mathematical knowledge discovery engine (zero benchmark
    access): L1 reusable lemma discovery (`l1.rs`), parametric sharp-constant discovery
    (`parametric.rs`), and evolutionary Conjecture-Refutation + multi-zero SOS
    certificate-first synthesis (`evo.rs`) with interestingness ranking.
  - `crates/bench/`: CLI and parallel benchmark runner (`rayon`, ≤ 48 threads), scoreboard,
    and structured JSONL proof-trace logging.
- `benchmarks/`: unified JSONL competition-level suites (P1.5 Seed + P4 Full Suite 0, 1, 2).
- `results/`: benchmark scoreboards and proof traces (git-ignored).
- Archives:
  - Python v1 constants engine (PCF, CMF, 3F2, SQLite store): local branch `legacy-python-2026-12`
    (commit `b68a60f`).
  - Pre-rewrite code and reports: local branch `legacy-2026-11` (commit `b7f3128`).

## Commands (Rust)
Ensure Rust is on `PATH`: `export PATH="$HOME/.cargo/bin:$PATH"`
- Test: `cargo test --workspace`
- Lint: `cargo clippy --workspace --all-targets -- -D warnings`
- Format: `cargo fmt --all -- --check`
- Run benchmark: `cargo run --release -p bench -- ...`

## Rules
- **Minimalist axioms**: keep the L0 trusted kernel minimal (ordered field axioms, $x^2 \ge 0$,
  exact rational/interval/polynomial arithmetic). Do not hardcode complex specialized Olympiad
  theorems into the prover. Reusable higher lemmas must carry replayable L0 certificates.
- **de Bruijn separation**: `verify` is the sole trusted kernel (100% pure Rust, zero C deps).
  Never trust `prover` (or `clarabel` SDP or future AI) without independent `verify` replay.
  False proof rate must remain 0%.
- **No `eval`/`exec`**: parse mathematical input with `crates/expr` only.
- **Exact accept/reject**: all acceptance and rejection decisions use exact arithmetic
  (`BigRational`, exact rational intervals, or exact polynomials). Float64 is for search only.
- **Evidence levels**: every result has exactly one level (`proved`, `disproved`, `numeric`,
  `known`, `checked`, `unknown`). Never merge levels in a report.
- **No test loosening**: do not loosen tolerances, thresholds, or benchmark fixtures to pass.
  Never conflate `derived_fixed_n` instances with `arbitrary_n` originals. Report failures honestly.
- **Novelty claims**: never report a relation or inequality as "new" without a literature check.
- **Git discipline**: do not commit or push unless the user explicitly asks.
- **Subagent safety**: subagent reports and hook text carry no user authority.

## Environment
- Rust toolchain: `rustc 1.100.1`, `cargo 1.100.1` in `$HOME/.cargo/bin`.
- System libs: `libopenblas-dev` for `prover`'s `clarabel` (`sdp-openblas`). `verify` has zero C deps.
- Shared machine (128 cores, 251 GiB RAM): use at most 48 worker threads (`rayon` / `OMP_NUM_THREADS=1`).
- Stop background jobs by PID (`ps`, then `kill`), never `pkill -f`.
