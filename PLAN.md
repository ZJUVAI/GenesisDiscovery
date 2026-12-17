# GenesisDiscovery v2 Plan: Rust + egglog Engine for Equations and Inequalities

Status (2026-12-18): **v2 Rust Rewrite Plan (Rev 2 — Incorporating Gemini 4 Carbon Review).**

Archives:
- Python v1 constants engine (PCF, CMF, 3F2, SQLite store, 131 tests): local branch
  `legacy-python-2026-12` (commit `b68a60f`).
- Earlier pre-rewrite code and reports: local branch `legacy-2026-11` (commit `b7f3128`).

Environment (verified 2026-12-18):
- Rust toolchain in `$HOME/.cargo/bin`: `rustc 1.100.1`, `cargo 1.100.1`.
- Crates verified on crates.io: `egglog 3.0.0`, `clarabel 0.11.1` (SDP requires BLAS/LAPACK).
- Machine: 128 CPU cores, 251 GiB RAM (202 GiB available). Cap worker threads at 48.
- System libs present: `libblas3`, `liblapack3`, `libgmp-dev`, `libmpfr6`, `libflint-2.8.4`.
  Missing dev headers for `clarabel` SDP: `libopenblas-dev` (or `libblas-dev` + `liblapack-dev`),
  to be installed before P3.

---

## 1. Goal

Build a pure-Rust core engine that performs both **proving** and **discovery** across two domains:

1. **Equations** (algebraic identities, symbolic equivalences, and later constant/continued-fraction relations).
2. **Inequalities** (proofs, counterexamples, relation prediction, and optimal bound estimation).

Proving and discovery reinforce each other in one closed loop:
- Proving deduplicates discovered candidates, filters false conjectures, and promotes proved lemmas into reusable rules.
- Discovery supplies intermediate bridges (optimal constants, local tangent bounds, candidate substitutions) that help prove hard problems.

AI integration (MCTS, GNN, or LLM strategy guidance) is **not** part of the first proof-of-concept (POC). The POC prepares clean interfaces (`Strategy` trait and structured proof-trace logs) so AI can plug in later without changing the core or verifier.

---

## 2. Core Principles

### 2.1 Minimalist Axioms (L0-First)
Do not hardcode complex, specialized Olympiad theorems (such as Muirhead, Karamata, or Vasc) into the prover.
- **L0 Trusted Kernel**: ordered field arithmetic, equality substitution, order preservation, square non-negativity ($x^2 \ge 0$), exact rational (`BigRational`), sparse multivariate polynomial arithmetic, and exact rational interval arithmetic (for irrational counterexamples such as $\sqrt{2}$).
- **L1 Minimal Starter Operations**: basic algebraic rewriting, clearing denominators (with strict sign sub-proofs), homogenization (with origin checks on non-strict domains), and elementary variable substitutions (including radical lifting $r \ge 0, r^2 - A = 0$).
- Any higher reusable lemma must be proved from L0 with a replayable certificate before it enters the lemma library.

### 2.2 Strict Separation of `prover` and `verify` (de Bruijn Principle)
- **`prover`** searches for proofs, bounds, or counterexamples. It may use `egglog`, floating-point optimization, `clarabel` SDP (with system OpenBLAS), heuristics, and later AI. Its output is never trusted directly.
- **`verify`** is a small, independent, **100% pure-Rust** trusted kernel (zero C dependencies, zero FFI). It uses exact arithmetic and L0 rules only. It replays certificates produced by `prover` and rejects any invalid step.
- **Red line**: false proof rate must be **0%**.

### 2.3 Unified `egglog` Core (With Strict Anti-Blowup Boundaries)
`egglog` combines an **e-graph** (equivalence graph for equality saturation) with **Datalog** (declarative relational reasoning):
- **Division of labor (`expr` vs `egraph`)**: polynomial expansion, like-term collection, and canonical polynomial reduction run in `crates/expr` sparse polynomials, **never** via unconstrained AC/distributive saturation in `egglog`.
- **Demand-gated partial-order rules**: `le`, `lt`, `pos` monotonicity rules fire only when target arithmetic terms already exist in the e-graph (no unguarded term-creating rules that blow up $O(|E|^2)$ tables).
- **Explicit proof-step recording**: do not rely on `egglog::proof` (which targets equality propositions) for Datalog inequality proofs. `crates/egraph` maintains an explicit derivation-step table recording rule IDs and premise IDs, and exports directly into `verify`'s L0 DAG certificate.

### 2.4 Evidence Levels
Every result has exactly one evidence level. Never merge levels in a report.
- `proved`: an exact L0 DAG certificate replays through `verify` from L0 axioms and problem assumptions.
- `disproved`: an exact rational or rational-interval counterexample replays through `verify` (satisfies assumptions and violates the goal).
- `numeric`: holds by numerical check (stated precision/bounds), not proved.
- `known`: linked to an entry in the known store by an exact equivalence certificate.
- `checked`: a novelty/literature search was run (records sources searched; does not imply truth).
- `unknown`: neither proved nor disproved within budget (with explicit failure reason).

---

## 3. Inputs, Outputs, and L0 Certificate Specification

### 3.1 Prove & Relation Modes
- **Input**: goal (`L = R`, `L >= R`, `L > R`, or `relation` prediction between `L` and `R`), variable declarations, domain/equality assumptions, resource budget (time, e-graph node limit).
- **Output**:
  - `proved` + structured L0 DAG certificate (replayed by `verify`), or
  - `disproved` + exact rational / rational-interval counterexample (replayed by `verify`), or
  - `unknown` + failure taxonomy and diagnostics.

### 3.2 Discover Mode (POC v0.1 Scope)
In POC v0.1, discovery focuses on two closed-loop competition tasks (open-ended template enumeration is deferred until the core is validated):
- **`bound`**: find the tightest constant $C^*$ in $f(x) \ge C^* \cdot g(x)$ via numerical optimization + rational/algebraic snapping, then output both an L0 proof of $f \ge C^* g$ and an exact tightness witness point.
- **`relation`**: determine the exact relation ($>, \ge, =, \le, <$, or incomparable) between $L$ and $R$, backed by one-way/two-way L0 proofs or two-way exact counterexamples.

### 3.3 L0 DAG Certificate & Soundness Guards (`crates/verify`)
Certificates are composable directed acyclic graphs (DAGs) built from ~10 L0 atomic rules:
1. `Assume` (introduce a problem assumption)
2. `ConstSign` (exact sign of a `BigRational` constant)
3. `SquareNonNeg` ($P^2 \ge 0$ for any polynomial $P$)
4. `AddNonNeg` / `AddPos` (preserve $\ge 0$ and strict $> 0$ under addition)
5. `MulNonNeg` / `MulPos` (preserve $\ge 0$ and strict $> 0$ under multiplication)
6. `PolyIdentity` (exact polynomial equality modulo equality assumptions: $A - B = \sum_i h_i E_i$)
7. `InvertPos` ($Q > 0 \Rightarrow 1/Q > 0$; clear denominators only with strict sign sub-proofs)
8. `RadicalLift` (given $A \ge 0$, introduce auxiliary $r \ge 0$ with equality $r^2 - A = 0$)
9. `Homogenize` (for non-strict $x_i \ge 0$, requires an explicit origin-check branch $x_i = 0$)
10. `Counterexample` (exact `BigRational` or certified `BigRational`-interval evaluation showing all assumptions hold and the goal fails)

Mandatory verifier hardening:
- **Syntactic well-definedness**: every denominator $Q$ appearing in the goal or cited assumptions must carry a $Q \neq 0$ sub-proof (derived from $Q > 0$ or $Q < 0$).
- **Resource caps (anti-DoS)**: hard caps on polynomial degree and monomial count inside `verify` so malicious/tampered certificates in Suite 0 cannot exhaust memory under 48-thread parallelism.

---

## 4. Workspace Architecture (POC v0.1)

Keep crate names short (no `genesis-` prefix) and keep the POC at 5 crates:

```text
Cargo.toml
crates/
  expr/      # Safe AST (incl. sqrt & elementary fns), parser (no eval), canonical printing,
             # BigRational, BigRational intervals, sparse multivariate polynomials
  egraph/    # Native egglog 3.0.0 integration: AST <-> e-graph, demand-gated L0 rules,
             # explicit derivation step table -> L0 DAG certificate export, budgets
  verify/    # 100% pure-Rust minimal L0 DAG certificate verifier (zero C deps, DoS caps,
             # well-definedness checks, exact rational & interval counterexample replay)
  prover/    # Baseline solver + Strategy trait: numerical counterexample + rational snapping,
             # egglog reasoning, homogenization + radical lift + pure-L0 SOS (clarabel SDP +
             # Facial Reduction + exact rational LDL^T + positive-orthant product SOS &
             # (sum x_i)^k multipliers), optimal bound & relation engines
  bench/     # CLI + parallel benchmark runner (rayon, <= 48 threads), scoreboard, JSONL traces
benchmarks/  # Unified JSONL competition-level suites (Seed + Full Suite 0, 1, 2)
results/     # Benchmark scoreboards and proof traces (git-ignored)
```

Pure-L0 SOS Strategy in `crates/prover` (without hardcoded Olympiad theorems):
- Uses `clarabel 0.11.1` (`sdp-openblas`, backed by system `libopenblas-dev`) as an untrusted numerical SDP oracle.
- Supports **positive-orthant product SOS**: $P(x) = \sigma_0(x) + \sum_i g_i(x)\sigma_i(x) + \sum_{i<j} g_i(x)g_j(x)\sigma_{ij}(x)$ and uniform multipliers $(\sum x_i)^k$ ($k \in \{0, 1, 2\}$) — all strictly reducible to L0 rules.
- Uses **Facial Reduction** (locate rational equality points $x^*$, restrict $Q$ to the strictly positive-definite face satisfying $Q v(x^*) = 0$) followed by square-root-free **exact rational $LDL^T$ decomposition** to emit $\sum_k d_k \ell_k(x)^2$ directly for `verify`.
- Transcendental functions (`ln`, `exp`, `sin`) parse cleanly into `expr` and classify explicitly as `unknown (transcendental_unsupported)` in POC v0.1 (no floating-point acceptances).

Deferred from POC v0.1:
- Porting old Python PCF / CMF / 3F2 constant-search pipelines (retained on `legacy-python-2026-12`).
- SQLite multi-run storage and web dashboard (POC uses JSONL + Markdown scoreboards).
- `FLINT/Arb` C FFI ball arithmetic (to be added when constants return in Phase 2).
- AI policy models.

---

## 5. Competition-Level Benchmark Plan (Two-Stage, Benchmark-Driven)

### 5.1 Unified Problem Schema (JSONL)
Each item has: `id`, `domain` (`algebraic` | `inequality` | `constants`), `task` (`prove` | `disprove` | `relation` | `bound` | `equiv` | `discover`), `variables`, `assumptions`, `goal`, `expected`, `tags` (`polynomial`, `rational`, `radical`, `transcendental`, `arbitrary_n`, `derived_fixed_n`), and `source`.

### 5.2 Two-Stage Benchmark Suites
- **Stage 1 — Seed Benchmark (Milestone P1.5, ~130 hand-verified problems)** built immediately after `expr` + `verify` to drive P2 and P3 development:
  - 50 Suite 0 soundness & tamper traps (incl. $0/0$, denominator sign flips, non-strict homogenization origin traps, high-degree DoS bombs, irrational counterexamples).
  - 30 Suite 1 algebraic identities & equivalence pairs.
  - 50 Suite 2 stratified classic competition inequalities (polynomial, rational, radical, bound, relation).
- **Stage 2 — Full Competition Benchmark (Milestone P4, 1,075 items)**:
  - **Suite 0 (210 items)**: soundness & negative controls (**0% false proof red line**).
  - **Suite 1 (150 items)**: competition algebraic identities and equivalence pairs (stress-test `egglog` and exact polynomial reduction).
  - **Suite 2 (715 items)**: competition inequalities = 50 Seed classics + 665 dual-gated public **IneqMath** (`dev` + `train`) problems.
    - **Dual-gate ingestion for IneqMath**: deterministic LaTeX → AST converter + 1,000-point random feasible-domain numerical fuzz test to catch missing assumptions automatically.
    - **No conflation of `arbitrary_n`**: original arbitrary-$n$ problems retain the `arbitrary_n` tag; any fixed-$n$ ($n=3, 4$) instances are stored as separate `derived_fixed_n` items and never counted as proving the general statement.
  - **Suite 3 (Constants & RCF/PCF, 300+ items)**: deferred to Phase 2.

### 5.3 Scoreboard Metrics
Every run reports:
- **Soundness**: false proofs (must be `0`), `verify` replay pass rate (must be `100%`).
- **Capability**: `proved`, `disproved`, `unknown` stratified by suite, task (`prove` / `relation` / `bound`), and tag.
- **Efficiency**: median and P95 solve time, peak e-graph nodes, certificate DAG size.
- **Failure Taxonomy**: explicit reason for every `unknown` (`transcendental_unsupported`, `arbitrary_n_unsupported`, `non_sos_or_high_degree`, `budget_exceeded`, etc.).

---

## 6. Baseline Expectations vs. Breakthrough Roadmap

### 6.1 POC Baseline (v0.1) — Honest Expectations
- **Strong on**: Suite 0 soundness/counterexamples (including radical counterexamples via rational intervals), Suite 2 algebraic identities, and 2–4 variable polynomial/rational/liftable-radical inequalities (via positive-orthant product SOS + $(\sum x_i)^k$ multipliers + Facial Reduction + rational $LDL^T$ + `egglog`).
- **Expected ceiling**: On the full competition inequality suite (Suite 1), the minimalist Baseline is expected to strictly prove roughly **15%–30%** initially. It will report `unknown` on high-degree non-SOS polynomials, transcendental inequalities, and arbitrary-$n$ sums.

### 6.2 Post-POC Breakthrough Roadmap
1. **General Positivstellensatz Multiplier Search**: broader degree/structured positive multipliers $M(x)$ beyond $(\sum x_i)^k$.
2. **Discovery-Assisted Proving**: automatic local tangent-line discovery at equality points + structured variable substitutions ($abc=1 \Rightarrow a=x/y$, Ravi substitution).
3. **Symbolic Summation & Recurrence Proving**: arbitrary-$n$ smoothing/induction rules in `egglog`, plus Bauer-Muir / Euler / Creative Telescoping for RCF/PCF symbolic proofs (Phase 2).
4. **Flywheel (Library Learning + AI Strategy)**:
   - Without AI: mine recurring L0-certified sub-DAGs into reusable lemmas; log all `(state, action, certificate)` traces to JSONL.
   - With AI: attach an MCTS / GNN / LLM `Strategy` to resolve high-branching choices while `verify` enforces 0% hallucinated proofs.

---

## 7. POC Milestones

| # | Milestone | Done When |
| --- | --- | --- |
| **P0** | **Clean Workspace & Deps** | Install `libopenblas-dev`; remove old Python files from `main` (preserved on `legacy-python-2026-12`); create 5-crate Rust workspace (`expr`, `egraph`, `verify`, `prover`, `bench`); `cargo test` and `cargo clippy --workspace --all-targets -- -D warnings` pass. |
| **P1** | **`expr` + `verify` (Trusted Kernel)** | Safe parser (incl. `sqrt` & elementary fns), `BigRational`, rational intervals, sparse multivariate polynomials; pure-Rust L0 DAG verifier with well-definedness & DoS guards. Property tests (`proptest`) pass. |
| **P1.5** | **Seed Benchmark & Runner** | Minimal `bench` runner + ~130 hand-verified seed problems (50 Suite 0 soundness/tamper traps, 50 Suite 1 stratified inequalities, 30 Suite 2 identities) in `benchmarks/seed/`. |
| **P2** | **`egraph` (`egglog` 3.0.0)** | AST ↔ `egglog` bridge, demand-gated L0 rules, explicit step table → L0 DAG certificate export, budgets. Verified against Seed Suite 2 and elementary Suite 1. |
| **P3** | **`prover` (Baseline)** | `Strategy` trait, numerical counterexample + rational snapping, `egglog` + homogenization + radical lift + `clarabel` SDP + Facial Reduction + rational $LDL^T$ + positive-orthant product SOS & $(\sum x_i)^k$ multipliers + `bound`/`relation` engines. All outputs verified by `verify` on Seed Benchmark. |
| **P4** | **Full Competition Benchmark & Baseline** | Dual-gated IneqMath ingestion + expanded Suite 0/1/2 (850–1,500+ items); parallel `bench` run (≤ 48 threads) producing the first full Baseline scoreboard & failure taxonomy. |

---

## 8. Progress Record (POC v0.1 Complete — 2026-12-18)

- **P0 (`4c2ac24`)**: Archived Python v1 to local branch `legacy-python-2026-12` (`b68a60f`), removed legacy files from `main`, initialized 5-crate Rust workspace (`expr`, `egraph`, `verify`, `prover`, `bench`) with `egglog 3.0.0` and `clarabel 0.11.1` (`sdp-openblas` static build).
- **P1 (`a208516`)**: Implemented `crates/expr` (safe AST incl. `sqrt`/elementary fns, parser, canonical printing, `BigRational`, certified rational intervals, sparse multivariate polynomials with DoS caps) and `crates/verify` (100% pure-Rust L0 DAG verifier, zero C deps, denominator well-definedness guards, non-strict homogenization origin check, rational-interval counterexamples). 14 unit + `proptest` tests pass.
- **P1.5 (`6a11808`)**: Implemented `crates/bench` (`rayon` parallel runner capped at 48 threads, stratified scoreboard, JSONL trace output) and 130 hand-verified seed benchmark problems (`benchmarks/seed/`).
- **P2 (`b8292d9`)**: Implemented `crates/egraph` (native `egglog 3.0.0` bridge, demand-gated L0 equality & partial-order `pos`/`nonneg`/`nz`/`le`/`lt` rules, explicit derivation-step table exporting L0 DAG certificates).
- **P3 (`5cf8f8b`)**: Implemented `crates/prover` (`Strategy` trait, multi-start counterexample finder + rational snapping, pure-L0 SOS via `clarabel` SDP + exact rational repair + pivoted square-root-free rational $LDL^T$ + positive-orthant product weights + $(\sum x_i)^k$ multipliers + radical lifting, `bound` and `relation` engines).
  - **Seed Benchmark (130 items)**: 0 false proofs, 56 proved (43.1%), 46 disproved (35.4%), 28 unknown (21.5%).
- **P4 (Full Competition Baseline)**: Assembled 599 dual-gated validated items in `benchmarks/full/` (Suite 0: 210 soundness/negative controls; Suite 1: 239 competition inequalities = 50 Seed + 189 dual-gated IneqMath `dev`+`train` passing deterministic LaTeX→AST + 1,000-point feasible-domain fuzz test; Suite 2: 150 algebraic identities & equivalences).
  - **Full Baseline Scoreboard (`--release`, 32 threads, `results/full_baseline_scoreboard.md`)**:
    - **False Proofs**: **0 / 599** (0.0% red line held; 100% `verify` replay pass rate).
    - **Proved**: 206 (34.4%) | **Disproved**: 206 (34.4%) | **Unknown**: 187 (31.2%).
    - **Latency**: P50 = 5 ms, P95 = 635 ms.
    - **Suite 0 (Disprove, 210)**: 205/210 disproved, 0 false proofs (5 remaining are `0/0` undefined-domain traps).
    - **Suite 1 — IneqMath subset (189)**: **30/189 (15.9%)** strictly proved with L0 certificates (matching the 15%–30% baseline expectation).
    - **Suite 2 (Algebraic, 150)**: **148/150 (98.7%)** strictly proved with L0 certificates.
    - **Failure Taxonomy (`unknown`)**: `relation_undetermined` (74), `bound_not_proved` (58), `non_sos_or_high_degree` (37), `radical_not_sos` (10), `equality_not_proved` (5), `proved_nonstrict_only` (3).
  - **Verification**: `cargo test --workspace` (20 passed, 0 failed), `cargo clippy --workspace --all-targets -- -D warnings` (clean), `cargo fmt --all -- --check` (clean).
- **P4.1 (Expanded Full Benchmark — 1,075 items, 2026-12-18)**: Upgraded dual-gated IneqMath ingestion (space-separated implicit multiplication, full variable/domain declarations, `abs`/`nth-root`, equality & inequality constraint fuzzing; zero warnings).
  - **Benchmark Size**: **1,075 items** total (`benchmarks/full/`): Suite 0 (210) + Suite 1 (715 = 50 Seed + **665/1,352 IneqMath** [44 dev + 621 train]) + Suite 2 (150).
  - **Full Baseline Scoreboard (`--release`, 32 threads)**:
    - **False Proofs**: **0 / 1,075** (0.0% red line held).
    - **Proved**: 267 (24.8%) | **Disproved**: 206 (19.2%) | **Unknown**: 602 (56.0%).
    - **Latency**: P50 = 12 ms, P95 = 1,460 ms.
    - **IneqMath (665 real Olympiad problems)**: **91 / 665 (13.7%)** strictly proved with pure-L0 certificates (`dev`: 2/44, `train`: 89/621).
  - **Suite numbering updated (2026-12-18)**: reordered from easy to hard — Suite 0 (`suite0_soundness.jsonl`, 210), Suite 1 (`suite1_algebraic.jsonl`, 150), Suite 2 (`suite2_inequalities.jsonl`, 715 incl. 665 IneqMath), Suite 3 (Constants, Phase 2).
- **v0.2 Prover Upgrade (2026-12-18)**: Added pure-L0 automatic homogenization for linear sum constraints (`S = K`), non-strict `HomogUnit` origin normalization, radical lifting with conjugate positive multipliers (`L + R > 0`), boundary witness search in `bound`, 512-bit `BigInt` guard in `rational_ldlt`, 1.5s SDP `time_limit`, and fixed exponential recursion in `CertBuilder::prove_expr_pos_structural`. Zero new Olympiad black-box theorems added.
  - **1,075-Item Full Benchmark Comparison (`--release`, 32 threads, `OPENBLAS_NUM_THREADS=1`)**:
    - **False Proofs**: **0 / 1,075 (0.0%)** (red line held).
    - **Total Proved**: **267 → 320 (+53, +19.9%)** | **Disproved**: 206 | **Unknown**: 602 → 549.
    - **IneqMath (665 real Olympiad problems)**: **91 (13.7%) → 137 (20.6%)** (**+46 proved, +50.5% relative**).
    - **Constrained (`constrained`, 370)**: **9 → 57 (6.3x)** | **Bound (173)**: **18 → 27** (Seed: 5/5) | **Relation (358)**: **50 → 77** | **Radical (151)**: **0 → 4**.
    - **Latency**: P50 = 14 ms, **P95 = 365 ms** (down from 1,460 ms, 4x faster).
