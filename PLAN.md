# GenesisDiscovery Plan

## 1. Mission and Core Rules

**Long-term vision.** Build an autonomous, offline mathematical research engine in Rust
that proposes conjectures, builds machine-checked proofs or counterexamples, learns
reusable structure from its own verified work, and discovers genuinely new mathematics.

**Core rules.**
- **100% pure-Rust verification (`crates/verify`, zero C deps)**: Only the independent
  Rust verifier accepts a proof or disproof. False proof rate must remain 0%. Extend
  `verify` with sound, minimal, reusable Rust rules when needed.
- **Exact evidence levels**: Every claim carries exactly one level (`proved`, `disproved`,
  `numeric`, `known`, `checked`, `unknown`). Never merge levels.
- **Proof and novelty are separate**: A verified proof establishes truth, not priority.
  Equivalent forms, scalings, and linear combinations receive no separate discovery credit.
  Document every literature check before claiming novelty.
- **Leak-free discovery**: `crates/discover` must never access `benchmarks/`. Neither
  `prover` nor `bench` may depend on `discover`.
- **Mechanism vs. knowledge separation**: `crates/prover` implements general symbolic
  reasoning, unification, cone injection, and L0 composition mechanisms only. Do not
  hardcode specialized inequality tables or Padé coefficient tables in `prover`.
  `crates/discover` autonomously exports L0-certified knowledge archives loaded via
  `GENESIS_LEMMAS`.
- **Git discipline**: Do not commit or push unless the user explicitly asks (or inside an
  explicitly authorized `/goal` milestone workflow).

---

## 2. Current Framework Capabilities

### Workspace Architecture

| Crate | Role | Capabilities |
|---|---|---|
| `expr` | Symbolic core | Safe AST (`sqrt`, `root(x,k)`, `sum/prod/mean/square`, no `eval`), canonical printing, exact `BigRational`, rational intervals, sparse multivariate polynomials, CAD sign cells, scoped `Statement` and `Lower`. |
| `algebra` | Exact algebra | Exact number fields, Sturm real root isolation, rational nullspace, matrix factorizations, exact polynomial division and reduction. |
| `proof` | Proof builder | Scoped proof DAG builder (`ir::Builder`), L0 `CertBuilder`, root lifting, index relocation, series proof builders. |
| `egraph` | Saturation | Native `egglog` (3.0.0) equality and partial-order (`le`, `lt`, `pos`) rules exporting L0 certificates. |
| `verify` | Trusted kernel | 100% pure Rust, zero C deps. Profiles: `minimal_l0`, `scoped_logic`, `real_closed_field`, `pcf`, plus exact series, WZ, recurrence, harmonic, modular-series, creative-telescoping, and CMF/irrationality checkers. |
| `prover` | Proof search | Untrusted portfolio (`BaselineStrategy`), `Theory`/`Registry`, rational counterexample search, guarded rational substitution, pure-L0 SOS (`clarabel` SDP + Facial Reduction + exact rational $LDL^\top$), Hölder/Cauchy–Schwarz/Titu/AM–GM, radical envelopes, $O(1)$ `LemmaBank`, cooperative `--timeout`, `StepEnv` JSON-RPC. |
| `discover` | Discovery engine | Leak-free claim/evidence engine (`discovery` CLI), exact equivalence/orbit classes, conic NNLS+L0 screening, sparse search, certificate-first compositional discovery, PSLQ/LLL, series/PCF/CMF/recurrence generalization. |
| `bench` | Evaluation | Parallel benchmark runner (`rayon`, <= 48 threads), scoreboard, and offline replay CLI. |

### Frozen Benchmark
- `benchmarks/suite0_soundness.jsonl` through `benchmarks/suite6_lips.jsonl` (**5,000 items**
  across soundness, algebraic identities, IneqMath, constants/PCF, Olympiad, research, and
  LIPS/567NEQ; local `*_solution.jsonl.gz` archives are git-ignored).

### Standard Verification Commands

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --offline -- -D warnings
cargo test --workspace --release --offline
```

---

## 3. Milestones

Detailed records live in [docs/HISTORY.md](docs/HISTORY.md),
[docs/STAGE13_FINAL_ACCEPTANCE.md](docs/STAGE13_FINAL_ACCEPTANCE.md), and
[docs/CONSOLIDATED_L2_REGISTRY.md](docs/CONSOLIDATED_L2_REGISTRY.md).

| Milestone | Scope | Key Measured Result |
|---|---|---|
| **V6 · Proving & Refutation** | 5,000-item benchmark (Suites 0–6, 60 s timeout, 40 workers). | **3,529 proved**, **377 disproved**, 1,094 unknown. 3,906/3,906 offline replay (**0 false proofs**). |
| **P0–P5 · Symbolic Discovery** | Isolated claim/evidence engine, orbit/class transport, 3-var simplex sparse search. | Rediscovered AM–GM, Cauchy–Schwarz, sphere suprema, and quadratic families. `p5-final`: **255 proved**, **0 false proofs**. |
| **P6–P7 · Strong-Engine Boundary** | Conic screening, $O(1)$ `LemmaBank`, certificate-first `compose`. | `compose-v1`: 100 L0 local lemmas, 256 L0 theorems (**95 beyond 2 s baseline**, **0 false proofs**). |
| **V7–V9 · Ramanujan PCF & Series** | Rust PCF/series search (127.7B combinations), formula families, offline replay. | **154/155** catalog rows proved, **1,204/1,204** dependencies verified (**1,357/1,359** proved; Row 138 remained `numeric`). |
| **V10 · Pure-Symbolic Dual-Track (Stages 0–13)** | Track B pure-Rust verifiers + L2 arXiv/OEIS discovery loop & Track A Prover Core Waves 1–3. | **4,013 / 5,000 proved (80.26%, +484 vs V6)**, **377 disproved**, **0 false proofs**, **4,390/4,390 (100%)** offline replay (`3,680` `minimal_l0` + `13` `real_closed_field` + `320` `pcf`). Proved Row 138 (`Known`, `2610.16844`). Audited **38 `L2-Confirmed` families** (`6` unqualified + `32` corpus-qualified; `8` collapsed method-families). |

---

## 4. Active Plan (Stages 14–18 — Pure-Symbolic Knowledge-Driven Loop, No AI)

### Scope and Weighting
- **100% pure-symbolic (no AI/LLM)** across all five stages.
- **Track B (70% — First Priority)**: constants, infinite series, PCFs, irreducible 3×3 CMFs,
  effective irrationality bounds, and cross-track rational Padé envelope export.
- **Track A (30% — Second Priority)**: `LemmaBank` v2 general composition mechanisms,
  iterative diagnose-discover-fix loop, and general Wave 4 prover/kernel upgrades toward
  **>= 85.0%**.
- **Removed domains**: Graph theory, differential equations, and number theory remain
  permanently removed.

### Acceptance Criteria (Stages 14–18)

| Criterion | Stage 13 Baseline | Final Target (Stage 18) |
|---|---|---|
| **Soundness (Hard Gate)** | 0% false proofs, 0 C deps in `verify`, 0 `benchmarks/` refs in `discover` | **0% false proofs**, 100% fresh-binary offline replay, 100% negative mutation rejection, 0 C deps in `verify`, 0 leakage. |
| **Independent L2 Discoveries (Track B, 70%)** | 38 `L2-Confirmed` (6 unqualified + 32 corpus-qualified) | **>= 55 `L2-Confirmed` families** (+17 new, including **>= 11 unqualified**), audited against full-text arXiv `.tex` sources and live OEIS queries. |
| **Knowledge-Augmented Proving Gain (Core Causal Story)** | 0 net delta (`local_hits = 0` post-Wave-3) | **>= +80 net proved items** in equal-budget A/B ablation (`Arm 2: GENESIS_LEMMAS ON` vs `Arm 1: GENESIS_LEMMAS OFF`, `--threads 32 --timeout 15`), 0 regressions, 100% L0 replay. |
| **5,000-Item Benchmark Total (Track A, 30%)** | 4,013 proved (80.26%), 377 disproved | **>= 4,250 / 5,000 proved (>= 85.0%, >= +237 net)** with `GENESIS_LEMMAS` enabled. |
| **Iterative Diagnose-and-Fix Rule** | Static single-shot ablation | Log granular failure causes (`probe_reject`, `param_unify_miss`, `post_transform_miss`, `splice_fail`, `sdp_slack_zero`) every cycle; inspect failures, fix general `prover`/`discover` code, and re-run A/B ablation. Prune any sub-direction with 0 gain across 2 consecutive cycles. |

### Stage Breakdown

| Stage | Status | Focus | Core Deliverable |
|---|---|---|---|
| **Stage 14** | **Done** | Track B (70%) + Cross-Track | `SaddleShiftDeformedWzCert` (`Dougall (4,1,1,1)` proved, positive orders `1..=4` only), `ExactNonUnitBinomialSeriesLiftCert` (full generalized Raney, `1 <= Q < P <= 32, power <= 7`, strict `<= 10^-20` LHS/RHS width), `17` new corpus-qualified `L2-Confirmed` (`10` `14A` + `7` `14C-1..7`; `14B-1` `Known-Equivalent` via `2212.09965`; cumulative **`55` L2: `6` unqual. + `49` qual., `9` collapsed**), `660/660` mutations rejected, `425/425` pure-L0 Padé rational envelopes exported. |
| **Stage 15** | Pending | Track A (30%) · Iterative Loop | `LemmaBank` v2 (free-parameter $t$ unification, conic lemma injection into SOS, post-transform calls, boundary-probe filtering) + Cycles 1–3 diagnose-discover-fix loop targeting **>= +50** A/B gain. |
| **Stage 16** | Pending | Track B (70%) | Cohen `CF 6.12.1`/`CF 6.10.42` pre-filters, irreducible 3×3 CMFs, effective irrationality ($\mu$ upper-bound) PCFs, full-text arXiv + OEIS L2 audits toward **>= 55** L2 (**>= 11** unqualified). |
| **Stage 17** | Pending | Track A (30%) · Iterative Loop | Minimal pure-Rust variable-exponent/log-power rules in `verify` + Wave 4 nonlinear equality/`Bound`/`Relation` upgrades + Cycles 4–5 knowledge loop targeting **>= 4,250 (85%+)** and **>= +80** A/B gain. |
| **Stage 18** | Pending | Final Acceptance | Fresh-binary Arm 1 (OFF) vs Arm 2 (ON) 5,000-item benchmark + 100% offline replay + `STAGE18_FINAL_ACCEPTANCE.md` + updated `CONSOLIDATED_L2_REGISTRY.md` + GPT 6.3 Astra final audit. |

### Stage Details

- **Stage 14 — Track B Saddle-Boundary & End-to-End Binomial Verifiers + Cross-Track Padé Export**
  - Extend [deform_series.rs](crates/verify/src/deform_series.rs) with a pure-Rust
    saddle/finite-truncation remainder rule (`0` C deps) to prove positive-step
    `Dougall (4,1,1,1)` and attack Stage 9 `numeric` PSLQ leads (`9D-019`, `9C-077`).
  - Upgrade [fuss_catalan.rs](crates/verify/src/fuss_catalan.rs) for end-to-end pure-L0
    infinite-series certificates on non-unit $\binom{Pn}{Qn}$ series.
  - Export L0-certified two-point (interior + boundary) rational Padé upper/lower envelopes
    from Track B continued fractions (`sqrt(1+z)`, `(1+z)^(p/q)`, reciprocal products) into
    the leak-free knowledge archive.

- **Stage 15 — `LemmaBank` v2 & Iterative Knowledge-Proving Loop (Cycles 1–3)**
  - Upgrade [lemma_bank.rs](crates/prover/src/lemma_bank.rs),
    [search.rs](crates/prover/src/search.rs), and `crates/prover/src/sos/` with general
    mechanisms only (no hardcoded theorems):
    1. Free-parameter ($t > 0$) schema unification and global mean/ratio instantiation.
    2. Conic Lemma Injection ($P(x) = \text{SOS}(x) + \sum_j \lambda_j M_j(x) L_j(x)$,
       $\lambda_j \in \mathbb{Q}_{\ge 0}$) splicing L0 `CaseSplit` certificates of discovered
       non-SOS generators.
    3. Post-transform invocation (after substitution/homogenization) and boundary-probe
       subset filtering.
  - Upgrade leak-free `crates/discover/` to synthesize and L0-certify free-parameter
    convexity schemas, multiplicative-constraint ($xyz = 1$) rational power-reduction bounds,
    and 3-/4-variable non-SOS symmetric/cyclic conic generators.
  - Run **>= 3 iterative Diagnose -> Fix -> Equal-Budget A/B Ablation cycles** on Suites 2,
    4, 5, and 6. Inspect per-cycle failure telemetry, fix matcher/instantiator/splicer bugs
    and archive gaps, and repeat until `Arm 2 - Arm 1 >= +50` net proved (`0` false proofs).

- **Stage 16 — Track B Irreducible 3×3 CMFs & Effective Irrationality Discovery**
  - Add symbolic pre-filters for Cohen `CF 6.12.1` and `CF 6.10.42` in
    `ClassicalReductionRejector`.
  - Search irreducible 3×3 Conservative Matrix Fields (${}_3F_2$ multi-parameter
    trajectories), higher-order parabolic towers, and effective irrationality-measure ($\mu$
    upper-bound) PCFs using [cmf_pcf.rs](crates/verify/src/pcf/cmf_pcf.rs) and
    [irrationality.rs](crates/verify/src/pcf/irrationality.rs).
  - Audit all new families against full-text arXiv `.tex` sources and live OEIS queries
    toward **>= 55** total (**>= 11** unqualified) `L2-Confirmed` families.

- **Stage 17 — General Prover Core Wave 4 & Knowledge Loop Iteration (`>= 85.0%` & `>= +80` A/B Gain)**
  - Add minimal pure-Rust variable-exponent / log-power interval-monotonicity rules in
    `crates/verify/` (`0` C deps) paired with Track B rational envelopes to target the `32`
    variable-exponent unknowns.
  - Upgrade general nonlinear equality resultant elimination and `Bound`/`Relation`
    critical-point/boundary solvers in `crates/prover/`.
  - Run **Cycles 4–5 of the iterative Knowledge-Proving Loop** across all 5,000 items to
    reach **>= 4,250 / 5,000 (`>= 85.0%`)** total proved and **>= +80** net
    `Arm 2 - Arm 1` knowledge gain.

- **Stage 18 — Fresh-Binary Final Acceptance, A/B Knowledge Ablation & Consolidated Audit**
  - Rebuild `target/release/bench` cleanly; run full 5,000-item Arm 1 (`GENESIS_LEMMAS` OFF)
    and Arm 2 (`GENESIS_LEMMAS` ON) benchmarks (`--threads 32 --timeout 15`) with `100%`
    standalone offline replay.
  - Publish `docs/STAGE18_FINAL_ACCEPTANCE.md` and update
    [docs/CONSOLIDATED_L2_REGISTRY.md](docs/CONSOLIDATED_L2_REGISTRY.md).
  - Complete GPT 6.3 Astra strict read-only final audit via local `codex` CLI.
