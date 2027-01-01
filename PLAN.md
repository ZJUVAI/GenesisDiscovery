# GenesisDiscovery Plan

## 1. Mission and Core Rules

**Long-term vision.** Build an autonomous, offline mathematical research engine in Rust
that can propose conjectures, construct machine-checked proofs or counterexamples, learn
reusable structure from its own verified work, and discover genuinely new, publishable
mathematics.

**Core rules.**
- **100% pure-Rust verification (`crates/verify`, zero C deps)**: Only the independent
  Rust verifier can accept a proof or disproof. False proof rate must remain 0%. When an
  important proof method is not yet supported, extend `verify` with sound, minimal,
  reusable Rust rules rather than relying on unverified prose steps.
- **Exact evidence levels**: Every claim carries exactly one level (`proved`, `disproved`,
  `numeric`, `known`, `checked`, `unknown`). Never merge levels.
- **Proof and novelty are separate**: A verified proof establishes truth, not priority.
  Equivalent forms, scalings, and linear combinations receive no separate discovery credit.
  Never claim novelty without a documented literature check (queries, date, closest known
  work, and exact differences).
- **Leak-free discovery**: `crates/discover` must never access `benchmarks/`. Neither
  `prover` nor `bench` may depend on `discover`.
- **Git discipline**: Do not commit or push unless the user explicitly asks.

---

## 2. Current Framework Capabilities

### Workspace Architecture

| Crate | Role | Capabilities |
|---|---|---|
| `expr` | Symbolic core | Safe AST (`sqrt`, `root(x,k)`, `sum/prod/mean/square`, no `eval`), canonical printing, exact `BigRational`, rational intervals, sparse multivariate polynomials, CAD sign cells, scoped `Statement` and `Lower`. |
| `algebra` | Exact algebra | Exact number fields, Sturm real root isolation, rational nullspace, matrix factorizations, exact polynomial division and reduction. |
| `proof` | Proof builder | Scoped proof DAG builder (`ir::Builder`), L0 `CertBuilder`, root lifting, index relocation, series proof builders. |
| `egraph` | Saturation | Native `egglog` (3.0.0) equality and partial-order (`le`, `lt`, `pos`) rules exporting L0 certificates. |
| `verify` | Trusted kernel | 100% pure Rust, zero C deps. Profiles: `minimal_l0` (ordered field, $x^2 \ge 0$, `PolyIdentity`, `RadicalLift`, `Homogenize`, `CaseSplit`, exact rational/interval counterexamples), `scoped_logic`, `real_closed_field`, `pcf`, plus exact series, WZ, recurrence, harmonic, modular-series, and finite-sum checkers. |
| `prover` | Proof search | Untrusted portfolio (`BaselineStrategy`), `Theory`/`Registry`, rational counterexample search, guarded rational substitution, pure-L0 SOS (`clarabel` SDP + Facial Reduction + exact rational $LDL^\top$ + chordal/$S_n$/$C_n$/paired-$S_k$ symmetry SOS), Hölder/Cauchy–Schwarz/Titu/AM–GM, radical envelopes, subterm local bounding, Buffalo Way, $O(1)$ `LemmaBank`, cooperative `--timeout`, `StepEnv` JSON-RPC. |
| `discover` | Discovery engine | Leak-free claim/evidence engine (`discovery` CLI), exact equivalence/orbit classes, conic NNLS+L0 screening (`screen`), 3-var simplex search (`sparse`), certificate-first compositional discovery (`compose`), series/PCF/recurrence/finite-sum generalization. |
| `bench` | Evaluation | Parallel benchmark runner (`rayon`, $\le 48$ threads), scoreboard, and offline replay CLI. |

### Frozen Benchmark
- `benchmarks/suite0_soundness.jsonl` through `benchmarks/suite6_lips.jsonl` (**5,000 items**
  across soundness, algebraic identities, IneqMath, constants/PCF, Olympiad, research, and
  LIPS/567NEQ; local `*_solution.jsonl.gz` archives are git-ignored).

### Standard Verification Commands

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --release
```

---

## 3. Milestones

Detailed logs are archived in [docs/HISTORY.md](docs/HISTORY.md).

| Milestone | Scope | Key Measured Result |
|---|---|---|
| **V6 · Proving & Refutation** | 5,000-item benchmark (Suites 0–6, 60 s timeout, 40 workers). | **3,529 proved**, **377 disproved**, 1,094 unknown in 440.6 s wall time. All 3,906 decisions passed offline replay (**0 false proofs**). |
| **P0–P5 · Symbolic Discovery** | Landlock-isolated claim/evidence engine, orbit/class transport, 3-var simplex sparse search. | Blindly rediscovered AM–GM, Cauchy–Schwarz, 4 unattained sphere suprema, and 3 quadratic families (`5/5` held-out each). `p5-final`: **255 proved** (18 rational, 77 off-center), **0 false proofs**. |
| **P6–P7 · Strong-Engine Boundary** | Conic screening, $O(1)$ `LemmaBank`, certificate-first compositional discovery (`compose`). | `p5-final` (114 unique) and higher-degree `sparse` (196) were 100% solved by 2 s baseline (`beyond_baseline = 0`). $O(1)$ `LemmaBank` improved Suite 6 to **293 proved** (P50 389 ms, 15 timeouts). `compose-v1` produced 100 L0 local lemmas and 256 L0 theorems, with **95 (37.1%) strictly beyond 2 s baseline** (**0 false proofs**). |
| **V7 · Ramanujan PCF & Series** | Rust PCF discovery + bounded series search (127.7B combinations, 18 targets). | $\ge 90\%$ PCF recovery at $\ge 100\times$ speedup on fixed suites. Series search found 1,359 numerical matches reducing to 155 rows across 17 constants. |
| **V8 · Formula Families** | General formula inference and offline replay on the 155-row catalog. | Inferred two classical logarithm laws; **42/155** catalog rows passed offline replay. |
| **V9 · Series Proofs & Studies** | Offline proof expansion, dependency registry, and parametric series studies. | Raised catalog verification to **154/155** (only **Row 138** remains `numeric`) and independently replayed all 1,204 duplicate/linear dependencies (**1,357/1,359** proved, all 1,204 mutations rejected). Studies 542–543 produced squared/linear denominator series families (novelty open). |

---

## 4. Active Plan

### Current Scope (Dual-Track)
- **Track B (First Priority) — Constants, Infinite Series, and Continued Fractions**:
  constants relations, hypergeometric/binomial/harmonic infinite series, and polynomial
  continued fractions (PCF). Finite sums are kept as an internal tool for partial sums and
  recurrences.
- **Track A (Second Priority) — Inequalities and Algebra**:
  algebraic identities, sharp parametric inequalities (with exact best constants and
  equality/limiting proofs), and reusable local lemmas that improve the strong prover.
- **Removed domains**: Graph theory, differential equations, and number theory have been
  permanently removed from the codebase and plan.

### Stage Overview

| Stage | Status | Track | Primary Deliverable |
|---|---|---|---|
| **Stage 0** | **Done** | Both | Remove graph theory, ODE, and number theory; verify workspace; rewrite `PLAN.md`. |
| **Stage 1** | **Done** | Track B | Pure-Rust series/PCF registry + 100% pure-Rust verification & literature audit of top V9 candidates. |
| **Stage 2** | **Done** | Track B | 4 new pure-Rust verifiers, Row 138 dual exclusions, & 4 Track B families (Helium + Astra audited). |
| **Stage 3** | **Done** | Track A | `sharp_param` L0 verifier, 7 sharp parametric theorems (Helium + Astra audited), & `LemmaBank::LocalIndex` ablation. |
| **Stage 4** | **Next** | Track B | Higher-order deformed 2D WZ series, symbolic-$j$ Fuss–Catalan, & new iterated Bauer–Muir PCFs. |
| **Stage 5** | Planned | Track A | 2-variable homogeneous/cyclic sharp parametric inequalities & 2-variable `LocalIndex` ablation on Suites 4–6. |

### Stage 0 — Scope Cleanup & Plan Reset (Done)
- Removed graph theory (`star`, `planar`, `isolated`, `sign_mix`, `seven`, `six`, `polygon`,
  `dual_six`, `walk_*`, `tree_boundary`, `chord`, `circulation`, `path_sdp`, etc.) and
  differential equations (`conserve`) from `crates/verify`, `crates/discover`, and `tools/v9`.
- Verified `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets -- -D warnings`,
  and `cargo test --workspace --release` all pass with 0 failures and 0 warnings.
- Rewrote `PLAN.md` with current framework capabilities, concise milestones, and the active
  dual-track plan.

### Stage 1 — Track B Foundation & Baseline Audit (Done)
**Deliverables.**
- **Pure-Rust `verify` modules (zero C deps)**: Promoted [series_links.rs](crates/verify/src/series_links.rs)
  and [series_lift.rs](crates/verify/src/series_lift.rs) (including exact closed-form $C$ product
  checks, bounded rational interval consistency checks, and zero-rate / empty-summand guards);
  delegated `examples/series_links.rs`, `examples/series_lift.rs`, and `examples/odd_square.rs`
  to those library APIs without changing CLI contracts.
- **Pure-Rust offline baseline replay**: Added [track_b_replay.rs](crates/verify/examples/track_b_replay.rs)
  with self-contained FIPS 180-4 SHA-256 verification. Replayed all 17 `proofs.json` modes
  (174 entries, **154 `proved` / 1 `numeric`** [Row 138], 36 DAG edges, 174 binding + 174 target
  mutations rejected), all 1,359 `links.json.gz` records (155 retained, 32 repeats, 1,172
  combinations, 1,204 dependencies verified, 1,204 mutations rejected, **1,357 `proved` / 2
  `numeric`**), and Studies 542–543 (36 `reverse_log` cases / 72 goals, 276 unique `odd` goals,
  138 `odd_square` points + $10^{-32}$ interval checks / 690 mutations rejected, 973 `series_lift`
  laws [`checked`: 429 canonical + 544 scaled] / 1,951 mutations rejected, 138 specializations
  covering 69 distinct laws).
- **Pure-Rust registry & deduplication**: Added [registry.rs](crates/discover/src/registry.rs)
  and [track_b_registry.rs](crates/discover/src/bin/track_b_registry.rs) (zero `benchmarks/`
  references; SHA-256-pinned archives; full `verify::series_links` / `verify::series_lift`
  replay; strict evidence propagation). Re-derived the exact 155/32/1,172 link map, normalized
  all 973 lift triples (429 canonical + 544 scaled), indexed all **32** distinct `tools/v7/library.py`
  PCF classes (800 tail keys over shifts `12..=36`; bounded `no_match_within_bounds` verdict), and
  classified Study 176 Trial 15 as **`independent`** within the rational partial-fraction basis.
- **Audit & literature review**: Published [TRACK_B_STAGE1_AUDIT.md](docs/TRACK_B_STAGE1_AUDIT.md)
  covering Studies 542–543, Row 135, Study 176 Trial 15, and Modular $1/\pi$ / Shifted-WZ /
  Dougall families (21 documented `search_web` queries dated `2027-01-01`).
- **Independent review & checks**: Completed GPT 6.3 Astra strict read-only review and fixed all
  flagged items (zero-denominator guard `k <= 1`, exact set uniqueness checks, bounded interval
  iterations, zero-rate/empty-summand rejection, archive digest pinning, strict parent-level
  propagation, `b0_override` at shift 0, audit wording & differential identity). `cargo fmt`,
  `cargo clippy -D warnings`, `cargo test --workspace --release` (incl. 80 `verify` and 5
  `track_b_registry` tests), `cargo tree -p verify` (zero C deps), Python `replay.py` /
  `registry.py` regressions all pass.

### Stage 2 — Track B Novel Formula Families Sprint (Done)
**Deliverables.**
- **4 new pure-Rust `verify` modules (zero C deps)**: [parametric_wz.rs](crates/verify/src/parametric_wz.rs)
  (`12/12` tests), [fuss_catalan.rs](crates/verify/src/fuss_catalan.rs) (`6/6` tests),
  [deform_series.rs](crates/verify/src/deform_series.rs) (`10/10` tests, hardened after GPT 6.3 Astra
  P0 audit for terminal boundary decay, axis equality, `TailAxis::K` guard, and polydisc pole
  checks), and [pcf/parametric.rs](crates/verify/src/pcf/parametric.rs) (`10/10` tests).
- **Row 138 campaign**: [row138_campaign.rs](crates/discover/src/bin/row138_campaign.rs) and
  [ROW_138_CAMPAIGN.md](docs/ROW_138_CAMPAIGN.md) verified `19,322 / 19,322` exact `BigRational`
  dual infeasibility certificates across rate-$1/4$ Markov–WZ boxes, plus Whipple ($\Delta = 192$)
  and elliptic $K(x)$ period obstructions. Row 138 remains `numeric`.
- **Track B frontier families**: [track_b_frontier.rs](crates/discover/src/bin/track_b_frontier.rs)
  and [TRACK_B_STAGE2_DISCOVERIES.md](docs/TRACK_B_STAGE2_DISCOVERIES.md) (`732/732` tested
  mutations rejected; audited by GPT 6.3 Astra and 48-query `Gemini Helium (High)` review):
  - Family 1 (`fuss_catalan`, `checked`): `114` higher-power ($p \in \{3,4,5\}$) multi-shift laws
    (`57` single-log + `57` pure-rational) and universal $p=3, m=1$ law $w(j) = (1, -2(2j-1))$
    (`open explicit formula of known method`).
  - Family 2 (`parametric_wz`, `proved`, `known`): `4` Rank-2 coupled WZ theorems.
  - Family 3 (`deform_series`, `proved`): `7` `DeformedWzCert` / `42` `DeformedHarmonicGoal`
    theorems (stride-$m$ inverse-binomial and $1/\binom{2k}{k}^2$ mixed harmonic extraction).
  - Family 4 (`pcf::parametric`, `proved`): `8` accelerated parametric PCFs (`32/32`
    `no_match_within_bounds` vs all 32 `TrackBRegistry` classes), led by Family 4A iterated
    quadratic Bauer–Muir hierarchy for $\frac{4p}{\sqrt{4p+1}}\operatorname{arsinh}(\frac{1}{2\sqrt{p}})$
    (+5.23 digits at $N=20, p=2$; `open explicit formula of known method`).

### Stage 3 — Track A Novel Parametric Inequalities & Prover Loop (Done)
**Deliverables.**
- **Pure-L0 parametric sharpness verifier**: [sharp_param.rs](crates/verify/src/sharp_param.rs)
  (`12/12` tests, hardened after GPT 6.3 Astra P0/P1/P2 audit for auxiliary assumption
  satisfiability, piecewise regime problem identity, and total unused-witness checks).
- **7 verified sharp parametric theorems (3 families)**: [sharp_discover.rs](crates/discover/src/bin/sharp_discover.rs)
  and [TRACK_A_STAGE3_DISCOVERIES.md](docs/TRACK_A_STAGE3_DISCOVERIES.md) (`14` pure-L0
  sharpness/regime certificates, `2,555` L0 steps, `1.40 s`, `30/30` mutations rejected; audited
  by GPT 6.3 Astra and 40-query `Gemini Helium (High)` review):
  - Family A (`A1`–`A3`, `unresolved`): joint compensating negative-power product-simplex bounds
    ($a < n-1 < b$, sharp threshold $\lambda^*(a, b; n)$).
  - Family B (`B1`–`B2`, `known method, exact-form priority unresolved`): piecewise degree-4/4
    Maxwell bitangent jump envelope (`B1`) and cubic shifted AM–GM extension (`B2`).
  - Family C (`C1`–`C2`, `known method, exact-form priority unresolved`): 5-contact `[2/2]`
    Hermite–Padé radical stability family over $-1 < a < 1$ (`C2`) and `[1/1]` unification (`C1`).
- **`LemmaBank::LocalIndex` compositional rewriting & ablation**: [lemma_bank.rs](crates/prover/src/lemma_bank.rs),
  [search.rs](crates/prover/src/search.rs), [lemma_bank_local.rs](crates/prover/tests/lemma_bank_local.rs)
  (`9/9` tests), and [local_lemma_export.rs](crates/discover/src/bin/local_lemma_export.rs)
  (`2,022` leak-free multi-center L0 lemmas, `0` `benchmarks/` refs). Equal configured
  timeout/thread ablation (`--threads 32 --timeout 15`, `2,766/2,766` offline replay, **0 false proofs**):
  Suite 4 `629` / `628` / `628` proved (`2` disproved); Suite 6 `292` / `291` / `292` proved
  (`923` / `921` / `922` combined; budget-starvation regression eliminated: `567_pdf_P312`
  `15,086 ms` timeout → `54 ms` proved, Suite 6 wall time `98.47 s` → `68.59 s`). Post-`THEORIES`
  1-variable local rewrites yielded no net solve-rate gain vs baseline on Suites 4 & 6.
- **Repository hygiene**: Pruned `1,199` redundant one-off files (`16.85 MiB`) from `library/`,
  legacy `tools/discovery_*.py`, `tools/v7/`, and `tools/v9/` while keeping all `.md` docs and
  core Track B replay files green.

### Stage 4 — Track B Higher-Order Deformed Series & Multi-Parameter PCFs (Done)
**Deliverables.**
- **Discovery binary & report**: [track_b_stage4.rs](crates/discover/src/bin/track_b_stage4.rs) and
  [TRACK_B_STAGE4_DISCOVERIES.md](docs/TRACK_B_STAGE4_DISCOVERIES.md) (`370/370` tested negative
  mutations rejected, `0` accepted; audited by 47-query `Gemini Helium (High)` review and GPT 6.3
  Astra strict read-only audit; all H1–H4 and M1–M11 findings resolved):
  - **Target 4.1A** (`deform_series`, `proved` truncated polydisc profile; external analytic
    derivation for 2D boundary decay): `18` `DeformedWzCert` (`9` genuine 2D `(n, k)` pairs across
    `TailAxis::N` and `TailAxis::K`), `61` `DeformedHarmonicGoal` ($\rho_n = 1/4, 4/27, 1/16$;
    positive quartic 4.1A-4 noted as exact 2-step regrouping of 4.1A-1).
  - **Target 4.1B** (`deform_series`, `proved` polydisc profile): `3` `DeformedWzCert`, `15`
    order-4 `TelescopingNegativeInitialG` goals (`48/48` mutations rejected).
  - **Target 4.2A** (`checker.rs` + `fuss_catalan.rs`): `5` L0 `verify_proof` expanded polynomial
    identities in $\mathbb{Q}[j, t, u]$, `44` exact residue checks, `22` `MultiShiftLiftCert`
    (`checked`) + `22` $10^{-24}$ interval checks (`115/115` mutations rejected), exact
    $C_3^{(d)}(j)/C_2^{(d)}(j)$ and $C_4^{(1)}(j)$ formulas, and asymptotic degree-bound exclusion
    of normalized polynomial weights for $p=4, m=1$ (`unresolved`).
  - **Target 4.2B** (`pcf::parametric`, `proved` for Euler-series equivalence over all real
    $p \ge 2$): `14` accelerated parametric PCFs (`12,376` modifiers checked, `56/56` mutations
    rejected, `56/56` label-restricted `no_match_within_bounds` exact-key registry lookups;
    `known method, exact-form priority unresolved`), plus irreducible-Casoratian obstructions on
    Catalan, $\operatorname{arsinh}^2$, and $\operatorname{Li}_2$.

### Stage 5 — Track A 2-Variable Cyclic Local Bounds & Prover Loop (Done)
**Deliverables.**
- **9 sharp parametric theorems (3 families)**: [sharp_stage5.rs](crates/discover/src/bin/sharp_stage5.rs)
  and [TRACK_A_STAGE5_DISCOVERIES.md](docs/TRACK_A_STAGE5_DISCOVERIES.md) (`18` pure-L0 sharpness
  certificates, `2` strict-excess proofs, `3,765` L0 steps in `0.70 s`, `41/41` mutations rejected,
  `18/18` exact 128-bit counterexamples, `5/5` structural mutations rejected; audited by 68-query
  `Gemini Helium (High)` review and GPT 6.3 Astra strict read-only audit):
  - **Family 5A** (`5A1`–`5A4`): cyclic 3-var Padé-radical (`5A3` at $a=1/2$ noted as `known` via
    `567_pdf_P178`).
  - **Family 5B** (`5B1` `unresolved`, `5B2` `known method, exact-form priority unresolved`):
    curved quadratic phase boundary $a^2+3ab+4b^2=a+4b$ with asymmetric interior double-root
    minimum (`5B1`), and cyclic $\sum x/(x+ay+bz)$ split at $a+b=2$ (`5B2`).
  - **Family 5C** (`5C1`–`5C2` `known method, exact-form priority unresolved`; `5C3` `known`
    elementary combination): Lehmer-3 / contraharmonic mean envelopes including irrational transition
    $p^* = 1+\sqrt{2}/2$ (`5C2`).
- **2-variable `LemmaBank::LocalIndex` & Suites 4, 5, 6 ablation**:
  [lemma_bank.rs](crates/prover/src/lemma_bank.rs),
  [lemma_bank_local.rs](crates/prover/tests/lemma_bank_local.rs) (`8/8` tests; Astra symmetry
  `None == None` fix applied), and [local_lemma_export.rs](crates/discover/src/bin/local_lemma_export.rs)
  (`2,122` verified leak-free lemmas: `2,022` 1-var + `100` 2-var). Equal-budget 3-way ablation
  (`--threads 32 --timeout 15`, **`4,582/4,582` offline replays, 0 false proofs**): Suite 4
  `628 / 628 / 628` (`2` disproved), Suite 5 `606 / 606 / 606`, Suite 6 `291 / 291 / 292`
  (`local_attempts = 50`, `local_term_hits = 132` [`70` 2-var], `local_hits = 0`; sole Suite 6
  `+1` flip is near-timeout timing variation, no demonstrated solve-rate gain).

### Stage 6 — Track B Verifier Upgrades (`checked` -> `proved` & 2D Boundary Closure) + Depth-3/4 PCFs (Done)
**Deliverables.**
- **3 upgraded pure-Rust `verify` modules (zero C deps, `117/117` tests passing)**:
  - [deform_series.rs](crates/verify/src/deform_series.rs) (`16/16` tests): added
    `TwoIndexWzBoundaryCert` / `TwoIndexDeformedSumCert` closing both horizontal and vertical 2D
    diagonal boundaries inside the kernel (infinite-sum equality in
    $\mathbb{R}[s,t]/(s^{M+1},t^{N+1})$, finite cert arithmetic in $\mathbb{Q}$, checked `i64`
    index bounds).
  - [fuss_catalan.rs](crates/verify/src/fuss_catalan.rs) (`12/12` tests): added
    `ExactBinomialSeriesLiftCert` (`EvidenceLevel::Proved`, $p=2..5$ unit tests + $10^{-20}$
    `BigRational` interval checks; Lagrange inversion identity documented as profile axiom).
  - [pcf/parametric.rs](crates/verify/src/pcf/parametric.rs) (`14/14` tests): generalized
    finite-prefix overrides to arbitrary `a_overrides`/`b_overrides` + exact `prefix_scales`
    equivalence multipliers, natively verifying Depth 0 → Depth 4 Bauer–Muir chains.
- **Stage 6.2 discovery & dual audit**: [track_b_stage6.rs](crates/discover/src/bin/track_b_stage6.rs)
  and [TRACK_B_STAGE6_DISCOVERIES.md](docs/TRACK_B_STAGE6_DISCOVERIES.md) (**`807/807` negative
  mutations rejected, `0` accepted**; audited by 37-query `Gemini Helium (High)` review and GPT 6.3
  Astra strict read-only audit; all H1–H2, M1–M5, and L1 fixes applied):
  - **Family 6A** (`proved`): `25` `TwoIndexDeformedSumCert` (`9` Stage 4 upgrades + `16` shift
    variations on $\mathbb{R}[s,t]/(s^5,t^4)$) + `18` order-$t^3$ `DeformedHarmonicGoal` certs
    (`127/127` mutations rejected; `6A-1` at $a_0=1$ and `6A-4` `known`, others `known method,
    exact-form priority unresolved`).
  - **Family 6B** (`proved`): `108` `ExactBinomialSeriesLiftCert` (`48` pure-rational + `60`
    single-log, $p \in \{3,4,5,6\}$, `108/108` $10^{-20}$ interval checks, `540/540` mutations
    rejected; `known method, exact-form priority unresolved`).
  - **Family 6C** (`proved` Euler-series equivalence): `28` accelerated iterated Bauer–Muir PCFs
    (`16` Depth-1..4 ${}_2F_1$ up to `+8.40` numeric digits at Depth 4, `6` Depth-2 Lerch/root,
    `6` Depth-3 shifted-domain + `6` documented $p \ge 2$ prefix-positivity obstructions;
    `140/140` mutations rejected; `106/106` label-agnostic structural tail scans returned `0`
    matches across all `32` `TrackBRegistry` classes; `known method, exact-form priority unresolved`).

### Stage 7 — Track A Multi-Phase ($K \ge 3$) Sharp Parametric Verifier & 3-/4-Var Discoveries (Done)
**Deliverables.**
- **Pure-Rust verifier upgrade ([sharp_param.rs](crates/verify/src/sharp_param.rs), zero C deps, `16/16` tests)**:
  added `PartitionCert::ExhaustiveChainSplit`, `PartitionedPiecewiseSharpTheorem`, and
  `verify_partitioned_piecewise_sharp` ($K \ge 3$ ordered threshold regimes with pure-L0 adjacent
  `ordering_certs` replayed under `global_param_assumptions`), hardened after GPT 6.3 Astra **V1**
  review to enforce parameter-only constant sides and consistent objective sides across regimes.
- **6 distinct multi-phase pure-L0 theorems ([sharp_stage7.rs](crates/discover/src/bin/sharp_stage7.rs),
  [TRACK_A_STAGE7_DISCOVERIES.md](docs/TRACK_A_STAGE7_DISCOVERIES.md), `2.66 s`)**:
  - `4` with $K = 3$ and `2` with $K = 4$; `3` in 3 vars and `3` in 4 vars; `20` certified regimes;
    `5/6` with symbolic parameter-dependent thresholds (`7A1`, `7A2`, `7B1`, `7B2`, `7C1`
    asymmetric radical edge stationary point + $C^1$-smooth bifurcations, `7C2` four-stratum 4-var
    simplex envelope).
  - **`8,092 + 18 = 8,110`** pure-L0 steps replayed, **`46/46`** exact `BigRational`
    counterexamples verified (`disproved`, 128-bit interval precision), **`55/55`** negative and
    structural mutations rejected (`0` accepted).
  - Audited by 47-query `Gemini Helium (High)` review (`known method, exact-form priority
    unresolved` for all six theorems; reductions and classical special cases documented) and
    GPT 6.3 Astra strict read-only review (V1 fixed, R1–R4 corrected).

### Stage 8 — Next Search–Verify–Audit Cycle (Planned)
- **Track B**: Full-PDF verification of highest-priority unresolved families against Cohen
  `arXiv:2607.06581` / `arXiv:2409.06086`, Au `arXiv:2602.08721`, and Pilehrood `arXiv:1104.3659`;
  explore higher-order ($p \ge 5$) harmonic-weight Fuss–Catalan series and new Row 138
  hypergeometric transformation routes.
- **Track A**: Extend `LemmaBank::LocalIndex` to weighted/parametric-constant and
  radical-coefficient local bounds (addressing Stage 5 ablation diagnosis) and re-run paired
  Suites 4–6 ablations; explore non-reducible $K \ge 3$ asymmetric radical envelopes.
