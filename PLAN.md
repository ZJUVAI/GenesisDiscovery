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
| **V10 · Pure-Symbolic Dual-Track (Stages 8–13)** | Track B pure-Rust verifiers + L2 arXiv/OEIS discovery loop & Track A Prover Core Waves 1–3 on the 5,000-item benchmark. | **4,013 / 5,000 proved (80.26%, +484 vs V6 / +493 vs Stage 9)**, **377 disproved**, **0 false proofs**, **4,390/4,390 (100%)** fresh-binary offline replay (`3,680` `minimal_l0` + `13` `real_closed_field` + `320` `pcf`). Proved Row 138 (`Known` via `2610.16844`). Audited **38 independent `L2-Confirmed` families** (`6` unqualified + `32` corpus-qualified; `8` collapsed method-families) against `27` full-text arXiv e-prints & `226+` live OEIS queries. |

---

## 4. Active Plan

### Current Scope (Pure-Symbolic Dual-Track, No AI)
- **Track B (70% — First Priority) — Constants, Infinite Series, and Continued Fractions**:
  constants relations, hypergeometric/binomial/harmonic infinite series, polynomial continued
  fractions (PCF), high-precision PSLQ/LLL relation discovery, and Conservative Matrix Fields
  (CMF). Finite sums remain an internal tool for partial sums and recurrences.
- **Track A (30% — Second Priority) — Inequalities and Algebra**:
  prover-boosting parametric/radical local lemmas, general symbolic proving upgrades, and
  genuinely non-reducible multi-phase sharp parametric inequalities.
- **Removed domains**: Graph theory, differential equations, and number theory remain
  permanently removed from the codebase and plan.

### Long-Term Pure-Symbolic Acceptance Criteria (Stages 8–13)

| Criterion | Stage 7 Baseline | Final Target | Stage 13 Verified Result |
|---|---|---|---|
| **Soundness (Hard Gate)** | 0% false proofs, 0 C deps in `verify`, 0 `benchmarks/` refs in `discover` | **0% false proofs**, 100% offline replay, 100% negative mutation rejection, 0 leakage | **MET** — **0% false proofs**, **4,390/4,390 (100%)** fresh-binary offline replay (`+1,867/1,867` `LemmaBank` arm), **100%** negative mutation rejection, **0 C deps** in `verify`, **0 `benchmarks/` refs** in `discover`. |
| **Independent L2 Discoveries** | 0 confirmed L2 (L1 web-checked candidates only) | **≥ 25 independent L2 results** (deduplicated; verified against full-text arXiv PDFs + OEIS; internal audit reports, no paper drafts) | **MET (`+13`)** — **38 `L2-Confirmed` independent families** (`6` unqualified + `32` corpus-qualified; `8` collapsed method-families) across `27` full-text arXiv e-prints & `226+` live OEIS queries ([CONSOLIDATED_L2_REGISTRY.md](docs/CONSOLIDATED_L2_REGISTRY.md)). |
| **5,000-Item Benchmark** | 3,529 proved (70.6%), 377 disproved | **≥ 4,000 proved (≥ 80.0%, net ≥ +471 proved)** in pure-symbolic mode | **MET (`+13`)** — **4,013 / 5,000 proved (80.26%, `+484` vs Stage 7 / `+493` vs Stage 9)**, `377` disproved, `610` unknown, `17` timeouts (`--threads 32 --timeout 15`). |
| **Lemma Feedback Gain** | `local_hits = 0` on Suites 4–6 | **Net positive solve gain** on Suites 4–6 driven by real `local_hits > 0` (0 leakage) | **NOT MET post-Wave-3** — `local_hits = 0`, **`0` net delta** (`1,865` vs `1,865` proved; `1,867` vs `1,867` total solved incl. `2` disproofs; `0` regressions, `hits = 6`, `local_attempts = 95`, `local_term_hits = 402` from `2,141` leak-free lemmas; Stage 8 hit `567_neq_P63` is now solved directly by Wave 3 in `823 ms`; superseded under Anti-Stagnation Rule). |
| **Anti-Stagnation Rule** | None | Any sub-direction with 0 L2 results or 0 solve gain across 2 consecutive stages is pruned or replaced by an engine upgrade | **MET** — Pruned/replaced reducible CMF/contraction search (`0` L2 in Stages 9–10 -> `+33` L2 in Stages 11–12) and single-step local rewrites (`-1` net in Stage 8 -> `+493` proved via Prover Core Waves 1–3). |

**Novelty levels**:
- **L1 (Candidate)**: Pure-Rust verified + web search found no exact match.
- **L2 (Confirmed Novel Candidate)**: Audited against full-text arXiv papers (closest 5–10 works) and OEIS with exact differences documented in `docs/`.

### Stage Overview

| Stage | Status | Track | Primary Deliverable |
|---|---|---|---|
| **Stage 0** | **Done** | Both | Remove graph theory, ODE, and number theory; verify workspace; rewrite `PLAN.md`. |
| **Stage 1** | **Done** | Track B | Pure-Rust series/PCF registry + 100% pure-Rust verification & literature audit of top V9 candidates. |
| **Stage 2** | **Done** | Track B | 4 new pure-Rust verifiers, Row 138 dual exclusions, & 4 Track B families (Helium + Astra audited). |
| **Stage 3** | **Done** | Track A | `sharp_param` L0 verifier, 7 sharp parametric theorems (Helium + Astra audited), & `LemmaBank::LocalIndex` ablation. |
| **Stage 4** | **Done** | Track B | Higher-order deformed 2D WZ series, symbolic-$j$ Fuss–Catalan, & 14 accelerated Bauer–Muir PCFs. |
| **Stage 5** | **Done** | Track A | 9 cyclic/symmetric sharp parametric theorems & 2-variable `LocalIndex` ablation on Suites 4–6. |
| **Stage 6** | **Done** | Track B | Pure-Rust verifier upgrades (2D boundary closure, `ExactBinomialSeriesLiftCert`, Depth-4 PCFs) & 161 `proved` certs. |
| **Stage 7** | **Done** | Track A | Multi-phase ($K \ge 3$) `sharp_param` verifier & 6 $K=3/K=4$ sharp theorems (8,110 L0 steps). |
| **Stage 8** | **Done** | 70% B / 30% A | L2 full-text/OEIS audit (`5` `L2-Confirmed` across `21` arXiv sources + `35` OEIS queries), Row 138 `proved` (`ShiftDeformedTwoIndexSumCert`, `known` via `2610.16844`), & `LocalIndex` upgrade (`local_hits = 1`, `-1` net on Suites 4–6; 0 false proofs). |
| **Stage 9** | **Done** | 70% B / 30% A | Pure-Rust `creative_telescoping` verifier (`19/19`), `pslq` LLL (`7/7`), `291` `HypergeomTransformCert` + `1,200` `TransformedSeriesCert` (`proved`), `81` `9C` + `36` `9D` PSLQ (`numeric`), `4` $K=3$ `sharp_stage9` theorems, & 5,000-item baseline (`3,520` proved, `1,103` `unknown`); `0` new L2 (cumulative `5`). |
| **Stage 10** | **Done** | 70% B / 30% A | Pure-Rust CMF/coboundary/irrationality verifiers (`480/480` mut. rejected), `80` families (`0` new L2, `67` `Known-Equivalent` + `13` `Known`), & Prover Core Wave 1 (`3,685` proved, `+165` vs Stage 9, `100%` replay). |
| **Stage 11** | **Done** | 30% B / 70% A | Prover Core Wave 2 (`3,858` proved, `77.16%`, `+173` vs Wave 1, `100%` replay) & `14` new corpus-qualified `L2-Confirmed` families (`11B-1..5`, `11C-1..9`, `204/204` mut. rejected; cumulative `19` L2). |
| **Stage 12** | **Done** | 70% B / 30% A | Prover Core Wave 3 (`4,013` proved, `80.26%`, `+155` vs Wave 2), kernel cap bump + parabolic `SeidelSternInverseSquare`, & `19` new `L2-Confirmed` families (`3` unqual. `12A-5,9,10` + `16` qual. `12B-1..9, 12C-1..7`; `330/330` mut.; cumulative `38` L2). |
| **Stage 13** | **Done** | Both | Fresh-binary 5,000-item final acceptance (`4,013` proved, `377` disproved, `0` false proofs, `4,390/4,390` offline replay), post-Wave-3 `LemmaBank` ablation (`2,141` lemmas, `local_hits = 0`, `0` delta), `CONSOLIDATED_L2_REGISTRY.md` (`38` L2), & `STAGE13_FINAL_ACCEPTANCE.md`. |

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

### Stage 8 — L2 Literature Baseline, Row 138 Proof & `LocalIndex` Upgrade (Done)
**Deliverables.**
- **L2 Full-Text arXiv + OEIS Audit ([STAGE8_L2_AUDIT.md](docs/STAGE8_L2_AUDIT.md))**: audited **21** full-text arXiv `.tex` sources (incl. Cohen `2607.06581` & `2409.06086`, Chen–Liu–Lu `2610.16844`, Au `2602.08721` & `2312.14051`, Pilehrood `1104.3659`, Xu `2512.18121`, Hou–Sun `2604.15172`, Sun `2307.03086`) and **35** live OEIS API queries:
  - **`5` independent `L2-Confirmed` Track B families** (`4` headline: `FC-MS`, `6A-2/6A-3`, `6C-1/4A`, `6C-2/4B-1`; `1` low-impact companion: `6C-3/4B-4`; noting uninspected non-arXiv print/journal refs Wang–Li–Xu 2022 for `FC-MS` and Li–Chu for `6A-2/6A-3`).
  - Conservatively downgraded `6B`, `6A-1`, `6A-4`, `4B (r=1)`, `4B-3`, `4C`, Row 138 (`[s^1]` & `[s^2..s^4]`), and Stage 8.2b Fam. #3/#4 to **`Known`** (`0` novelty credit); Track A families kept at **`L1-Only`**.
- **Row 138 `numeric` → `proved` & Generalized Mixed-Slope WZ ([deform_series.rs](crates/verify/src/deform_series.rs), [track_b_stage8.rs](crates/discover/src/bin/track_b_stage8.rs), [ROW_138_CAMPAIGN.md](docs/ROW_138_CAMPAIGN.md), [TRACK_B_STAGE8_DISCOVERIES.md](docs/TRACK_B_STAGE8_DISCOVERIES.md))**:
  - Added pure-Rust `ShiftDeformedTwoIndexSumCert` (`verify_shift_deformed_two_index_sum`, untruncated fixed-disc bounds + growing-disc Cauchy sector estimates for positive orders `1..=max_s`, `n_maj_start - n_start <= 8`, `19/19` `deform_series` tests).
  - Proved Row 138 at `max_s = 4` (`8/8` mutations rejected; `[s^1..s^4]` harmonic formulas `checked` on `0..=8` and `numeric`-checked to `44.9–45.6` digits; `v7:138` remains `numeric` in `TrackBRegistry::load_default()`); scanned `44,070` mixed-slope kernels (`3.31 s`), verifying `4` unique families (`32/32` mutations rejected).
- **`LemmaBank::LocalIndex` Upgrade & Suites 4–6 Ablation ([lemma_bank.rs](crates/prover/src/lemma_bank.rs), [local_lemma_export.rs](crates/discover/src/bin/local_lemma_export.rs), [lemma_bank_local.rs](crates/prover/tests/lemma_bank_local.rs), [TRACK_A_STAGE8_ABLATION.md](docs/TRACK_A_STAGE8_ABLATION.md))**:
  - Fixed 5 structural bottlenecks (`var_radicals` vs `const_radicals`, `homogenization`/`case_split` composition, `peel_nonneg_factors`, `GaugeSpec` synthesis, arity-3 + AC additive complement matching; `7/7` unit + `13/13` integration tests).
  - Exported `2,239` flat pure-L0 lemmas (`0` `benchmarks/` refs); equal-budget 3-way ablation (`--threads 32 --timeout 15`, `100%` offline replay, **0 false proofs**): Suite 4 `634 / 631 / 632`, Suite 5 `606 / 606 / 606`, Suite 6 `293 / 293 / 294` (`local_attempts = 195`, `local_term_hits = 724`, **`local_hits = 1`** solving `567_neq_P63`, net delta `-1` vs `+20` target — signaling that `BaselineStrategy` already handles single-step reductions and general core prover upgrades are needed).
- Audited by GPT 6.3 Astra strict read-only review (H1, H2, M1–M4, L1–L2 resolved).

### Stage 9 — Pure-Symbolic PSLQ/LLL, Creative Telescoping & Unknown Taxonomy (Done)
**Deliverables.**
- **Pure-Rust Creative Telescoping Verifier ([creative_telescoping.rs](crates/verify/src/creative_telescoping.rs), zero C deps, `19/19` tests)**:
  added order `1..=4` `FiniteCreativeTelescopingCert`, `HypergeomTransformCert`, and `TransformedSeriesCert` with extended-triangle $0..U_{\text{ext}}(n)+1$ non-vanishing checks, exact canonical polynomial clearing, and paired geometric contraction bounds.
- **High-Precision Integral LLL/PSLQ & Track B Discovery ([pslq.rs](crates/discover/src/pslq.rs) `7/7` tests, [track_b_stage9.rs](crates/discover/src/bin/track_b_stage9.rs), [TRACK_B_STAGE9_DISCOVERIES.md](docs/TRACK_B_STAGE9_DISCOVERIES.md), `41.37 s`)**:
  - `9A` (`proved`): `291` non-trivial `HypergeomTransformCert`s (`103` `Sum == Sum`, `188` `Sum == ClosedTerm`; `order 1 = 192`, `order 2 = 99`).
  - `9B`: `1,200` `proved` `TransformedSeriesCert` series equalities + `20` `numeric` 640/768-bit PSLQ closed-form identifications.
  - `9C` & `9D` (`numeric`): `81` `9C` hits across `7` `(a, b, z)` kernels + `36` `9D` hits (`11` harmonic `9D-A` + `25` mixed-binomial `9D-B`, `19` high-weight) surviving finite 8-term `TrackBRegistry` fingerprint filtering; `22/22` negative mutations rejected.
- **Track A Non-Reducible $K = 3$ Theorems & 5,000-Item Unknown Taxonomy ([sharp_stage9.rs](crates/discover/src/bin/sharp_stage9.rs), [TRACK_A_STAGE9_DISCOVERIES.md](docs/TRACK_A_STAGE9_DISCOVERIES.md), [PROVER_UNKNOWN_TAXONOMY.md](docs/PROVER_UNKNOWN_TAXONOMY.md))**:
  - `4/4` `proved` $K = 3$ radical sharp theorems (`9T1`–`9T4`, `3,805` pure-L0 steps, `14/14` `disproved` boundary counterexamples, `24/24` mutations rejected; `9T2`/`9T4` pass Gate 3 on actual gaps, `9T1`/`9T3` surrogate diagnostic only).
  - Full 5,000-item pure-symbolic baseline (`--threads 32 --timeout 15`, `100%` offline replay, **0 false proofs**): **`3,520` proved (`70.40%`)**, `377` disproved (`7.54%`), **`3,897` solved (`77.94%`)**, **`1,103` unknown (`22.06%`)** (`674` 3-var, `611` rational, `292` radical, `548` symmetric, `237` cyclic).
- **L2 Audit & Astra Review ([STAGE9_L2_AUDIT.md](docs/STAGE9_L2_AUDIT.md))**:
  - `0` new `L2-Confirmed` families in Stage 9 (cumulative **`5`** inherited arXiv/OEIS-screened: `3` unqualified + `2` corpus-qualified; `8` `L1-Only` Track A/B families; terminating binomial CT & Beta-integral `9C` downgraded to `Known`).
  - Audited by GPT 6.3 Astra strict read-only review (H1–H3, M1–M5, L1–L2, and `U_ext(n)+1` pole regression test resolved).

### Stage 10 — CMF/Coboundary/Irrationality Verifiers & Prover Core Wave 1 (Done)
**Deliverables.**
- **Pure-Rust CMF, Coboundary & Irrationality Verifiers ([cmf_pcf.rs](crates/verify/src/pcf/cmf_pcf.rs), [irrationality.rs](crates/verify/src/pcf/irrationality.rs), [pcf.rs](crates/verify/src/pcf.rs), zero C deps, `34/34` `verify::pcf` tests)**:
  - Added `CmfTrajectoryPcfCert` (`verify_cmf_trajectory_pcf`, 2x2 & 3x3 block-triangular CMF lattice rays with exact coboundary equivalence and pole/Möbius guards), `CoboundaryParametricPcfCert` (`verify_coboundary_parametric_pcf`, non-Bauer-Muir 2x2 rational/polynomial gauge equivalence with unconditional prefix denominator checks), and `PcfIrrationalityCert` (`verify_pcf_irrationality`, separating all-`n` `PolyDivisibility` `Proved` with exact log-free `C_Q^q * C_err^p < 1` $\mu$ bounds from finite-depth `AperyLcmCleared` `Checked` without conflating `certified_mu_upper`).
- **Track B Stage 10 Discovery ([track_b_stage10.rs](crates/discover/src/bin/track_b_stage10.rs), [TRACK_B_STAGE10_DISCOVERIES.md](docs/TRACK_B_STAGE10_DISCOVERIES.md), `39.90 s`)**:
  - `80` verified families (`67` `proved`, `13` `checked`; `480/480` negative mutations rejected, `0` accepted): `31` CMF trajectory rays (`10A`), `9` non-Bauer-Muir coboundary accelerators (`10B`), and `40` irrationality-measure families (`10C`: `27` `proved` + `13` `checked`).
- **Prover Core Upgrade Wave 1 ([PROVER_STAGE10_WAVE1.md](docs/PROVER_STAGE10_WAVE1.md), `4m 38s`)**:
  - Upgraded `crates/prover/` (factor-multiset LCM denominator clearing + Gram-basis degree gating in `sos/`, 4th-order Hermite–Padé + constant-radical centers in `rad_env.rs`, `constraint_homog.rs`, `bound_rel.rs` + `bound_rel/high_arity.rs`).
  - Full 5,000-item pure-symbolic benchmark (`--threads 32 --timeout 15`, **`4,062/4,062` (`100%`) offline replay**, **0 false proofs**): **`3,685` proved (`73.70%`, `+165` net over Stage 9)**, `377` disproved (`7.54%`), **`4,062` solved (`81.24%`)**, `938` unknown (`18.76%`).
- **L2 Audit & Astra Review ([STAGE10_L2_AUDIT.md](docs/STAGE10_L2_AUDIT.md))**:
  - Audited all `80` families against `9` full-text arXiv sources + live OEIS queries: `0` new `L2-Confirmed` (`67` `Known-Equivalent` + `13` `Known`, `5` cumulative inherited), identifying that reducible 2x2/3x3 trajectories, $k$-contractions, and classical Lambert/Gauss equivalence transforms are saturated in literature.
  - Audited by GPT 6.3 Astra strict read-only review (`0 High, 3 Medium, 4 Low`: M1–M3 and L1–L4 resolved and verified; `531` workspace release tests passing, `0` failed).

### Stage 11 — Prover Core Wave 2 & Irreducible Track B L2 Discovery (Done)
**Deliverables.**
- **Prover Core Upgrade Wave 2 ([PROVER_STAGE11_WAVE2.md](docs/PROVER_STAGE11_WAVE2.md))**:
  - Upgraded `crates/prover/` (`subst.rs`, `bound_rel.rs`, `bound_rel/high_arity.rs`, `rad_env.rs`, `sos/`, `sparse_sos.rs`, `constraint_homog.rs`, `search.rs`, `search/theories.rs`) with `prod = k^n` symmetry/Newton SOS routing, compact weighted `(3/2, 3)` radical Hölder, 1/2-radical squaring, Ravi triangle substitution, cube-root lifting, Artin multipliers, odd-exponent orthant `CaseSplit`, pure-L0 Aczél, Maclaurin (`n <= 6, k <= 4`), algebraic equality solver, and Suite 2 `bound`/`relation` Nelder–Mead + tightest-first routing.
  - Full 5,000-item pure-symbolic benchmark (`--threads 32 --timeout 15`, **`4,235/4,235` (`100%`) offline replay**, **0 false proofs**): **`3,858` proved (`77.16%`, `+173` net over Wave 1 / `+338` over Stage 9)**, `377` disproved (`7.54%`), **`4,235` solved (`84.70%`)**, `765` unknown (`15.30%`), `time_budget_exceeded` reduced `79 -> 13`.
- **Track B Stage 11 Irreducible Discovery ([track_b_stage11.rs](crates/discover/src/bin/track_b_stage11.rs), [TRACK_B_STAGE11_DISCOVERIES.md](docs/TRACK_B_STAGE11_DISCOVERIES.md), `95.35 s`)**:
  - **`14` `EvidenceLevel::Proved` headline independent families** (`5` Lane 11B asymmetric 2D deformed & shift-deformed WZ transcendental series over `R[s,t]/(s^5,t^4)` and `R[s]/(s^5)` orders `1..=4` + `9` Lane 11C higher-order `p in {6, 7}` & non-unit `C(P*n, Q*n)` L0 polynomial Beta-differential core families), plus `6` Lane 11A `Proved` degree-2 cleared `MatrixGauge` PCFs filtered out by the exact `Q(p)` `L_new == L_old` asymptotic rate gate.
  - Programmatic structural classical-reduction rejectors (`9/9` self-tests, `18` logged rejections, zero `f64` acceptance) and **`204/204` negative mutations rejected (`100%`, `0` accepted)**.
- **L2 Audit & Astra Review ([STAGE11_L2_AUDIT.md](docs/STAGE11_L2_AUDIT.md))**:
  - Audited against `17` full-text arXiv e-prints + `61` live OEIS JSON API queries: `14` new `L2-Confirmed` (corpus-qualified pending paywalled/unreachable Chu–Zhang 2014, Wang–Li–Xu 2022, Li–Chu 2025/2026), bringing cumulative `L2-Confirmed` to **`19`** (`3` unqualified + `16` corpus-qualified; `6` conservative collapsed method-families).
  - Audited by GPT 6.3 Astra strict read-only review (`NO_HIGH_OR_MEDIUM_FINDINGS` for Prover Core Wave 2; all `9` Track B / doc findings `H1–H2`, `M1–M4`, `L1–L3` resolved and verified; `544` workspace release tests passing, `0` failed, zero C deps in `verify`, zero `benchmarks/` leaks in `discover`).

### Stage 12 — Prover Core Wave 3 (`>= 4,000 / 5,000`) & Track B L2 Surge (`38` L2) (Done)
**Deliverables.**
- **Prover Core Upgrade Wave 3 ([PROVER_STAGE12_WAVE3.md](docs/PROVER_STAGE12_WAVE3.md))**:
  - Upgraded `crates/prover/src/` (`sos/multipoint.rs`, `sos/search.rs`, `rad_env.rs`, `subst.rs`, `constraint_homog.rs`, `bound_rel.rs`, `search/theories.rs`) with exact `Q[t]` GCD irrational-root facial reduction, linear Farkas cone positivity, rational-radicand & constant-radical squaring, cyclic per-term radical envelopes, geometric-mean ratio parametrization, `NonNegSquareDiff` (`k = 3`), product-one arity `<= 6`, term-level constraint homogenization, prime-base exponential equality solver, deg-36 univariate reduction, and boundary-limit `bound`/`relation` polish.
  - Full 5,000-item pure-symbolic benchmark (`--threads 32 --timeout 15`, **`4,390/4,390` (`100%`) offline replay**, **0 false proofs**, `19` timeouts): **`4,013` proved (`80.26%`, `+155` net over Wave 2 / `+493` over Stage 9)** (`3,680` `minimal_l0` + `13` `real_closed_field` + `320` `pcf`), `377` disproved (`7.54%`), **`4,390` solved (`87.80%`)**, `610` unknown (`12.20%`).
- **Trusted Kernel Cap Bump & Parabolic Convergence ([deform_series.rs](crates/verify/src/deform_series.rs), [parametric.rs](crates/verify/src/pcf/parametric.rs), [cmf_pcf.rs](crates/verify/src/pcf/cmf_pcf.rs), zero C deps)**:
  - Raised `MAX_POLY_TERMS` (`64 -> 160`), `MAX_NK_DEGREE` (`12 -> 18`), `MAX_GRID_DEGREE` (`32 -> 56`), and added pure-Rust `ParametricConvergenceCert::SeidelSternInverseSquare` with positive-tail `adj(U)` gauge preservation (`192/192` `verify` tests passing).
- **Track B Stage 12 Discovery ([track_b_stage12.rs](crates/discover/src/bin/track_b_stage12.rs), [TRACK_B_STAGE12_DISCOVERIES.md](docs/TRACK_B_STAGE12_DISCOVERIES.md), `107.40 s`)**:
  - `26` `EvidenceLevel::Proved` families (`10` Lane 12A + `9` Lane 12B + `7` Lane 12C), **`330/330` negative mutations rejected (`100%`, `0` accepted)**, `10/10` rejector self-tests.
- **L2 Audit & Astra Review ([STAGE12_L2_AUDIT.md](docs/STAGE12_L2_AUDIT.md))**:
  - Audited against `22` full-text arXiv e-prints + `113` live OEIS JSON API queries: **`3` new unqualified `L2-Confirmed`** (`12A-5`, `12A-9`, `12A-10`) + **`16` new corpus-qualified `L2-Confirmed`** (`12B-1..9`, `12C-1..7`) + **`7` downgraded to `Known`** (`12A-1..4` Cohen `CF 6.12.1`; `12A-6..8` Cohen `CF 6.10.42`).
  - **Cumulative `L2-Confirmed` (Stages 8–12)**: **`38`** (`6` unqualified + `32` corpus-qualified; `8` collapsed method-families).
  - Audited by GPT 6.3 Astra strict read-only review via local `codex` CLI (`0 High, 4 Medium, 2 Low`: `M1` kernel-profile split, `M2–M4` rejector/rate/report disclosures, `L1` Depth-2 message, `L2` test `panic!` removal resolved).

### Stage 13 — Final Acceptance Audit & Consolidated L2 Discovery Registry (Done)
**Deliverables.**
- **Fresh-binary 5,000-item final acceptance & 100% standalone offline replay ([STAGE13_FINAL_ACCEPTANCE.md](docs/STAGE13_FINAL_ACCEPTANCE.md))**:
  - Rebuilt `target/release/bench` cleanly (`2027-01-02 15:02:16 +0800`, postdating all `crates/verify/` and `crates/prover/` edits) and ran all 7 suites (`--threads 32 --timeout 15`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`) into `results/stage13_final/`: **`4,013 / 5,000` proved (`80.26%`, `+484` vs Stage 7 / `+493` vs Stage 9)** (`3,680` `minimal_l0` + `13` `real_closed_field` + `320` `pcf`), **`377` disproved (`7.54%`)** (`297` `exact_counterexample` + `80` `pcf`), `610` unknown (`12.20%`), **`0` false proofs**, `17` timeouts, and **`4,390 / 4,390` (`100.0%`) standalone offline replay**.
  - Verified zero C deps in `crates/verify/` (`cargo tree -p verify --offline`), zero `benchmarks/` references in `crates/discover/`, `cargo fmt --all -- --check`, and `cargo clippy --workspace --all-targets --offline -- -D warnings`.
- **Leak-free `local_lemma_export` batch & post-Wave-3 `LemmaBank` ablation ([local_lemma_export.rs](crates/discover/src/bin/local_lemma_export.rs))**:
  - Added Family 20 (`homog_quad_rad_tan`, `64` flat pure-L0 homogeneous rational-tangent & AM-GM radical lemmas across `16` small coprime `(a,b,c)` triples) and exported `2,141` independently verified lemmas (`results/stage13_final/local_lemmas.jsonl`, `100%` `LemmaBank::load_files` reload).
  - Equal-budget Suites 4–6 ablation (`--threads 32 --timeout 15`, `1,867 / 1,867` [`100%`] offline replay, **0 false proofs**): Suite 4 `746 / 746`, Suite 5 `746 / 746`, Suite 6 `373 / 373` (`hits = 6`, `local_attempts = 95`, `local_term_hits = 402` [`327` arity-2], **`local_hits = 0`**, net delta `0`, `0` regressions; Stage 8 hit `567_neq_P63` is now solved directly by Wave 3 in `823 ms`). Recorded honestly as not met post-Wave-3 and superseded under the Anti-Stagnation Rule.
- **Consolidated Master L2 Discovery Registry ([CONSOLIDATED_L2_REGISTRY.md](docs/CONSOLIDATED_L2_REGISTRY.md))**:
  - Indexed all **`38` `L2-Confirmed` independent families** across Stages 8–12 (`6` unqualified: `6C-1/4A`, `6C-2/4B-1`, `6C-3/4B-4`, `12A-5`, `12A-9`, `12A-10`; `32` corpus-qualified: `FC-MS`, `6A-2/6A-3`, `11B-1..5`, `11C-1..9`, `12B-1..9`, `12C-1..7`; `8` conservative collapsed method-families), plus Track A `L1-Only` sharp parametric theorems (`A1–A3`, `5B1`, `5C2`, `7C1`, `7C2`, `9T1–9T4`), Track B Stage 9 `numeric` leads, and all `Known` / `Known-Equivalent` downgrades (`0` credit).
