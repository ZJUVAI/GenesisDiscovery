# Stage 10.3: Prover Core Upgrade Wave 1 Report

Report date: `2027-01-01`.
Scope: Pure-symbolic prover upgrades in `crates/prover/` (zero AI, zero external lemma bank, zero benchmark leakage in `crates/discover/`).
Trusted kernel status: `crates/verify/` L0 inequality verifier was not modified.
Runtime settings: `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32`, `--threads 32`, `--timeout 15` (15 s per-problem cooperative budget).
Independent replay: `target/release/bench replay` (Suites 0, 1, 2, 4, 5, 6) and `target/release/bench pcf-replay` (Suite 3).

Every evidence level in this report is strict and unmerged (`proved`, `disproved`, `unknown`).

---

## 1. Executive Summary

Stage 10.3 Wave 1 raised the pure-symbolic proved count across the full 5,000-item benchmark (Suites 0–6) from **`3,520`** to **`3,685`** (**`+165`** net proved, exceeding the `>= 3,680` / `>= +160` target).

- **Total proved**: `3,685 / 5,000` (`73.70%`), up `+165` from `3,520` (`70.40%`).
- **Total disproved**: `377 / 5,000` (`7.54%`), unchanged from Stage 9.
- **Total solved (`proved + disproved`)**: `4,062 / 5,000` (`81.24%`), up `+3.30` percentage points from `3,897` (`77.94%`).
- **Total unknown**: `938 / 5,000` (`18.76%`), down `-165` from `1,103` (`22.06%`).
- **False proofs (red line = 0)**: **`0`**.
- **Independent offline replay**: **`4,062 / 4,062` (`100.0%`)** verified by the pure-Rust `verify` L0 kernel.
- **End-to-end runtime (all 5,000 items + 100% replay)**: `4m 38s` at 32 threads.

---

## 2. Implemented Upgrades (`crates/prover/`)

### 2.1 Factor-Multiset LCM Denominator Clearing and Gram-Basis Degree Gating
Files: [reduction.rs](file:///data/user/GenesisDiscovery/crates/prover/src/sos/reduction.rs), [search.rs](file:///data/user/GenesisDiscovery/crates/prover/src/sos/search.rs), [weighted.rs](file:///data/user/GenesisDiscovery/crates/prover/src/sos/weighted.rs), [sparse_sos.rs](file:///data/user/GenesisDiscovery/crates/prover/src/sparse_sos.rs), [reduction.rs](file:///data/user/GenesisDiscovery/crates/prover/src/reduction.rs).

- Added `strip_lcm_excess_factor` to compute the factor-multiset least common multiple (LCM) across additive rational denominators before SOS solving. The routine splits syntactic denominators, monomial GCDs, and 2- and 3-variable linear factors, then links the stripped target back to the cleared polynomial via pure-L0 `MulPos` and `PolyIdentity`.
- Refined Putinar degree caps (`putinar_cap = 10` for `<= 2` variables, `6` for `>= 3` variables) and extended dynamic facial reduction in `weighted.rs` to 1–4 variables with additional trial weights (`1/3, 2/3, 1/4, 3/4`) and a bounded `linear_only` fallback.
- Added `prove_via_sparse_newton_sos` (Reznick half-exponent Newton polytope basis up to degree 18) and `prove_via_conic_product_lp` (conic linear program over assumption products up to 16 variables).
- Extended `prove_via_symmetry_sos` in `sparse_sos.rs` with LCM denominator stripping (`lower_poly_target_lcm`), odd homogeneous degrees, triple-product weights, higher homogeneous degree caps (`12` for `<= 3` variables, `10` for 4 variables), and a 1,500 ms sub-deadline with `sos_deg <= 6` gating for equality constraints to prevent timeout regressions.

### 2.2 4th-Order Hermite–Padé Radical Envelopes and Constant-Radical Centers
File: [rad_env.rs](file:///data/user/GenesisDiscovery/crates/prover/src/rad_env.rs).

- Added 4th-order Hermite–Padé envelopes (`Order4`) alongside rational envelopes, certified via L0 `RadicalLift` and exact polynomial identities.
- Added constant-radical centers (`sqrt(2)`, `sqrt(3)`, `sqrt(5)`, and exact-square constants) and constraint-consistent symmetric centers (`detect_sym_center`).
- Added inhomogeneous linear Taylor envelopes, mixed `sqrt + plain` sums, and nonnegative polynomial numerators with bounded `prove_domain_obligation` escalation.

### 2.3 Constraint Homogenization and Even-Power Unit-Sphere Replay
Files: [constraint_homog.rs](file:///data/user/GenesisDiscovery/crates/prover/src/constraint_homog.rs), [subst.rs](file:///data/user/GenesisDiscovery/crates/prover/src/subst.rs).

- Broadened `prove_via_ineq_homog` to cover all four monotone directions, non-constant homogeneous sides, and homogeneous-pair inequality constraints.
- Added `prove_via_expr_eq_homog` for expression-level homogenization under nonlinear equalities such as `a*b + b*c + c*a = 1` with 3-variable denominator factoring, plus `prove_via_linear_eq_elim` for 2- and 3-variable linear equality elimination.
- Generalized `subst::prove_via_even_power_subst` to divide each variable's exponents by its exact even GCD `2*k` (`SquareNonNeg(v^k)`). When `k >= 2` and the reduced problem requires a positive sum multiplier, the solver proves `(sum __ev_i) * f >= 0` without homogenization, proves `sum v_i^(2*k) > 0` inductively via Cauchy–Schwarz from the unit sphere `sum v_i^2 = 1`, and cancels via pure-L0 `DivPosFactor`.

### 2.4 Bound, Relation, and High-Arity Algebraic Reductions
Files: [bound_rel.rs](file:///data/user/GenesisDiscovery/crates/prover/src/bound_rel.rs), [high_arity.rs](file:///data/user/GenesisDiscovery/crates/prover/src/bound_rel/high_arity.rs), [theories.rs](file:///data/user/GenesisDiscovery/crates/prover/src/search/theories.rs).

- Upgraded `bound_rel.rs` with algebraic polynomial manifold detection (general boxes `[L_i, U_i]`, `sum = K`, `sq = K`, `prod = K`, `e2 = K`), box corner and face search seeds, `r0 + r1*sqrt(d)` algebraic constant snapping (ordered after cube-root snapping), orientation-guided `solve_relation` probing, and pure-L0 `prove_via_box_affine_reduction`.
- Added high-arity pure-L0 reductions in `bound_rel/high_arity.rs`:
  - `prove_via_radon_titu_l0` (Radon/Titu for `p in 2..=6` and Milne).
  - `prove_via_holder_power_l0` (Hölder for `p in 2..=4` and cyclic power AM-GM).
  - `prove_via_minkowski_cauchy_l0` (Minkowski L2 and radical Cauchy–Schwarz).
  - `prove_via_box_separable_l0` (Kantorovich, Pólya–Szegő with exact constant-denominator clearing, and Grüss).
  - `prove_via_schur_even_l0` (general Schur's inequality for `r in 1..=20` on nonnegative variables and even `r in 2..=20` on unconstrained reals via depth-3/4 WLOG `CaseSplitCert`).

---

## 3. Full 5,000-Item Benchmark Breakdown (Suites 0–6)

Comparison against the Stage 9 pure-symbolic baseline recorded in [PROVER_UNKNOWN_TAXONOMY.md](file:///data/user/GenesisDiscovery/docs/PROVER_UNKNOWN_TAXONOMY.md):

| Suite | File | Total | Stage 9 Proved | Wave 1 Proved | Net Proved Delta | Wave 1 Disproved | Wave 1 Unknown | False Proofs | Latency (P50 / P95) | Independent Replay |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| **Suite 0** | `benchmarks/suite0_soundness.jsonl` | 300 | 0 | **0** | `0` | 295 | 5 | 0 | 0 ms / 0 ms | 295/295 (100%) |
| **Suite 1** | `benchmarks/suite1_algebraic.jsonl` | 300 | 300 | **300** | `0` | 0 | 0 | 0 | 0 ms / 1 ms | 300/300 (100%) |
| **Suite 2** | `benchmarks/suite2_ineqmath.jsonl` | 1,850 | 1,367 | **1,384** | **`+17`** | 0 | 466 | 0 | 88 ms / 8,635 ms | 1,384/1,384 (100%) |
| **Suite 3** | `benchmarks/suite3_constants.jsonl` | 400 | 320 | **320** | `0` | 80 | 0 | 0 | 4 ms / 159 ms | 400/400 (100%) |
| **Suite 4** | `benchmarks/suite4_olympiad.jsonl` | 800 | 634 | **667** | **`+33`** | 2 | 131 | 0 | 23 ms / 10,010 ms | 669/669 (100%) |
| **Suite 5** | `benchmarks/suite5_research.jsonl` | 800 | 606 | **709** | **`+103`** | 0 | 91 | 0 | 16 ms / 254 ms | 709/709 (100%) |
| **Suite 6** | `benchmarks/suite6_lips.jsonl` | 550 | 293 | **305** | **`+12`** | 0 | 245 | 0 | 339 ms / 12,305 ms | 305/305 (100%) |
| **Total** | **Suites 0–6** | **5,000** | **3,520** | **3,685** | **`+165`** | **377** | **938** | **0** | — | **4,062/4,062 (100%)** |

Notable Suite 2 latency improvement: P50 dropped from `134 ms` to `88 ms`, and P95 dropped from `11,230 ms` to `8,635 ms`.
Notable Suite 5 family milestones: `polya_szego_1925` reached `24/24`, `schweitzer_1914_kantorovich_1948` reached `29/29`, `radon` reached `9/9`, `milne_1925` reached `6/6`, `minkowski_1896` reached `4/4`, `reznick_2000` reached `14/17`, and Suite 5 P95 latency is `254 ms`.

---

## 4. Remaining `Unknown` Taxonomy Shifts (`1,103` -> `938`, `-165`)

### 4.1 Shift by Solver Failure Reason

| Solver Reason | Stage 9 | Wave 1 | Delta | Share of Wave 1 Unknowns |
|---|---:|---:|---:|---:|
| `non_sos_or_high_degree` | 565 | **444** | **`-121`** | 47.3% |
| `radical_not_sos` | 269 | **215** | **`-54`** | 22.9% |
| `relation_undetermined` | 87 | **81** | **`-6`** | 8.6% |
| `time_budget_exceeded` | 63 | **79** | `+16` | 8.4% |
| `bound_not_proved` | 77 | **77** | `0` | 8.2% |
| `equality_not_proved` | 25 | **25** | `0` | 2.7% |
| `bound_differs_from_label` | 11 | **11** | `0` | 1.2% |
| `relation_stricter_than_label` | 3 | **3** | `0` | 0.3% |
| `undefined_on_cell` | 2 | **2** | `0` | 0.2% |
| `proved_nonstrict_only` | 1 | **1** | `0` | 0.1% |
| **Total** | **1,103** | **938** | **`-165`** | **100.0%** |

### 4.2 Shift by Variable Count

| Variable Count | Stage 9 | Wave 1 | Delta | Wave 1 Per-Suite Split (S0 / S2 / S4 / S5 / S6) |
|---|---:|---:|---:|---|
| `1` | 20 | **20** | `0` | 2 / 2 / 16 / 0 / 0 |
| `2` | 62 | **60** | `-2` | 3 / 41 / 10 / 2 / 4 |
| `3` | 674 | **629** | **`-45`** | 0 / 334 / 60 / 21 / 214 |
| `4` | 147 | **140** | `-7` | 0 / 65 / 39 / 16 / 20 |
| `>= 5` | 200 | **89** | **`-111`** | 0 / 24 / 6 / 52 / 7 |
| **Total** | **1,103** | **938** | **`-165`** | **5 / 466 / 131 / 91 / 245** |

### 4.3 Shift by Algebraic Structure

| Structure Class | Stage 9 | Wave 1 | Delta |
|---|---:|---:|---:|
| `rational_only` | 459 | **426** | `-33` |
| `polynomial_only` | 352 | **267** | **`-85`** |
| `radical+rational` | 152 | **152** | `0` |
| `radical_only` | 140 | **93** | **`-47`** |
| **Total** | **1,103** | **938** | **`-165`** |

### 4.4 Remaining Priorities for Wave 2
1. **3-variable rational and radical+rational inequalities (`629` 3-var unknowns, `426` `rational_only`, `152` `radical+rational`)**: Concentrate on multi-term rational tangent/secant/Hölder splitting and local radical-rational bounds in Suites 2 and 6.
2. **Suite 2 `bound` and `relation` tasks (`173` remaining unknowns — `88` `bound` + `85` `relation`: `77` `bound_not_proved`, `81` `relation_undetermined`, `11` `bound_differs_from_label`, `3` `relation_stricter_than_label`, `1` `proved_nonstrict_only`)**: Improve candidate constant search for radical/irrational optima and connect `bound`/`relation` proof calls to upgraded Wave 1 tactics.
3. **Timeout budget hygiene (`79` `time_budget_exceeded`, up `+16` from `63`)**: Tighten per-tactic sub-deadlines on heavy SDP/homogenization passes in Suites 2, 4, and 6 so downstream algebraic tactics always receive budget.

---

## 5. Verification Commands and Artifacts

All checks passed offline with zero warnings and zero `.unwrap()`/`.expect()` calls in new prover code:

```bash
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --offline -- -D warnings
cargo test --release --offline -p prover
cargo build --release --offline -p bench
```

Benchmark and 100% independent replay outputs are stored under `results/stage10_wave1/`:
- Scoreboards: `results/stage10_wave1/suite{0..6}_*_scoreboard.json`
- Proof traces: `results/stage10_wave1/suite{0,1,2,4,5,6}_*_traces.jsonl`
- Replayed solution bundles: `results/stage10_wave1/sol/suite{0..6}_*_solution.jsonl.gz`
