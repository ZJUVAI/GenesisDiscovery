# Prover-Side Suites 0–6 Pure-Symbolic Baseline and `Unknown` Failure-Mode Taxonomy

Report date: `2027-01-01`.
Scope: Full 5,000-item pure-symbolic baseline across Suites 0–6 (zero AI, zero external lemma bank) and exact failure-mode classification of all `1,103` `unknown` items.
Runtime settings: `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32`, `--threads 32`, `--timeout 15` (15 s per-problem cooperative budget).
Independent replay: `target/release/bench replay` and `target/release/bench pcf-replay` (100% pure-Rust `verify` L0 kernel, zero C dependencies).

Every evidence level in this report is strict and unmerged (`proved`, `disproved`, `unknown`).

---

## 1. Full 5,000-Item Pure-Symbolic Baseline (Suites 0–6)

Suites 0–3 were executed fresh in Stage 9.3 (`results/stage9/`). Suites 4–6 use the equal-budget Stage 8.3b Arm 1 baseline (`results/stage8/ablation/`, recorded in [TRACK_A_STAGE8_ABLATION.md](file:///data/user/GenesisDiscovery/docs/TRACK_A_STAGE8_ABLATION.md)).

| Suite | File | Total | Proved | Disproved | Solved (`Proved + Disproved`) | Unknown | False Proofs | Latency (P50 / P95) | Independent Replay |
|---|---|---:|---:|---:|---:|---:|---:|---|---|
| **Suite 0** | `benchmarks/suite0_soundness.jsonl` | 300 | 0 | 295 | 295 (98.3%) | 5 (1.7%) | 0 | 0 ms / 90 ms | 295/295 (100%) |
| **Suite 1** | `benchmarks/suite1_algebraic.jsonl` | 300 | 300 | 0 | 300 (100.0%) | 0 (0.0%) | 0 | 0 ms / 3 ms | 300/300 (100%) |
| **Suite 2** | `benchmarks/suite2_ineqmath.jsonl` | 1,850 | 1,367 | 0 | 1,367 (73.9%) | 483 (26.1%) | 0 | 134 ms / 11,230 ms | 1,367/1,367 (100%) |
| **Suite 3** | `benchmarks/suite3_constants.jsonl` | 400 | 320 | 80 | 400 (100.0%) | 0 (0.0%) | 0 | 5 ms / 190 ms | 400/400 (100%) |
| **Suite 4** | `benchmarks/suite4_olympiad.jsonl` | 800 | 634 | 2 | 636 (79.5%) | 164 (20.5%) | 0 | Stage 8.3b Arm 1 | 636/636 (100%) |
| **Suite 5** | `benchmarks/suite5_research.jsonl` | 800 | 606 | 0 | 606 (75.8%) | 194 (24.3%) | 0 | Stage 8.3b Arm 1 | 606/606 (100%) |
| **Suite 6** | `benchmarks/suite6_lips.jsonl` | 550 | 293 | 0 | 293 (53.3%) | 257 (46.7%) | 0 | Stage 8.3b Arm 1 | 293/293 (100%) |
| **Total** | **Suites 0–6** | **5,000** | **3,520** | **377** | **3,897 (77.94%)** | **1,103 (22.06%)** | **0** | — | **3,897/3,897 (100%)** |

**Key facts:**
- Soundness red line: **0 false proofs** across all 5,000 items.
- Independent offline replay: **3,897 / 3,897 (100%)** certificates verified by the trusted L0 kernel.
- Suites 1 and 3 are at **100.0%** solved (`0` unknowns).
- Suite 0 has `5` `unknown` items (all `div_zero_trap` / `origin_div_zero_trap` soundness traps where the prover correctly refuses to emit a false proof).
- All `1,098` remaining `unknown` items lie in the inequality suites: Suite 2 (`483`), Suite 6 (`257`), Suite 5 (`194`), and Suite 4 (`164`).

---

## 2. `Unknown` Failure-Mode Taxonomy (`N = 1,103`)

All `1,103` `unknown` items across Suites 0, 1, 2, 4, 5, and 6 were classified by suite, task, variable count, algebraic structure (radicals and rational denominators), constraints, symmetry, solver reason, and runtime bucket.

### 2.1 Breakdown by Suite and Task

| Suite | Unknown | Share of Unknowns | Task Breakdown |
|---|---:|---:|---|
| Suite 0 | 5 | 0.5% | `disprove`: 5 |
| Suite 1 | 0 | 0.0% | — |
| Suite 2 | 483 | 43.8% | `prove`: 304, `relation`: 91, `bound`: 88 |
| Suite 4 | 164 | 14.9% | `prove`: 164 |
| Suite 5 | 194 | 17.6% | `prove`: 194 |
| Suite 6 | 257 | 23.3% | `prove`: 257 |
| **Total** | **1,103** | **100.0%** | `prove`: 919 (83.3%), `relation`: 91 (8.3%), `bound`: 88 (8.0%), `disprove`: 5 (0.5%) |

### 2.2 Breakdown by Variable Count

| Variable Count | Total Unknown | Share | Suite 0 | Suite 2 | Suite 4 | Suite 5 | Suite 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `1` | 20 | 1.8% | 2 | 2 | 16 | 0 | 0 |
| `2` | 62 | 5.6% | 3 | 43 | 10 | 2 | 4 |
| `3` | 674 | 61.1% | 0 | 347 | 73 | 29 | 225 |
| `4` | 147 | 13.3% | 0 | 67 | 41 | 18 | 21 |
| `>= 5` | 200 | 18.1% | 0 | 24 | 24 | 145 | 7 |
| **Total** | **1,103** | **100.0%** | **5** | **483** | **164** | **194** | **257** |

- **3-variable problems** account for **61.1% (`674 / 1,103`)** of all unknowns (concentrated in Suite 2 and Suite 6).
- **`>= 5`-variable problems** account for **18.1% (`200 / 1,103`)**, concentrated heavily in Suite 5 (`145 / 194 = 74.7%` of Suite 5 unknowns).

### 2.3 Breakdown by Algebraic Structure (Radicals and Rational Denominators)

| Structure Class | Count | Share |
|---|---:|---:|
| `rational_only` (variable denominator, no radical) | 459 | 41.6% |
| `polynomial_only` (no variable denominator, no radical) | 352 | 31.9% |
| `radical+rational` (both `sqrt`/fractional power and variable denominator) | 152 | 13.8% |
| `radical_only` (`sqrt`/fractional power, no variable denominator) | 140 | 12.7% |
| **Totals** | **1,103** | **100.0%** |

- **Rational denominators present**: `611 / 1,103` (`55.4%`).
- **Radicals / fractional powers present**: `292 / 1,103` (`26.5%`).

### 2.4 Breakdown by Constraint Type

| Constraint Class | Count | Share |
|---|---:|---:|
| `orthant_or_unconstrained` (sign assumptions only or unconstrained) | 386 | 35.0% |
| `inequality_constraint` (non-sign inequality assumptions, e.g. $a + b \ge c$, $x \in [0, 1]$) | 241 | 21.8% |
| `eq_other` (nonlinear or mixed equality, e.g. $a b + b c + c a = k$, $a + b + c = a b c$) | 236 | 21.4% |
| `eq_product (abc = k)` | 101 | 9.2% |
| `eq_linear_sum (sum x = k)` | 74 | 6.7% |
| `eq_sum_squares (sum x^2 = k)` | 65 | 5.9% |
| **Total** | **1,103** | **100.0%** |

### 2.5 Breakdown by Symmetry

| Symmetry Class | Count | Share |
|---|---:|---:|
| `symmetric` | 548 | 49.7% |
| `asymmetric` | 298 | 27.0% |
| `cyclic` (cyclic but not full symmetric) | 237 | 21.5% |
| `univariate` (`1` variable) | 20 | 1.8% |
| **Total** | **1,103** | **100.0%** |

### 2.6 Breakdown by Solver Failure Reason and Timing

| Solver Reason | Count | Share |
|---|---:|---:|
| `non_sos_or_high_degree` | 565 | 51.2% |
| `radical_not_sos` | 269 | 24.4% |
| `relation_undetermined` | 87 | 7.9% |
| `bound_not_proved` | 77 | 7.0% |
| `time_budget_exceeded` | 63 | 5.7% |
| `equality_not_proved` | 25 | 2.3% |
| `bound_differs_from_label` | 11 | 1.0% |
| `relation_stricter_than_label` | 3 | 0.3% |
| `undefined_on_cell` | 2 | 0.2% |
| `proved_nonstrict_only` | 1 | 0.1% |
| **Total** | **1,103** | **100.0%** |

| Runtime Bucket | Count | Share | Diagnostic Hypothesis (Not Established Cause) |
|---|---:|---:|---|
| `immediate (< 0.5 s)` | 473 | 42.9% | Hypothesis: prover exhausts fast algebraic/SOS pipeline and exits early |
| `medium (0.5 s – 5 s)` | 368 | 33.4% | Hypothesis: SDP/SOS runs but fails degree cap or exact rational $LDL^T$ projection |
| `slow_non_timeout (5 s – 14.5 s)` | 168 | 15.2% | Hypothesis: heavy SOS/lift search finishes without certificate |
| `timeout (>= 14.5 s or time_budget_exceeded)` | 94 | 8.5% | `63` explicit `time_budget_exceeded` + `31` items with runtime `>= 14.5 s` and another solver reason; causal breakdown of why these hit or approach the 15 s budget is a diagnostic hypothesis, not an established root cause |
| **Total** | **1,103** | **100.0%** | |

---

## 3. Diagnostic Priorities for Prover Upgrades (Diagnostic Hypotheses)

*Note: The failure interpretations below—especially for the `94` timeout-bucket items (`63` explicit `time_budget_exceeded` + `31` other items with runtime `>= 14.5 s`)—are diagnostic hypotheses inferred from problem features and solver reason codes, not experimentally established root causes.*

1. **Immediate/Medium non-SOS & high-degree rational inequalities (`565` `non_sos_or_high_degree`, `459` `rational_only`)**: Clearing denominators on 3-variable symmetric/cyclic rational inequalities (`61.1%` 3-var, `55.4%` rational) blows up total degree past SOS caps. Term-wise tangent/secant/Cauchy-Schwarz/Hölder reductions before clearing denominators address the single largest bucket.
2. **Radical non-SOS (`269` `radical_not_sos`, `292` radical items)**: `sqrt` and fractional-power inequalities often fail direct `RadicalLift` + SOS because lifting all radicals simultaneously increases variable count and degree. Local term-wise radical bounds (e.g. `1/sqrt(Q)` and `sqrt(Q)` tangent/Hölder reductions) avoid full lift blowup.
3. **Suite 5 high-arity (`>= 5` variables, `145` items)**: General-`n` / `5+`-variable problems hit monomial/SDP dimension limits (`non_sos_or_high_degree` and `time_budget_exceeded`). Separable per-term / Karamata / Jensen / Cauchy-Schwarz decompositions scale linearly in `n`.
4. **Suite 2 `bound` and `relation` tasks (`179` combined unknowns)**: `bound_not_proved` (`77`) and `relation_undetermined` (`87`) largely inherit the same underlying `Prove` gap once a candidate constant or relation is proposed.
5. **Non-trivial equality & inequality constraints (`477` items across `inequality_constraint` + `eq_other`)**: Improved ideal reduction / substitution for `a*b + b*c + c*a = k` and `a + b + c = a*b*c` directly targets `236` `eq_other` unknowns.
