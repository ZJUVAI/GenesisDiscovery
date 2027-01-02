# Prover Core Upgrade Wave 3 (Step 12.1)

## 1. Summary

Wave 3 upgrades the untrusted prover strictly inside `crates/prover/`.
No changes were made to `crates/verify/`, `crates/proof/`, `crates/discover/`, or `benchmarks/`.
Every proof certificate replays independently against `crates/verify/`: `3,680` inequality proofs use the `minimal_l0` kernel profile, `13` proved items (`1` Suite 2, `7` Suite 4, `5` Suite 5) use the independently verified `real_closed_field` partition profile, and `320` proved + `80` disproved Suite 3 items use the `pcf` profile (plus `297` disproved items via exact rational/interval counterexamples).

Measured headline results across all 5,000 benchmark items (`Suites 0–6`, `--threads 32 --timeout 15`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`):

- **Proved**: **4,013 / 5,000** (80.26%) — **+155** net over Stage 11 Wave 2 (3,858), **+328** net over Stage 10 Wave 1 (3,685), and **+493** net over Stage 9 (3,520). Target (`>= 4,010`, `>= 80.20%`, `>= +152`) exceeded by `+3`.
- **Disproved**: **377 / 5,000** (295 Suite 0 + 80 Suite 3 + 2 Suite 4).
- **Unknown**: **610 / 5,000** (down from 765 in Wave 2, 938 in Wave 1, and 1,103 in Stage 9).
- **False Proofs**: **0** (red line = 0).
- **Independent Offline Replay**: **4,390 / 4,390** (100.0% across `bench replay` on Suites 0, 1, 2, 4, 5, 6 and `bench pcf-replay` on Suite 3).
- **Timeouts (`time_budget_exceeded`)**: **19** total across all 5,000 items (within target `<= 20`).

---

## 2. Per-Suite Comparison (Stage 9 vs Wave 1 vs Wave 2 vs Wave 3)

Evidence levels (`proved`, `disproved`, `unknown`) are reported separately.

| Suite | Total | Stage 9 Proved | Wave 1 Proved | Wave 2 Proved | Wave 3 Proved | Delta vs W2 | Delta vs S9 | Wave 3 Disproved | Wave 3 Unknown | Wave 3 False Proofs | Offline Replay | Wave 3 P50 / P95 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `suite0_soundness` | 300 | 0 | 0 | 0 | **0** | 0 | 0 | 295 | 5 | 0 | 295 / 295 | 0 / 0 |
| `suite1_algebraic` | 300 | 300 | 300 | 300 | **300** | 0 | 0 | 0 | 0 | 0 | 300 / 300 | 0 / 1 |
| `suite2_ineqmath` | 1,850 | 1,367 | 1,384 | 1,441 | **1,528** | **+87** | **+161** | 0 | 322 | 0 | 1,528 / 1,528 | 97 / 6,836 |
| `suite3_constants` | 400 | 320 | 320 | 320 | **320** | 0 | 0 | 80 | 0 | 0 | 400 / 400 | 4 / 191 |
| `suite4_olympiad` | 800 | 634 | 667 | 726 | **746** | **+20** | **+112** | 2 | 52 | 0 | 748 / 748 | 31 / 3,249 |
| `suite5_research` | 800 | 606 | 709 | 743 | **746** | **+3** | **+140** | 0 | 54 | 0 | 746 / 746 | 19 / 313 |
| `suite6_lips` | 550 | 293 | 305 | 328 | **373** | **+45** | **+80** | 0 | 177 | 0 | 373 / 373 | 279 / 8,375 |
| **Total** | **5,000** | **3,520** | **3,685** | **3,858** | **4,013** | **+155** | **+493** | **377** | **610** | **0** | **4,390 / 4,390** | — |

Suite 2 (`suite2_ineqmath`) breakdown by task in Wave 3 (vs Wave 2):

| Task | Total | Wave 2 Proved | Wave 3 Proved | Delta vs W2 | Wave 3 Disproved | Wave 3 Unknown |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Bound` | 280 | 203 | **217** | **+14** | 0 | 63 |
| `Prove` | 1,174 | 921 | **983** | **+62** | 0 | 191 |
| `Relation` | 396 | 317 | **328** | **+11** | 0 | 68 |

Attained bounds: `183` in Suite 2 and `5` in Suite 4 (`188` total).

---

## 3. Implemented Pure-L0 Upgrades (`crates/prover/src/`)

### 3.1 Exact `Q[t]` GCD Irrational-Root Facial Reduction, RREF Nullspace Facial Reduction & Higher-Degree SOS (`sos/`)
- Added exact univariate `Q[t]` polynomial arithmetic and `gcd(g(t), g'(t))` facial reduction (`sos/multipoint.rs`) along canonical 1D rational lines (boundary edges, symmetric rays, skew-symmetric lines, 2-variable slices, and linear equality lines), adding exact linear constraints `q(x(t)) == 0 (mod h(t))` (`deg h in 1..=4`) on each active Gram block.
- Added exact origin-zero `(0, ..., 0)` facial reduction (`sos/weighted.rs`) for non-homogeneous polynomials by dropping the constant monomial from positive-weight blocks, plus exact pair-symmetric rational root discovery for 3-variable `(linear, quadratic)` equality systems (`sos/multipoint.rs`).
- Added 2-stage numerical-to-exact RREF nullspace facial reduction (`jacobi_symmetric_eigh`, `float_rref`, `solve_weighted_sos_rref_nullspace_facial`, `refine_poly_bases_via_rref`, `solve_weighted_sos_with_poly_bases`) wired into `sos/weighted.rs`, `sos/facial.rs`, and `sos/multipoint.rs` with bounded `220 ms` sub-deadlines and size caps (`<= 200` for `<= 3` vars, `<= 130` otherwise).
- Extended `sos/search.rs` to allow unconstrained 3-variable polynomials up to degree 10 and 4-variable homogeneous polynomials up to degree 8 (using `prove_inequality_sos_no_homog` inside `CaseSplit` leaves), added `guard_all_denominators_nested` for nested fractions (also wired into `buffalo.rs` and `constraint_homog.rs`), and added `prove_orthant_dominated_pos_l0`.
- Added 2D simplex/box and 3-generator linear triple-product weights (`sos/basis.rs`) and raised exact linear repair caps (`MAX_COLS = 768`, `MAX_ROWS = 200`) in `sos/reconstruction.rs`.

### 3.2 Linear Farkas Positivity, Radical Squaring, Assumption-Sqrt Lifting & Radical Envelopes (`rad_env.rs`, `subst.rs`, `casesplit.rs`)
- Added linear Farkas cone positivity resolution in domain-obligation helpers so nonnegative linear combinations of linear assumptions certify denominator and radicand signs in pure L0.
- Removed the unit-denominator restriction in `prove_via_radical_squaring` (`DivPosFactor` on `d1_m * d2_m > 0`), added constant-radical conjugate support (`sqrt(2), sqrt(3), sqrt(5)`), added `NonNegSquareDiff` (`k = 3`) for single cube-root goals, and routed `CaseSplit` branches through `prove_inequality_sos_no_homog`.
- Added `prove_via_3sqrt_squaring`, `prove_via_2v2_sqrt_sum_diff`, `prove_via_constraint_factored_sqrt_cauchy` (with `CaseSplit` lifting), `prove_via_amgm_sqrt_linearize`, `strip_unit_mul`, and `match_pos_const_sqrt` division support (`c*sqrt(R)/d`) in `rad_env.rs`, plus `bound_side = q*sqrt(R)` and cyclic weights in `prove_via_sqrt_sum_cauchy_l0`.
- Added `prove_via_assumption_sqrt_lift` (`rad_env.rs`) to lift `sqrt(R)` appearing in assumptions via `RadicalLift`, supporting direct radical-square reduction (Fast Path 1), constant-radicand equality squaring + `NonNegSquareDiff` (Fast Path 1b), and bounded polynomial SOS replay (Fast Path 2).
- Extended `prove_via_sqrt_var_subst` (`subst.rs`) to rational monomials `sqrt(N/D)`, monomial factor extraction `sqrt(M * R)`, cleared rational equality assumptions, `CaseSplit` replay via `NonNegSquareDiff`, and `prove_via_drop_unused_constraints` fallback.
- Extended linear `abs()` splitting in `casesplit.rs` to depth 6.

### 3.3 Geometric-Mean Cyclic Ratio Parametrization, Product-One `n <= 6`, Möbius Parametrization & Polynomial Constraint Tactics (`subst.rs`, `constraint_homog.rs`)
- Added geometric-mean `(a_1 * ... * a_n)^(1/n)` cyclic ratio parametrization (`n in {2, 3, 4}`) with `RadicalEq` + `DivPosFactor` back-substitution (`subst.rs`).
- Extended `prove_via_prod_one_param` to arity `2..=6` and `prod(v_i) >= 1` via positive scaling `v_i = (1 + t) * a_i`, and added `prove_via_mobius_sum_one_param` for 3-variable Möbius sum-to-one constraints (`subst.rs`).
- Upgraded `prove_via_expr_eq_homog` (`constraint_homog.rs`) with rational term-level constant homogenization before denominator clearing.
- Upgraded `prove_via_separable_tangent_l0` to reuse `d_all_pos` directly whenever `c_den` divides `d_all` and to guard nested denominators.
- Added `prove_via_3factor_holder_l0`, `prove_via_4factor_holder_l0` (pair-squaring Cauchy-Schwarz for 4-factor products), `prove_via_deg3_cube_homog` (`NonNegSquareDiff k = 3`), `prove_via_even_power_sum_bound_l0`, `prove_via_linear_param_cauchy_l0` (with 4-step L0 proof of `x^2 > 0` from `x*S + c_0 = 0`), even-square elimination (`v^2 = R(other)`), and `prove_via_expr_eq_homog` routing in `prove_via_factor_product_l0` (`constraint_homog.rs`).

### 3.4 Algebraic Equality Prover & Suite 2 `bound` / `relation` Polish (`search/theories.rs`, `bound_rel.rs`)
- Prioritized `prove_algebraic_equality` whenever `problem.goal.op == RelOp::Eq`, added prime-vector factorization for positive integer exponential bases, added fast bailout for unsupported symbolic variable exponents, and raised 1/2-variable Euclidean reduction caps to degree 36 (`search/theories.rs`).
- Added 1-variable and 2-variable degenerate boundary limit seeds to `solve_bound` and routed strict `<`/`>` relation checks in `solve_relation` through Wave 3 tactics (`bound_rel.rs`).

---

## 4. Remaining Unknown Failure Taxonomy (Wave 3)

| Suite | `non_sos_or_high_degree` | `radical_not_sos` | `bound_not_proved` | `bound_differs_from_label` | `relation_undetermined` | `relation_stricter_than_label` | `equality_not_proved` | `proved_nonstrict_only` | `undefined_at_witness` | `time_budget_exceeded` | Total Unknown |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `suite0_soundness` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 | 5 |
| `suite1_algebraic` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `suite2_ineqmath` | 107 | 40 | 53 | 10 | 64 | 3 | 1 | 1 | 36 | 7 | 322 |
| `suite3_constants` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `suite4_olympiad` | 18 | 17 | 0 | 0 | 0 | 0 | 15 | 0 | 1 | 1 | 52 |
| `suite5_research` | 53 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 54 |
| `suite6_lips` | 64 | 103 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 177 |
| **Total** | **242** | **160** | **53** | **10** | **64** | **3** | **16** | **1** | **42** | **19** | **610** |

---

## 5. Verification Log

- `cargo fmt --all -- --check`: passed.
- `cargo clippy --workspace --all-targets --offline -- -D warnings`: passed (0 warnings).
- `cargo test --release --offline -p prover -- --test-threads=4`: passed (128 total tests: 63 library unit tests including all `stage12_wave3_*` and `test_wave3d_upgrades` tests, plus 65 integration tests across 9 test binaries; 0 failed, 0 ignored).
- Zero `.unwrap()` / `.expect()` introduced in `git diff crates/prover/`.
- Standalone offline replay passed 100.0% (`4,390 / 4,390`):
  - `bench replay results/stage12_wave3/suite0_soundness_solution.jsonl.gz`: 295 / 295 verified.
  - `bench replay results/stage12_wave3/suite1_algebraic_solution.jsonl.gz`: 300 / 300 verified.
  - `bench replay results/stage12_wave3/suite2_ineqmath_solution.jsonl.gz`: 1,528 / 1,528 verified.
  - `bench pcf-replay results/stage12_wave3/suite3_constants_solution.jsonl.gz`: 400 / 400 verified.
  - `bench replay results/stage12_wave3/suite4_olympiad_solution.jsonl.gz`: 748 / 748 verified.
  - `bench replay results/stage12_wave3/suite5_research_solution.jsonl.gz`: 746 / 746 verified.
  - `bench replay results/stage12_wave3/suite6_lips_solution.jsonl.gz`: 373 / 373 verified.
- Benchmark artifacts saved under `results/stage12_wave3/` (scoreboards, row logs, and independently replayed `.jsonl.gz` solution archives).
