# Prover Core Upgrade Wave 2 (Step 11.1)

## 1. Summary

Wave 2 upgrades the untrusted prover strictly inside `crates/prover/`.
No changes were made to `crates/verify/`, `crates/discover/`, or `benchmarks/`.
Every proof certificate replays independently against the minimal trusted L0 kernel in `crates/verify/`.

Measured headline results across all 5,000 benchmark items (`Suites 0–6`, `--threads 32 --timeout 15`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`):

- **Proved**: **3,858 / 5,000** (77.16%) — **+173** net over Stage 10 Wave 1 (3,685) and **+338** net over Stage 9 (3,520). Target (`>= 3,850`) exceeded by `+8`.
- **Disproved**: **377 / 5,000** (295 Suite 0 + 80 Suite 3 + 2 Suite 4).
- **Unknown**: **765 / 5,000** (down from 938 in Wave 1 and 1,103 in Stage 9).
- **False Proofs**: **0** (red line = 0).
- **Independent Offline Replay**: **4,235 / 4,235** (100.0% across `bench replay` on Suites 0, 1, 2, 4, 5, 6 and `bench pcf-replay` on Suite 3).
- **Timeouts (`time_budget_exceeded`)**: **13** total across all 5,000 items (down from 79 in Wave 1).

---

## 2. Per-Suite Comparison (Stage 9 vs Wave 1 vs Wave 2)

Evidence levels (`proved`, `disproved`, `unknown`) are reported separately.

| Suite | Total | Stage 9 Proved | Wave 1 Proved | Wave 2 Proved | Delta vs W1 | Delta vs S9 | Wave 2 Disproved | Wave 2 Unknown | Wave 2 False Proofs | Offline Replay | Wave 2 P50 / P95 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `suite0_soundness` | 300 | 0 | 0 | **0** | 0 | 0 | 295 | 5 | 0 | 295 / 295 | 0 / 0 |
| `suite1_algebraic` | 300 | 300 | 300 | **300** | 0 | 0 | 0 | 0 | 0 | 300 / 300 | 0 / 1 |
| `suite2_ineqmath` | 1,850 | 1,367 | 1,384 | **1,441** | **+57** | **+74** | 0 | 409 | 0 | 1,441 / 1,441 | 83 / 6,439 |
| `suite3_constants` | 400 | 320 | 320 | **320** | 0 | 0 | 80 | 0 | 0 | 400 / 400 | 3 / 147 |
| `suite4_olympiad` | 800 | 634 | 667 | **726** | **+59** | **+92** | 2 | 72 | 0 | 728 / 728 | 24 / 3,615 |
| `suite5_research` | 800 | 606 | 709 | **743** | **+34** | **+137** | 0 | 57 | 0 | 743 / 743 | 16 / 250 |
| `suite6_lips` | 550 | 293 | 305 | **328** | **+23** | **+35** | 0 | 222 | 0 | 328 / 328 | 403 / 9,240 |
| **Total** | **5,000** | **3,520** | **3,685** | **3,858** | **+173** | **+338** | **377** | **765** | **0** | **4,235 / 4,235** | — |

Suite 2 (`suite2_ineqmath`) breakdown by task in Wave 2:

| Task | Total | Proved | Disproved | Unknown |
| --- | ---: | ---: | ---: | ---: |
| `Bound` | 280 | 203 | 0 | 77 |
| `Prove` | 1,174 | 921 | 0 | 253 |
| `Relation` | 396 | 317 | 0 | 79 |

---

## 3. Implemented Pure-L0 Upgrades (`crates/prover/src/`)

### 3.1 Product-One / Constant-Product Symmetry & Newton SOS Routing (`subst.rs`)
- Generalized `prove_via_prod_one_param` from `prod(v_i) = 1` to any `u64`-bounded positive rational perfect `n`-th power `prod(v_i) = k^n` (`exact_rat_nth_root`, e.g. `abc = 8`, `abc = 1/8`, `abc = 27`, `abcd = 16`) with exact `builder.prove_pos` remapping of `back_sub` variables.
- Routed `poly_reduced_prob` and `reduced_prob` in `prove_via_prod_one_param` and `prove_via_prod_one_recip` through `crate::sos::prove_via_sparse_newton_sos` and `crate::sparse_sos::prove_via_symmetry_sos` (`C_n`/`S_n` symmetry SOS up to degree 10 for 4 variables and degree 12 for 3 variables), plus common positive LCM denominator stripping.
- Added `prove_via_shifted_lower_bound` (`v_i >= c_i` / `v_i > c_i` substitution `v_i = c_i + u_i`) and `prove_via_odd_power_subst` (`v_i^g` odd GCD reduction with inductive positive unit-sphere scaling), and prioritized non-homogenized Buffalo Way / SOS in `prove_via_even_power_subst`.

### 3.2 Weighted Radical-Fraction `(3/2, 3)` Hölder, Radical Squaring, Ravi, Cube-Root Lifting (`bound_rel/high_arity.rs`, `rad_env.rs`, `subst.rs`)
- **Weighted `(3/2, 3)` Radical Hölder** (`prove_via_weighted_radical_holder_l0`, ordered early ahead of SDP tactics): proves `sum f_i / sqrt(g_i) >= C` (rational `C > 0`, `c0/sqrt(d)`, `c0*sqrt(d)`, or `sqrt(P/Q)`) and zero-denominator `sum sqrt(p_i/q_i) >= C` (`prove_via_weighted_sqrt_quot_holder_l0`) using `RadicalLift` (`r_i = sqrt(g_i)`) and the compact un-inflated identity `(N_L * P) * (N_L^2 * M - S^3 * P^2) >= 0` with `P = prod r_j` and `N_L = sum f_i * prod_{j!=i} r_j`. Discharges `C_den * S^3 >= C_num * M` via Buffalo Way, Sparse Newton SOS, Symmetry SOS, or SOS.
- **Pure-L0 Radical Squaring Elimination** (`rad_env::prove_via_radical_squaring`): handles 1- and 2-radical `B - A >= 0` goals by certifying `B >= 0` and `B^2 - A^2 >= 0` (including nested squaring for remaining `sqrt(R1*R2)`) and linking back via `CaseSplit` on `A` and `DivPosFactor` on `B + A`.
- **Ravi Triangle Substitution** (`subst::prove_via_ravi_triangle_subst`): detects 3-variable triangle assumptions (`b+c-a, c+a-b, a+b-c > 0` or `>= 0`), substitutes `a = (y+z)/2, b = (z+x)/2, c = (x+y)/2`, solves the positive-orthant problem (including radicals), and back-substitutes in pure L0.
- **Cube-Root Variable Lifting** (`subst::prove_via_cuberoot_subst`): lifts positive variables with `v_i^(1/3)` or `(a*b*c)^(1/3)` via `v_i = u_i^3` (`RadicalLift` degree 3).

### 3.3 Unconstrained Artin Multipliers, Odd-Variable Orthant Split, Aczél, Newton Polytope & Exact Young/Maclaurin Families (`sos/`, `sparse_sos.rs`, `subst.rs`, `bound_rel/high_arity.rs`, `constraint_homog.rs`)
- **Artin SOS Multipliers** (`sos/search.rs`): multiplies unconstrained homogeneous `f >= 0` (`n <= 4`) by `(sum x_i^2)^k` (`k in {1, 2}`) with `Homogenize`/`CaseSplit` cancellation, and inhomogeneous `f >= 0` by `(1 + sum x_i^2)^k` with `DivPosFactor` cancellation.
- **Odd-Exponent Orthant `CaseSplit`** (`subst::prove_via_odd_orthant_split`): halves even-only variables and builds a pure-L0 `CaseSplit` tree (`<= 8` leaves) for `1..=3` odd-exponent variables.
- **Pure-L0 Aczél Inequality** (`bound_rel::prove_via_aczel_l0`): certifies `(a0*b0 - sum a_i*b_i)^2 >= (a0^2 - sum a_i^2)*(b0^2 - sum b_i^2)` via the exact identity `A*[(a0*b0 - S)^2 - (a0^2 - A)*(b0^2 - B)] = (a0*S - A*b0)^2 + (a0^2 - A)*sum_{i<j}(a_i*b_j - a_j*b_i)^2` with `CaseSplit` on `A`.
- **Exact Reznick Newton-Polytope Pruning & Facial Reduction** (`sos/basis.rs`, `sos/weighted.rs`, `sos/multipoint.rs`, `sos/search.rs`): prunes monomial positive-orthant SOS weights via exact 2D convex hulls and symmetry-invariant supporting hyperplanes; extends multi-point facial reduction to pair-equal interior rays, asymmetric boundary rays, and origin/integer lattice points; adds `prove_orthant_domain_pos_l0` and deg-2 odd-parity squaring homogenization (`constraint_homog::prove_via_deg2_odd_square_homog`).
- **Exact Young / Popoviciu / Stengle / Maclaurin L0 Certificates** (`bound_rel::prove_via_young_power_popoviciu_stengle_l0`): pure-L0 certificates for Power Mean (`p*q <= 24`), Popoviciu hyperbolic Hölder (`p in {3, 4}`), Stengle 1974 forms (`deg <= 22`), and Maclaurin `E_k^(k+1) >= E_{k+1}^k` (`n <= 6, k <= 4`, via Rosset's exact Newton induction and zero-division `CaseSplit` with `RadicalLift` `t_j = E_j^(1/j)`).

### 3.4 Algebraic Equality Prover Upgrade (`search/theories.rs`)
- Added `prove_algebraic_equality` for `RelOp::Eq`: constant-base exponential exponent extraction, iterative fractional-power lifting (including nested roots and constant-binding positivity), full denominator clearing with nonzero domain guards, bounded ideal-membership search (`deg <= 8`) plus fast exact polynomial division up to degree 30, and `DivPosFactor` cancellation, always checked via `problem.check_proof`.

### 3.5 Suite 2 `bound` / `relation` Optimizer & Routing (`bound_rel.rs`)
- Added multi-start constrained coordinate descent and Nelder-Mead simplex polish in `f64` (search only) before exact `snap_constant` (wider `r0 + r1*sqrt(d)` and `c^(1/3)` recognition, gating coarse rational snaps behind exact algebraic hits).
- Updated `solve_bound` to pre-filter candidates with `find_counterexample` and sort tightest-first before proving; updated `solve_relation` to skip directions only on exact counterexamples rather than `f64` tolerances.
- Extended `prove_via_box_affine_reduction` to track strictness on open boxes (`RelOp::Gt` / `RelOp::Lt`).

### 3.6 Timeout Budget Hygiene (`search.rs`, `search/theories.rs`, `sos/search.rs`, `rad_env.rs`, `subst.rs`, `bound_rel/high_arity.rs`)
- Ordered fast algebraic Wave 2 tactics ahead of heavy SDP and homogenization passes.
- Capped individual heavy SDP and radical-envelope passes at `<= 1,200 ms` via `DeadlineGuard::enter_duration`, with cooperative `deadline_exceeded()` checks inside loops.

---

## 4. Remaining Unknown Failure Taxonomy (Wave 2)

| Suite | `non_sos_or_high_degree` | `radical_not_sos` | `bound_not_proved` | `bound_differs_from_label` | `relation_undetermined` | `relation_stricter_than_label` | `equality_not_proved` | `proved_nonstrict_only` | `undefined_on_cell` | `time_budget_exceeded` | Total Unknown |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `suite0_soundness` | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 2 | 0 | 5 |
| `suite1_algebraic` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `suite2_ineqmath` | 184 | 64 | 67 | 10 | 75 | 3 | 1 | 1 | 0 | 4 | 409 |
| `suite3_constants` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `suite4_olympiad` | 36 | 18 | 0 | 0 | 0 | 0 | 17 | 0 | 0 | 1 | 72 |
| `suite5_research` | 56 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 57 |
| `suite6_lips` | 101 | 114 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 222 |
| **Total** | **378** | **196** | **67** | **10** | **75** | **3** | **20** | **1** | **2** | **13** | **765** |

---

## 5. Verification Log

- `cargo fmt --all -- --check`: passed.
- `cargo clippy --workspace --all-targets --offline -- -D warnings`: passed (0 warnings).
- `cargo test --release --offline -p prover -- --test-threads=4`: passed (all 57 library unit tests, including 9 `stage11_wave2_*` tests, plus all integration test binaries).
- Zero `.unwrap()` / `.expect()` introduced in `git diff crates/prover/`.
- Benchmark artifacts saved under `results/stage11_wave2/` (scoreboards, traces, and independently replayed `.jsonl.gz` solution archives).
