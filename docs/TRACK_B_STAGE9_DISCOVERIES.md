# Track B Stage 9.2 Discoveries: High-Precision LLL/PSLQ Engine and Creative-Telescoping Hypergeometric Series Discovery

Date: `2027-01-01`
PSLQ / LLL module: [`crates/discover/src/pslq.rs`](../crates/discover/src/pslq.rs) (pure Rust, zero C dependencies)
Discovery binary: [`crates/discover/src/bin/track_b_stage9.rs`](../crates/discover/src/bin/track_b_stage9.rs) (pure Rust, zero `.unwrap()`/`.expect()` in non-test code, zero `benchmarks` references)
Trusted verifiers: `verify::creative_telescoping::{verify_creative_telescoping, verify_hypergeom_transform, verify_transformed_series}` and `verify::deform_series::{verify_shift_deformed_two_index_sum, verify_two_index_deformed_sum}` (100% pure Rust, zero C dependencies)

Commands (executed with `<= 32` worker threads):
- Unit tests: `export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32 && cargo test --release --offline --lib -p discover pslq` (`7 passed; 0 failed` in `2.36s`)
- Discovery run: `export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32 && cargo run --release --offline -p discover --bin track_b_stage9`
- Lint and format: `cargo fmt --all -- --check` and `cargo clippy --release --offline -p discover --lib --bin track_b_stage9 -- -D warnings` (both exited with code `0`, zero warnings)

Measured wall time (`32` threads, `--release --offline`): `41.365s` total (`setup 2.744s`, `9A 1.440s`, `9B 16.795s`, `9C 7.172s`, `9D 12.036s`, `mutations 1.176s`).

---

## 1. Pure-Rust High-Precision LLL/PSLQ Engine (`crates/discover/src/pslq.rs`)

### 1.1 Implementation Summary

- **Exact Integral LLL (`discover_integer_relation`, `discover_all_relations`)**:
  - Builds the `(m) x (m + 1)` integer lattice `[I_m | values_scaled]` at binary fixed-point precision `prec_bits = 640` (`~192.6` decimal digits) and confirmation precision `prec_bits + 128 = 768` (`~231.2` decimal digits).
  - Runs exact de Weger integral LLL reduction (`delta = 3/4`) using `BigInt` Gram determinants `d[k]` and exact integer divisions (zero floating-point loss, zero rational GCD overhead).
  - Extracts primitive integer relations (`gcd = 1`, positive first non-zero entry) verified against the unshifted input vector for `max_i |a_i| <= 2^max_coeff_bits` and `|sum a_i values_scaled[i]| <= 2^(prec_bits - min_snr_bits)`.
- **200-Digit Constant Basis (`StandardBasis200`)**:
  - Computes `14` basis constants with `64` extra internal guard bits before rounding to `prec_bits`:
    `1`, `ln(2)`, `pi`, `pi^2`, `ln(2)^2`, `G`, `L(2, chi_-3)`, `zeta(3)`, `pi^3`, `pi^2 * ln(2)`, `ln(2)^3`, `pi * G`, `pi^4`, `zeta(5)`.
  - Uses Machin's formula for `pi`, `2 * atanh(1/3)` for `ln(2)`, and shared Borwein Chebyshev acceleration (`(3 + 2*sqrt(2))^(-N)`) on alternating Hausdorff moment series for `G`, `L(2, chi_-3) = (2/3) * sum_{k>=0} (-1)^k (1/(3k+1)^2 + 1/(3k+2)^2)`, `zeta(3)`, and `zeta(5)`.
  - Exports exact `BigInt` binary splitting (`eval_hypergeom_binary_split`), Chebyshev alternating acceleration (`eval_alternating_chebyshev`), and guard-bit fixed-point series summation (`eval_rational_series_fixed`).

### 1.2 Unit Test Results (`7/7` Passed, `2.36s`)

| Test | Purpose | Status |
|---|---|---|
| `standard_basis_200_is_q_linearly_independent` | Empirical LLL basis-relation screen checking `0` low-height integer relations among all `14` basis constants (`max_coeff_bits = 24`, `min_snr_bits = 120`, `prec_bits = 640`; not an exhaustive proof of Q-linear independence). | Passed |
| `recover_bbp_pi_from_180_digit_partial_sum` | Recovers `x = pi` from 160-term BBP binary-split sum (`SNR >= 580` bits). | Passed |
| `recover_apery_zeta3_from_180_digit_partial_sum` | Recovers `x = (2/5)*zeta(3)` from 320-term Apéry sum (`SNR >= 580` bits). | Passed |
| `recover_catalan_g_identity_from_180_digit_partial_sum` | Recovers `x = 64*G` from 330-term Lupas hypergeometric sum (`SNR >= 580` bits). | Passed |
| `recover_li3_half_relation_from_180_digit_partial_sum` | Recovers `Li_3(1/2) = (7/8)*zeta(3) - (1/12)*pi^2*ln(2) + (1/6)*ln(2)^3` at `640` bits and confirms at `768` bits (`SNR >= 740` bits). | Passed |
| `reject_random_unrelated_numbers_zero_false_hits` | Tests `e` and `5` pseudo-random 640-bit targets (`max_coeff_bits = 20`, `min_snr_bits = 120`); verifies `0` false hits. | Passed |
| `cross_check_l2_chi_minus_3_and_zeta5_at_200_digits` | Verifies decimal prefixes (35–40 digits) of `L(2, chi_-3)`, `zeta(5)`, `G`, and `zeta(3)`. | Passed |

---

## 2. Campaign 9A: Finite-Sum Creative-Telescoping Transformations (`EvidenceLevel::Proved`)

### 2.1 Measured Counts (`1.378s`)

- Terminating hypergeometric summands scanned: **`2,379`** (asymmetric binomial products, half-/third-/quarter-integer Pochhammer products, balanced Pfaff-Saalschütz families, affine-denominator sums, double-slope `C(2n, k)` sums, and Sheppard `3F2(1)` pairs).
- Automated Zeilberger creative-telescoping certificates synthesized and independently verified by `verify_creative_telescoping`: **`384`**.
- Non-trivial `HypergeomTransformCert` identities independently verified by `verify_hypergeom_transform` (after filtering out term-identical and `k <-> U(n) - k` reversal pairs): **`291`** (`100%` `EvidenceLevel::Proved`):
  - `Sum == Sum`: **`103`** (`order 1`: `4`, `order 2`: `99`, `order 3`: `0`)
  - `Sum == ClosedTerm`: **`188`** (`order 1`: `188`)
  - Total by recurrence order: `order 1 = 192`, `order 2 = 99`, `order 3 = 0`.
  - Note on `order 3`: within the searched finite grid (`max_order = 3`, `MAX_EXTRA_FACTORS = 8`, `deg_c <= 4`), all verified `Sum == Sum` collision pairs collapsed to recurrence order `1` or `2`; synthesizing genuine order-3 `Sum == Sum` pairs (such as asymmetric non-balanced `3F2(1)` or Clausen-Whipple pairs with higher `deg_c` or larger shift offsets) remains open for a wider search box.

### 2.2 Selected Verified Transformations (`EvidenceLevel::Proved`)

| ID | Kind | Order | Verified Identity (`n >= 0`) | First 5 Terms `S(0..4)` |
|---|---|---:|---|---|
| `9A-001` | `Sum == Sum` | `2` | $(-1)^n \sum_{k=0}^n \binom{n}{k}\frac{(1/2)_k}{(2)_k}(-2)^k = \sum_{k=0}^n \binom{n}{k}\frac{(3/2)_k}{(2)_k}(-2)^k$ | `1, -1/2, 1/2, -3/8, 3/8` |
| `9A-006` | `Sum == Sum` | `2` | $(-1)^n \sum_{k=0}^n \binom{n}{k}\binom{2k}{k} 2^k = (-1)^n \sum_{k=0}^n \binom{n}{k}^2 4^k$ | `1, -5, 33, -245, 1921` |
| `9A-008` | `Sum == Sum` | `2` | $(-1)^n \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} = (-1)^n \sum_{k=0}^n \binom{n}{k}^2 2^k$ | `1, -3, 13, -63, 321` |
| `9A-016` | `Sum == Sum` | `2` | $(-1)^n \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}^2 (-1)^k = \sum_{k=0}^n \binom{n}{k}^2\binom{n+k}{k}$ (Apéry $\zeta(2)$ numbers) | `1, 3, 19, 147, 1251` |
| `9A-019` | `Sum == Sum` | `2` | $2^{-n}\sum_{k=0}^n \binom{n}{k}\frac{(1/2)_k}{(3/2)_k} = \sum_{k=0}^n \binom{n}{k}\frac{(1)_k}{(3/2)_k}(-1/2)^k$ | `1, 2/3, 7/15, 12/35, 83/315` |
| `9A-057` | `Sum == Sum` | `2` | $\sum_{k=0}^{2n} \binom{2n}{k}^2 2^k = \sum_{k=0}^{2n} \binom{2n}{k}\binom{2n+k}{k}$ | `1, 13, 321, 8989, 265729` |
| `9A-247` | `Sum == ClosedTerm` | `1` | $\sum_{k=0}^{2n} \binom{2n}{k}^3 (-1)^k = (-27)^n \frac{(1/3)_n (2/3)_n}{(1)_n^2} = (-1)^n\binom{3n}{n}\binom{2n}{n}$ | `1, -6, 90, -1680, 34650` |
| `9A-249` | `Sum == ClosedTerm` | `1` | $\sum_{k=0}^n \binom{n}{k}\frac{(-1)^k}{2k+1} = \frac{(1)_n}{(3/2)_n} = \frac{4^n}{(2n+1)\binom{2n}{n}}$ | `1, 2/3, 8/15, 16/35, 128/315` |
| `9A-290` | `Sum == ClosedTerm` | `1` | $\sum_{k=0}^n \binom{n}{k}^2 = 4^n \frac{(1/2)_n}{(1)_n} = \binom{2n}{n}$ | `1, 2, 6, 20, 70` |

---

## 3. Campaign 9B: Weighted Infinite-Series Transformations and PSLQ Identification

### 3.1 Strictly Separated Evidence Levels (`16.795s`)

- **`EvidenceLevel::Proved` (`TransformedSeriesCert`)**: **`1,200`** infinite-series equalities $\sum_{n \ge n_0} w(n) L(n) = \sum_{n \ge n_0} w(n) R(n)$ independently verified by `verify_transformed_series` with exact rational majorant contraction bounds $\rho < 1$.
- **Partial-sum numerical evaluation note**: `eval_transformed_series_fixed` computes fixed-point partial sums capped at `2,500` terms; slow-$\rho$ series (up to $\rho = 19/20$) are not certified to full 640-bit accuracy. Only series whose partial sums pass the PSLQ SNR gates (`SNR >= 160` at `640` bits and `SNR >= 600` at `768` bits) are reported as closed-form hits.
- **`EvidenceLevel::Numeric` (PSLQ Closed-Form Identifications)**: **`20`** non-constant closed-form evaluations confirmed at `640` and `768` bits against `StandardBasis200` (each paired with a `Proved` `TransformedSeriesCert` series equality).
- **Standalone Companion WZ Certificates (`9B-001`, `9B-002`)**: **`2`** companion WZ certificates are verified separately by `verify::deform_series`, while the `9B-001` and `9B-002` closed-form constant evaluations remain classified as **`EvidenceLevel::Numeric`** because formal summand-binding composition between `TransformedSeriesCert` and the WZ certificate is not yet verified end-to-end:
  1. **`9B-001`** (`9A-249` `TransformedSeriesCert` [`Proved`] + standalone Row-138 `ShiftDeformedTwoIndexSumCert`, `max_s = 4` [verified separately]; constant evaluation `(7/4)*zeta(3)` [`Numeric`]):
     $$\sum_{n=0}^{\infty} \frac{3n+2}{(n+1)(2n+1)^2 \binom{2n}{n}} \sum_{k=0}^n \binom{n}{k}\frac{(-1)^k}{2k+1} \;=\; \sum_{n=0}^{\infty} \frac{4^n (3n+2)}{(n+1)(2n+1)^3 \binom{2n}{n}^2} \;\stackrel{\text{Numeric}}{=}\; \frac{7}{4}\,\zeta(3)$$
     (PSLQ confirms `(7/4)*zeta(3)` with `SNR = 637 / 767` bits.)
  2. **`9B-002`** (`9A-290` `TransformedSeriesCert` [`Proved`] + standalone Koecher-Apéry `TwoIndexDeformedSumCert` [verified separately]; constant evaluation `(2/5)*zeta(3)` [`Numeric`]):
     $$\sum_{n=0}^{\infty} \frac{(-1)^n}{(n+1)^3 \binom{2n}{n}\binom{2n+2}{n+1}} \sum_{k=0}^n \binom{n}{k}^2 \;=\; \sum_{n=0}^{\infty} \frac{(-1)^n}{(n+1)^3 \binom{2n+2}{n+1}} \;\stackrel{\text{Numeric}}{=}\; \frac{2}{5}\,\zeta(3)$$
     (PSLQ confirms `(2/5)*zeta(3)` with `SNR = 639 / 767` bits.)

### 3.2 Selected Verified Series Transformations with Confirmed PSLQ Evaluations

| ID | Transform | Order | Weight `w(n)` | Verified `rho` | PSLQ Closed Form (`Numeric`) | SNR (`640 / 768` bits) | Evidence |
|---|---|---:|---|---|---|---|---|
| `9B-001` | `9A-249` | `1` | $\frac{3n+2}{(n+1)(2n+1)^2\binom{2n}{n}}$ | `1/2` | `(7/4)*zeta(3)` | `637 / 767` | Series eq `Proved`; value `Numeric` (standalone `ShiftDeformedTwoIndexSumCert` verified separately) |
| `9B-002` | `9A-290` | `1` | $\frac{(-1)^n}{(n+1)^3\binom{2n}{n}\binom{2n+2}{n+1}}$ | `1/2` | `(2/5)*zeta(3)` | `639 / 767` | Series eq `Proved`; value `Numeric` (standalone `TwoIndexDeformedSumCert` verified separately) |
| `9B-003` | `9A-019` (`Sum==Sum`) | `2` | $\frac{(1/2)^n}{n+1}$ | `3/4` | `(4/3)*G` | `640 / 767` | Series eq `Proved`; value `Numeric` |
| `9B-004` | `9A-106` | `1` | $\frac{1}{(n+1)^2\binom{2n}{n}}$ | `1/2` | `(4/5)*zeta(3)` | `638 / 766` | Series eq `Proved`; value `Numeric` |
| `9B-005` | `9A-108` | `1` | $\frac{(-1/4)^n}{2n+1}$ | `1/2` | `(1/3)*pi` | `639 / 768` | Series eq `Proved`; value `Numeric` |
| `9B-006` | `9A-111` | `1` | $\frac{(-1/4)^n}{n+1}$ | `1/2` | `(1/9)*pi^2` | `639 / 767` | Series eq `Proved`; value `Numeric` |
| `9B-008` | `9A-111` | `1` | $(1/8)^n$ | `1/2` | `(4/3)*ln(2)` | `640 / 767` | Series eq `Proved`; value `Numeric` |
| `9B-009` | `9A-111` | `1` | $\frac{(1/8)^n}{n+1}$ | `1/2` | `2*ln(2)^2` | `640 / 767` | Series eq `Proved`; value `Numeric` |
| `9B-010` | `9A-111` | `1` | $\frac{(1/8)^n}{(n+1)^2}$ | `1/2` | `zeta(3) - (2/3)*ln(2)^3` | `638 / 767` | Series eq `Proved`; value `Numeric` |
| `9B-013` | `9A-112` | `1` | $\frac{(1/8)^n}{(n+1)^2}$ | `1/2` | `48 - 72*ln(2) + 6*ln(2)^2` | `635 / 763` | Series eq `Proved`; value `Numeric` |

---

## 4. Campaign 9C: High-Precision PSLQ Scan on Hypergeometric Series Outside `TrackBRegistry` (`EvidenceLevel::Numeric`)

### 4.1 Registry Fingerprint Filtering and Search Counts (`7.172s`)

- Loaded `TrackBRegistry::load_default()` (`1,359` indexed series records; all `1,359` sequences including harmonic rows expanded into `7,947` normalized 8-term shifted sequence-fingerprint windows for `n_start in 1..=6`, invariant under non-zero scalar multiples and small index shifts — a finite-prefix fingerprint filter, not exact symbolic equivalence).
- Multi-parameter hypergeometric families scanned (`P(n) / (Q(n) C(2n,n)^a C(3n,n)^b) * z^n`, `deg(P) <= 3`, net rates `1/4, -1/4, 1/8, -1/8, 4/27, -4/27, 1/16, -1/16, 2/27`): **`378`** families (`1,512` 640-bit basis series evaluated via exact `BigInt` binary splitting).
- PSLQ hits excluded by the `TrackBRegistry` 8-term sequence fingerprint filter: **`49`**.
- Unique confirmed non-constant PSLQ hits outside the `TrackBRegistry` fingerprint filter (`max_coeff_bits <= 18`, `min_snr_bits >= 160` at `640` bits, independently confirmed at `768` bits with `SNR >= 650` bits, deduplicated by an internal 10-term normalized sequence fingerprint): **`81`** (strictly `EvidenceLevel::Numeric`).
- **Proof and novelty disclosure (facts only)**:
  - All `81` hits in Campaign 9C carry `EvidenceLevel::Numeric` (`numeric (proof_search_not_attempted)`; WZ proof search was not run on `9C` hits in Stage 9).
  - No claim of mathematical novelty is made without a full literature check. Several hits within the same `(a, b, z)` kernel differ by rational Gosper telescopes (for example `9C-002` and `9C-022` yield `2*G` and `-1 + 2*G` on the same `(-8)^n / C(2n,n)^3` kernel).

### 4.2 Selected High-SNR Confirmed Hits (`EvidenceLevel::Numeric`, Confirmed at `768` Bits)

| ID | Net Rate | `deg(P)` | Series (`n >= 1`) | PSLQ Closed Form (`Numeric`) | SNR (`640 / 768` bits) |
|---|---|---:|---|---|---:|
| `9C-002` | `-1/8` | `2` | $\sum_{n \ge 1} \frac{(-8)^n (-3n^2 - 2n + 1)}{n^3 (n+1) \binom{2n}{n}^3}$ | `2*G` | `639 / 768` |
| `9C-007` | `2/27` | `3` | $\sum_{n \ge 1} \frac{(1/2)^n (-5n^3 + 4n^2 + 4n)}{n^2 (3n+1)(3n+2) \binom{3n}{n}}$ | `7 - ln(2) - 2*pi` | `639 / 767` |
| `9C-008` | `1/4` | `3` | $\sum_{n \ge 1} \frac{16^n (-6n^3 - 6n^2 - 2n + 1)}{n^2 (2n+1) \binom{2n}{n}^3}$ | `-6 - pi^2` | `639 / 766` |
| `9C-009` | `2/27` | `3` | $\sum_{n \ge 1} \frac{(1/2)^n (5n^3 + 2n^2)}{n^2 (3n+1)(3n+2) \binom{3n}{n}}$ | `-1 - 3*ln(2) + pi` | `639 / 765` |
| `9C-015` | `1/4` | `1` | $\sum_{n \ge 1} \frac{16^n (-6n + 2)}{n^3 \binom{2n}{n}^3}$ | `-pi^2` | `638 / 767` |
| `9C-016` | `2/27` | `1` | $\sum_{n \ge 1} \frac{(1/2)^n (6n)}{n^2 (2n-1) \binom{3n}{n}}$ | `6*ln(2) - pi` | `637 / 766` |
| `9C-017` | `1/4` | `3` | $\sum_{n \ge 1} \frac{16^n (6n^3 - 12n^2 + 1)}{n^3 \binom{2n}{n}^3}$ | `2 - pi^2` | `638 / 768` |
| `9C-019` | `-1/8` | `3` | $\sum_{n \ge 1} \frac{(-1/2)^n (6n^3 - 3n^2 + 4n + 12)}{n^3 (n+1) \binom{2n}{n}}$ | `-1 + ln(2) + 2*ln(2)^2 - 3*zeta(3) + 2*ln(2)^3` | `639 / 768` |
| `9C-022` | `-1/8` | `3` | $\sum_{n \ge 1} \frac{(-8)^n (9n^3 - 12n^2 + 3n)}{n^3 \binom{2n}{n}^3}$ | `-1 + 2*G` | `638 / 766` |
| `9C-028` | `2/27` | `2` | $\sum_{n \ge 1} \frac{(1/2)^n (-5n^2 + 4n + 6)}{n^2 (n+1) \binom{3n}{n}}$ | `3 + 13*ln(2) - 5*pi + pi^2 - 12*ln(2)^2` | `637 / 766` |
| `9C-029` | `-1/8` | `2` | $\sum_{n \ge 1} \frac{(-8)^n (-9n^2 - 2n + 1)}{n^2 (2n+1) \binom{2n}{n}^3}$ | `1 + 2*G` | `639 / 765` |
| `9C-030` | `-1/8` | `0` | $\sum_{n \ge 1} \frac{(-1/2)^n \cdot 12}{n^3 \binom{2n}{n}}$ | `-3*zeta(3) + 2*ln(2)^3` | `638 / 765` |

### 4.3 Step 9.4 Expansion: All Grouped `9C` Kernels and `Family 9D` Harmonic-Binomial & Mixed-Binomial Scan (`EvidenceLevel::Numeric`)

#### 4.3.1 Complete Audit of All `7` Distinct `(a, b, z)` Kernels in Campaign `9C` (`81` Hits Total)

Grouping all `81` confirmed `9C` hits by `(a, b, z)` kernel (modulo Gosper telescopes and rational denominator shifts) yields `7` distinct kernels. The table below lists every kernel with `1` canonical representative (`EvidenceLevel::Numeric`, confirmed at `640` and `768` bits).

| Kernel `(a, b, z)` | Net Rate | Hits | Rep ID | Canonical Representative Series (`n >= 1`) | PSLQ Closed Form (`Numeric`) | SNR (`640 / 768` bits) |
|---|---|---:|---|---|---|---:|
| `(0, 1, 1)` | `4/27` | `3` | `9C-077` | $\sum_{n \ge 1} \frac{138n^2 - 102n + 21}{n^2 (2n-1)^2 \binom{3n}{n}}$ | `2*pi^2` | `633 / 763` |
| `(0, 1, 1/2)` | `2/27` | `36` | `9C-016` | $\sum_{n \ge 1} \frac{(1/2)^n \cdot 6n}{n^2 (2n-1) \binom{3n}{n}}$ | `6*ln(2) - pi` | `637 / 766` |
| `(1, 0, -1)` | `-1/4` | `3` | `9C-045` | $\sum_{n \ge 1} \frac{(-1)^n (-30n^2 - n + 5)}{n^3 (2n-1) \binom{2n}{n}}$ | `pi^2 + 2*zeta(3)` | `636 / 764` |
| `(1, 0, -1/2)` | `-1/8` | `21` | `9C-001` | $\sum_{n \ge 1} \frac{(-1/2)^n (3n^2 + n)}{n^2 (2n+1) \binom{2n}{n}}$ | `-1 + ln(2)` | `639 / 768` |
| `(1, 0, 1)` | `1/4` | `9` | `9C-042` | $\sum_{n \ge 1} \frac{9n^3 + 3n^2 + 12n + 18}{n^2 (n+1) \binom{2n}{n}}$ | `3 + pi^2` | `637 / 763` |
| `(3, 0, -8)` | `-1/8` | `3` | `9C-002` | $\sum_{n \ge 1} \frac{(-8)^n (-3n^2 - 2n + 1)}{n^3 (n+1) \binom{2n}{n}^3}$ | `2*G` | `639 / 768` |
| `(3, 0, 16)` | `1/4` | `6` | `9C-015` | $\sum_{n \ge 1} \frac{16^n (-6n + 2)}{n^3 \binom{2n}{n}^3}$ | `-pi^2` | `638 / 767` |

#### 4.3.2 Campaign `9D`: Harmonic-Weighted Inverse-Binomial and Mixed-Binomial/Pochhammer PSLQ Scan (`12.036s`)

- **Subfamily `9D-A` (Harmonic-Weighted Inverse-Binomial)**: scanned `306` families of the form $\sum_{n \ge 1} \frac{(p_2 n^2 + p_1 n + p_0) H_{\text{kind}}(n) z^n}{Q(n) \binom{2n}{n}^a \binom{3n}{n}^b}$ with $H_{\text{kind}} \in \{H_n, H_{2n}, H_n^{(2)}\}$ across net rates `1/4, -1/4, 1/8, -1/8, 1/16, -1/16, 4/27, -4/27`. Evaluated to `640` bits (`128` guard bits) and confirmed at `768` bits (`128` guard bits).
- **Subfamily `9D-B` (Mixed-Binomial and Pochhammer Kernels)**: scanned `322` families across `1/(C(2n,n)^2 C(3n,n))`, `C(4n,2n)/C(2n,n)^3`, `(1/2)_n (1/3)_n (2/3)_n / (1)_n^3`, `1/(C(4n,2n) C(2n,n))`, and `(1/2)_n (1/4)_n (3/4)_n / (1)_n^3` at net rates `+-1/4, +-1/8, +-1/16, +-4/27, +-2/27, +-1/64` with `deg(P) <= 3` via exact `BigInt` binary splitting. (Audit H2 fix: corrected step ratios for `C4OverC2Cubed` and `InvC4C2`, verified at $n = 2, z = 1$ to equal $35/108$ and $1/420$ respectively.)
- **Registry Fingerprint Filter**: checked every confirmed `9D` hit against all `1,359` indexed sequences (`7,947` 8-term shifted fingerprint windows, including harmonic records) in `TrackBRegistry::load_default()`. Excluded: **`2`**.
- **Unique Confirmed Hits Outside `TrackBRegistry` Fingerprint Filter**: **`36`** total (`11` in `9D-A`, `25` in `9D-B`), including **`19`** high-weight hits targeting `G`, `zeta(3)`, `L(2, chi_-3)`, and `pi^4`.
- **Evidence and Proof Disclosure (facts only)**:
  - All `36` `9D` hits carry `EvidenceLevel::Numeric` (`numeric (proof_search_not_attempted)`; WZ proof search was not attempted on `9D` hits in Stage 9).
  - No claim of mathematical novelty is made without a literature check. In `9D-B`, `9` hits on `(-27)^n / (C(2n,n)^2 C(3n,n))` target `L(2, chi_-3)`, `11` hits on `8^n / (C(2n,n)^2 C(3n,n))` target `pi^2`, `3` hits on `16^n / (C(4n,2n) C(2n,n))` target `G`, and `2` hits on `(-16)^n / (C(4n,2n) C(2n,n))` target `pi^2` (modulo Gosper telescopes).

| ID | Subfamily | Net Rate | Series (`n >= 1`) | PSLQ Closed Form (`Numeric`) | SNR (`640 / 768` bits) |
|---|---|---|---|---|---:|
| `9D-001` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (3n^2 + 4n) H_n^{(2)}}{n^2 (2n+1) \binom{2n}{n}}$ | `-zeta(3) + 2*ln(2)^3` | `639 / 767` |
| `9D-002` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (-6n^2 + 4n) H_n^{(2)}}{n^2 (2n+1) \binom{2n}{n}}$ | `-zeta(3) + 4*ln(2)^3` | `638 / 766` |
| `9D-003` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (9n^2 + 8n) H_n^{(2)}}{n^2 \binom{2n}{n}}$ | `-4*ln(2)^2 - 2*zeta(3) + 2*ln(2)^3` | `639 / 768` |
| `9D-004` | `9D-B` | `1/4` | $\sum_{n \ge 1} \frac{16^n (6n^3 - 11n^2 + n)}{n^2 (2n-1) \binom{4n}{2n} \binom{2n}{n}}$ | `1 - 6*G` | `638 / 766` |
| `9D-005` | `9D-B` | `-1/4` | $\sum_{n \ge 1} \frac{(-27)^n (-15n^2 - 4n + 1)}{n^2 (2n+1) \binom{2n}{n}^2 \binom{3n}{n}}$ | `3 + 9*L(2,chi_-3)` | `637 / 766` |
| `9D-006` | `9D-B` | `1/4` | $\sum_{n \ge 1} \frac{16^n (-12n^3 - 2n^2 + 2n + 1)}{n^2 (2n+1) \binom{4n}{2n} \binom{2n}{n}}$ | `-6 - 4*G` | `637 / 766` |
| `9D-007` | `9D-B` | `-1/4` | $\sum_{n \ge 1} \frac{(-27)^n (15n^3 + 2n^2 - 2n + 1)}{n^2 (2n+1) \binom{2n}{n}^2 \binom{3n}{n}}$ | `-4 - 3*L(2,chi_-3)` | `639 / 766` |
| `9D-008` | `9D-B` | `1/4` | $\sum_{n \ge 1} \frac{16^n (6n^3 - 11n^2 - 4n + 2)}{n^2 (2n+1) \binom{4n}{2n} \binom{2n}{n}}$ | `-1 - 2*G` | `640 / 764` |
| `9D-009` | `9D-B` | `-1/4` | $\sum_{n \ge 1} \frac{(-27)^n (-15n + 4)}{n^3 \binom{2n}{n}^2 \binom{3n}{n}}$ | `27*L(2,chi_-3)` | `636 / 767` |
| `9D-010` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (-18n^2 + 20n) H_n^{(2)}}{n^2 \binom{2n}{n}}$ | `8*ln(2)^2 - 5*zeta(3) + 4*ln(2)^3` | `638 / 765` |
| `9D-011` | `9D-A` | `-1/4` | $\sum_{n \ge 1} \frac{(-1)^n (25n^2 + 10n) H_n^{(2)}}{n^2 (2n+1) \binom{2n}{n}}$ | `-4*zeta(3)` | `638 / 764` |
| `9D-013` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n \cdot 36 H_n^{(2)}}{n \binom{2n}{n}}$ | `-9*zeta(3) + 8*ln(2)^3` | `637 / 765` |
| `9D-019` | `9D-A` | `1/4` | $\sum_{n \ge 1} \frac{1215 H_n^{(2)}}{n^2 \binom{2n}{n}}$ | `7*pi^4` | `632 / 759` |
| `9D-020` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (9n^2 + 4n) H_n}{n^2 (2n+1) \binom{2n}{n}}$ | `-2*ln(2)^2` | `640 / 765` |
| `9D-021` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (-27n^2 + 12n) H_{2n}}{n^2 \binom{2n}{n}}$ | `8*ln(2) - 3*ln(2)^2` | `636 / 767` |
| `9D-022` | `9D-B` | `2/27` | $\sum_{n \ge 1} \frac{8^n (-20n + 6)}{n^3 \binom{2n}{n}^2 \binom{3n}{n}}$ | `-pi^2` | `637 / 767` |
| `9D-023` | `9D-A` | `1/4` | $\sum_{n \ge 1} \frac{(27n^2 + 18n) H_n}{n^2 (2n+1) \binom{2n}{n}}$ | `pi^2` | `636 / 764` |
| `9D-024` | `9D-A` | `-1/8` | $\sum_{n \ge 1} \frac{(-1/2)^n (-27n^2 + 12n) H_n}{n^2 \binom{2n}{n}}$ | `8*ln(2) - 6*ln(2)^2` | `636 / 764` |
| `9D-025` | `9D-B` | `-1/4` | $\sum_{n \ge 1} \frac{(-16)^n (40n^3 - 52n^2 + 2n + 1)}{n^2 (2n-1) \binom{4n}{2n} \binom{2n}{n}}$ | `-4 + 2*pi^2` | `637 / 766` |
| `9D-027` | `9D-B` | `-1/4` | $\sum_{n \ge 1} \frac{(-16)^n (-40n^3 - 48n^2 + 4)}{n^2 (2n+1) \binom{4n}{2n} \binom{2n}{n}}$ | `16 + pi^2` | `636 / 765` |

*(Additional Gosper-related `9D-B` hits on the `1/(C(2n,n)^2 C(3n,n))` kernels: `9D-012, 9D-014..018` for `(-27)^n` targeting `L(2, chi_-3)`, and `9D-026, 9D-028..036` for `8^n` targeting `pi^2`.)*

---

## 5. Negative Mutation Audits (`22/22` Rejected, `100%`)

Every proved certificate family passed `>= 5` targeted adversarial mutations (`1.658s`), with `0%` false acceptance:

| Proved Family | Targeted Mutations Tested | Rejected | Rejection Rate |
|---|---:|---:|---:|
| Family 9A `HypergeomTransformCert` (`9A-001`) | `6` (perturbed `c_poly`, perturbed `cert_num`, non-zero `k=0` boundary, vanishing pole `n-k+1`, mismatched RHS `c_polys`, broken base cases) | `6` | `100%` |
| Family 9B `TransformedSeriesCert` (`9B-001`) | `6` (`rho = 1`, divergent `z_n = 16`, zero weight, vanishing weight denominator `n-3`, falsely tight `rho = 1/1000`, corrupted inner transform) | `6` | `100%` |
| Chained `ShiftDeformedTwoIndexSumCert` (Row 138) | `5` (perturbed `cert_num0`, tight `n_ratio = 1/2`, non-convergent Raabe `alpha = 1`, `base_f_den` pole at `t = 0`, `growing_disc_n_ratio = 1`) | `5` | `100%` |
| Chained `TwoIndexDeformedSumCert` (Koecher-Apéry) | `5` (`n_ratio = 1`, zero Raabe margin `alpha = 1`, polydisc `r_s = 1/2`, perturbed `cert_num`, wrong majorant axis) | `5` | `100%` |
| **Total** | **`22`** | **`22`** | **`100%`** |
