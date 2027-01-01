# Track B Stage 8.2b Discoveries: Shift-Deformed Mixed-Slope WZ Verification

Date: `2027-01-01`
Binary: [`crates/discover/src/bin/track_b_stage8.rs`](../crates/discover/src/bin/track_b_stage8.rs)
Trusted verifier: `verify::deform_series::verify_shift_deformed_two_index_sum` and `verify::deform_series::extract_harmonic_poly` in [`crates/verify/src/deform_series.rs`](../crates/verify/src/deform_series.rs) (100% pure Rust, zero C dependencies).
Command: `export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32 && cargo run --release --offline -p discover --bin track_b_stage8`
Measured wall time (`32` threads, `--release --offline`): `3.488s` total (`2.091s` for the generalized mixed-slope scan).

## 1. Deliverable 1: Row 138 Pure-Rust `ShiftDeformedTwoIndexSumCert` Replay

- **Evidence levels (separated strictly)**:
  - `proved`: `ShiftDeformedTwoIndexSumCert` infinite-sum coefficient equality `[s^a] sum_{k >= 0} F(0, k + s) = [s^a] sum_{n >= 0} G(n, s)` for `1 <= a <= 4`, verified by `verify_shift_deformed_two_index_sum`.
  - `checked`: `extract_harmonic_poly` symbolic harmonic expressions match exact `BivSeries` evaluation for finite indices `n = 0..=8` and `k = 0..=8`.
  - `numeric`: 70-term exact `BigRational` partial sums of `[s^a] G(n, s)` agree with 50-digit Borwein-accelerated zeta targets (`(7/4)*zeta(3)`, `-(45/8)*zeta(4)`, `(31/2)*zeta(5)`, `-(315/8)*zeta(6)`) to `44.92–45.65` digits.
- **Literature status**: **`Known`** (`0` novelty credit; exact match to Chen–Liu–Lu, `arXiv:2610.16844`, Thm. 1.2 & Thm. 2.6, verified in full LaTeX source; see [`STAGE8_L2_AUDIT.md`](STAGE8_L2_AUDIT.md)).
- **Registry status**: `v7:138 (Numeric)` in `TrackBRegistry::load_default()` (`1,359` indexed series); the standalone Stage 8 `ShiftDeformedTwoIndexSumCert` proves Row 138 (`proved`).
- **Negative mutations**: `8/8` rejected (`100%`).

### 1.1 Verified Certificate Parameters (`max_s = 4`)

The mixed-slope shift-deformed (`t = k + s`) WZ pair is defined by:

$$p_{n0}(n, t) = (n + 1)(2t + n + 1)(2t + 2n + 1), \qquad q_{n0}(n, t) = (2n + 1)(2t + 2n + 3)^2,$$
$$p_{k0}(n, t) = (2t + 2n + 1)(2t + n + 1)(2t + n + 2), \qquad q_{k0}(n, t) = 2(t + 1)(2t + 2n + 3)^2,$$
$$\mathrm{cert\_num}_0(n, t) = -2t(2t + 3n + 2), \qquad \mathrm{cert\_den}_0(n, t) = (n + 1)(2n + 1),$$
$$F(0, t) = \frac{-1}{2(2t + 1)^2}.$$

Certified convergence and boundary-vanishing bounds:
- Polydisc radius: `r_s = 1/16`.
- Vertical majorant (`TailAxis::N`, `Geometric`): `s0 = 1/16`, `t0 = 1/4`, `ratio = 3/4`, `start_index = 1`.
  - Exact note on `ratio = 1/2`: at `n = 1`, the `k^2` monomial ratio of `p_n0` to `q_n0` is `8 / 12 = 2/3 > 1/2`, so `verify_shift_deformed_two_index_sum` correctly rejects `ratio = 1/2` at monomial `n^0 k^2`. With `ratio = 3/4` (`> 2/3`), the geometric majorant passes identically.
- Horizontal majorant (`TailAxis::K`, `Raabe`): `s0 = 1/16`, `t0 = 1/4`, `alpha = 3/2`, `shift = 4`, `start_index = 0`.
- Growing-disc Cauchy boundary: `growing_disc_eta = 1/64`, `growing_disc_k_start = 1`, `growing_disc_n_start = 1`, `growing_disc_n_ratio = 3/4`, verified `g_k_growth = Some(0)`.

### 1.2 Symbolic Harmonic Extraction (`[s^1..s^4]`) and High-Precision Numeric Cross-Check

Writing $c_n = \frac{(1)_n^2}{4^n (3/2)_n^2}$, the column summand factors as:

$$G(n, s) = c_n \frac{s (3n + 2 + 2s)}{(n + 1)(2n + 1)} R(n, s), \qquad R(n, s) = \frac{(1 + 2s)_n}{(1)_n} \left(\frac{(1/2 + s)_{n+1}}{(1/2)_{n+1}}\right)^{-2} \frac{(1/2 + s)_n}{(1/2)_n}.$$

Using `verify::deform_series::extract_harmonic_poly`, the extracted symbolic harmonic polynomials `[s^a] G(n, s)` and `[s^a] F(0, k + s)` match exact `BivSeries` evaluation for finite indices `n = 0..=8` and `k = 0..=8` (`checked`):
- At `[s^1]`, `[s^0] R(n, s) = 1` contains **`0` harmonic symbols**, confirming:
  $$[s^1] G(n, s) = c_n \frac{3n + 2}{(n + 1)(2n + 1)}, \qquad [s^1] F(0, k + s) = \frac{2}{(2k + 1)^3}.$$
- At `[s^2..s^4]`, `[s^a] G(n, s) = \frac{c_n}{(n + 1)(2n + 1)} \left((3n + 2)\,[s^{a-1}] R(n, s) + 2\,[s^{a-2}] R(n, s)\right)`:
  - `[s^1] R(n, s) = H_{n}(1/2) - 2 H_{n+1}(1/2) + 2 H_{n}(1)`
  - `[s^2] R(n, s) = -2 H_{n}(1/2) H_{n+1}(1/2) + 2 H_{n}(1/2) H_{n}(1) + \tfrac{1}{2} H_{n}(1/2)^2 - \tfrac{1}{2} H_{n}^{(2)}(1/2) - 4 H_{n+1}(1/2) H_{n}(1) + 2 H_{n+1}(1/2)^2 + H_{n+1}^{(2)}(1/2) + 2 H_{n}(1)^2 - 2 H_{n}^{(2)}(1)`
  - `[s^3] R(n, s)`: `22`-term weight-3 harmonic polynomial in `H_n(1/2)`, `H_{n+1}(1/2)`, `H_n(1)`, and their orders `2` and `3`.

Exact `BigRational` partial sums of `G(n, s)` (`70` terms, `numeric` cross-check) compared against 50-digit Borwein-accelerated zeta values:

| Order | Closed-Form Target | 70-Term `G(n, s)` Sum (35 digits) | Target Value (35 digits) | Agreement (digits) |
|---:|---|---|---|---:|
| `[s^1]` | `(7/4) * zeta(3)` | `2.10359958052928999944954178264503748` | `2.10359958052928999944954178264503748` | `45.65` |
| `[s^2]` | `-(45/8) * zeta(4)` | `-6.08806818962515232727752079304406945` | `-6.08806818962515232727752079304406945` | `45.12` |
| `[s^3]` | `(31/2) * zeta(5)` | `16.07238020472223385813616504008402960` | `16.07238020472223385813616504008402960` | `44.92` |
| `[s^4]` | `-(315/8) * zeta(6)` | `-40.05788306563768487625914348551749579` | `-40.05788306563768487625914348551749579` | `45.02` |

## 2. Deliverable 2: Generalized Mixed-Slope Shift-Deformed WZ Scan

### 2.1 Search Space and Exact Counts

All tasks used a sound `F_p` (`p = 1,000,000,007`) rank prefilter followed by exact `BigRational` nullspace extraction, cleared polynomial WZ verification in `Q[n, t]`, and independent `verify_shift_deformed_two_index_sum` (`max_s = 4`) certification.

| Family | Rate | Tasks | `F_p` Prefilter Hits | Exact `Q[n, t]` WZ Hits | Raw Verified Certs |
|---|---|---:|---:|---:|---:|
| `rate_1_4` | `1/4` | `3,375` | `5` | `5` | `5` |
| `rate_neg_1_4` | `-1/4` | `3,375` | `1` | `1` | `1` |
| `rate_4_27` | `4/27` | `19,200` | `0` | `0` | `0` |
| `rate_neg_4_27` | `-4/27` | `19,200` | `0` | `0` | `0` |
| `rate_1_16` | `1/16` | `3,840` | `0` | `0` | `0` |
| `rate_neg_1_8` | `-1/8` | `7,200` | `0` | `0` | `0` |
| **Total** | | **`56,190`** (`44,070` kernels) | **`6`** | **`6`** | **`6`** |

- **Unique verified families** (computationally grouped by 6-term canonical `[s^1]` signature): **`4`** (`100%` `EvidenceLevel::Proved` for `ShiftDeformedTwoIndexSumCert` infinite-sum coefficient equality).
- **Negative mutations across all 4 unique families**: **`32/32` rejected** (`8/8` per family; `40/40` combined with Deliverable 1).

### 2.2 Verified Families (`EvidenceLevel::Proved`, `max_s = 4`)

| # | Rate | Kernel `H(n, t)` | `D_F(n, t)` | `F(0, t)` | First 4 `[s^1] G(n, s)` Terms | `[s^1..s^4]` Sums (65-term check) | Notes |
|---:|---|---|---|---|---|---|---|
| 1 | `1/4` | `a1=1, a2=1, b1=1/2, b2=3/2, d0=1` | `2t+2n+1` | `-1 / (2t+1)^2` | `4, 5/27, 64/3375, 22/8575` | `(7/2)*zeta(3)`, `-(45/4)*zeta(4)`, `31*zeta(5)`, `-(315/4)*zeta(6)` | Row 138 (scaled by `2`) |
| 2 | `1/4` | `a1=2, a2=2, b1=3/2, b2=5/2, d0=3` | `2t+2n+3` | `-1 / (2t+3)^2` | `5/27, 64/3375, 22/8575, 256/637875` | `(7/2)*zeta(3) - 4`, `-(45/4)*zeta(4) + 12`, `31*zeta(5) - 32`, `-(315/4)*zeta(6) + 80` | `n >= 1, k >= 1` index-shifted tail of Row 138 |
| 3 | `1/4` | `a1=2, a2=1, b1=1, b2=3/2, d0=1` | `2t+2n+3` | `-2 / ((2t+1)(2t+3))` | `5/3, 4/15, 11/210, 1/90` | `2`, `-4`, `8`, `-16` | Exact rational generating function `-1 / (2s + 1)`; `P_F = -(n+2)` |
| 4 | `-1/4` | `a1=2, a2=1, b1=1, b2=3/2, d0=1` | `2t+2n+3` | `-2 / ((2t+1)(2t+3))` | `7/3, -2/5, 17/210, -11/630` | `2`, `-4`, `8`, `-16` | Alternating `-1/4` companion to #3 with identical rational generating function `-1 / (2s + 1)` |

### 2.3 Structural Observations (Facts Only)

1. Every `F_p` prefilter hit (`6/6`) lifted to an exact `Q[n, t]` WZ solution (`6/6`) and an independently verified `ShiftDeformedTwoIndexSumCert` (`6/6`, `0` false positives).
2. In the searched boxes (`44,070` kernels across rates `+-1/4`, `+-4/27`, `1/16`, `-1/8`), the `4/27`, `-4/27`, `1/16`, and `-1/8` half-integer grids yielded `0` low-degree mixed-slope shift-deformed WZ pairs. Testing third-integer shifts (`a_i, b_i in {1/3, 2/3, 4/3}`) for rate `+-4/27` remains an open future search direction.
3. Families #3 and #4 share the telescoping base row $F(0, t) = -\frac{2}{(2t+1)(2t+3)} = \frac{1}{2t+3} - \frac{1}{2t+1}$, so $\sum_{k \ge 0} F(0, k + s) = -\frac{1}{2s+1} = \sum_{a \ge 0} (-1)^{a+1} 2^a s^a$. At `[s^1]`, both reduce to one-line rational Gosper telescopes:
   - Family #3: $\frac{3n+5}{(2n+1)(2n+3)\binom{2n}{n}} = v_+(n) - v_+(n+1)$ with $v_+(n) = \frac{2}{(2n+1)\binom{2n}{n}}$, $v_+(0) = 2$.
   - Family #4: $\frac{(-1)^n(5n+7)}{(2n+1)(2n+3)\binom{2n}{n}} = v_-(n) - v_-(n+1)$ with $v_-(n) = \frac{2(-1)^n}{(2n+1)\binom{2n}{n}}$, $v_-(0) = 2$.

### 2.4 L2 Full-Text arXiv and OEIS Audit Classifications (`2027-01-01`)

All Stage 8.2b results were audited against the full-text LaTeX source of `arXiv:2610.16844`, 5 additional WZ papers (`2602.08721`, `2312.14051`, `2604.15172`, `1104.3659`, `2307.03086`), and 10 live OEIS API queries (see [`STAGE8_L2_AUDIT.md`](STAGE8_L2_AUDIT.md)):

| Item | Evidence Level | L2 Audit Level | Novelty Count | Basis |
|---|---|---|---:|---|
| Row 138 (`[s^1]` of `T(s)`, Fam. #1) | `proved` | **`Known`** | `0` | Exact match to `arXiv:2610.16844` Thm. 1.2 & Thm. 2.6 (Cor. 2.5) under `m = n - 1`. |
| Row 138 `[s^2..s^4]` (`-(45/8)ζ(4)`, `(31/2)ζ(5)`, `-(315/8)ζ(6)`) | `proved` (cert coeff equality); `checked` (`n, k ∈ 0..=8` harmonic form); `numeric` (`45`-digit zeta check) | **`Known`** | `0` | Absent verbatim from the 6 WZ papers, but direct Taylor extraction of the bivariate generating function proved in `arXiv:2610.16844` §2.3 (display after `eq: sum k+y`). |
| Fam. #2 (`n ≥ 1, k ≥ 1` tail of Row 138) | `proved` | **`Known`** | `0` | Index-shifted tail of Row 138. |
| Fam. #3 (`rate = 1/4`, GF `-1/(2s+1)`) | `proved` | **`Known`** | `0` | Absent verbatim from the 6 WZ papers and OEIS, but `[s^1]` is a one-line Gosper telescope (`v_+(n) = 2 / ((2n+1)C(2n,n))`). |
| Fam. #4 (`rate = -1/4`, GF `-1/(2s+1)`) | `proved` | **`Known`** | `0` | Absent verbatim from the 6 WZ papers and OEIS, but `[s^1]` is a one-line Gosper telescope (`v_-(n) = 2(-1)^n / ((2n+1)C(2n,n))`). |

- **New L2-Confirmed families from Stage 8.2b**: **`0`**. (Executive L2-Confirmed count remains **`5`**.)
