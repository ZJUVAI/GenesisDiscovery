# Stage 11.2 — Track B Irreducible Discovery Campaign

## 1. Executive Summary (Measured Facts)

Stage 11.2 implements a pure-Rust, leak-free discovery and independent verification campaign in [`track_b_stage11.rs`](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_stage11.rs).
Every headline family is verified by `crates/verify` at `EvidenceLevel::Proved`.
No `Checked` or `Numeric` result is counted in the headline total.
Zero benchmark files are read by `crates/discover/`.

- **Headline `EvidenceLevel::Proved` independent families**: **14** (target: `>= 12`)
  - **Lane 11A** (Non-`${}_2F_1$` Polylog/Lerch and `${}_3F_2$` `stride = 1` cleared Bauer–Muir `MatrixGauge` PCFs): **0** strict exponential-rate headline families (**6** `EvidenceLevel::Proved` finite-`N` polynomial-gauge accelerators, all honestly rejected by the exact `Q(p)` `L_new(p) == L_old(p)` gate; **4** exact `MAX_BIV_DEGREE = 16` obstructions).
  - **Lane 11B** (Non-telescoping asymmetric 2D deformed and shift-deformed WZ transcendental series): **5** `EvidenceLevel::Proved` independent families (**10** dual-verifier certificates: `verify_two_index_deformed_sum` proves equality modulo `(s^5, t^4)` around `(0, 0)` at `a_0 = 1`, and `verify_shift_deformed_two_index_sum` proves shifted coefficients at orders `1..=4` at `a_0 = 1`).
  - **Lane 11C** (Higher-order `p in {6, 7}` and non-unit `C(P*n, Q*n)` L0 polynomial Beta-differential core and obstruction laws): **9** `EvidenceLevel::Proved` independent families (**80** individual L0 `PolyIdentity` step certificates across **18** order/symbolic records verified by `verify::verify_proof`; linking these polynomial recurrences to the infinite binomial series relies on the classical Beta-integral / `ExactBinomialSeriesLiftCert` framework).
- **Negative mutation testing**: **204 / 204 rejected (`100%`, `0` false acceptances)** across `34` final/representative certificates (`6` Lane 11A `MatrixGauge` certs `x 6 = 36`, `10` Lane 11B dual WZ certs `x 6 = 60`, `18` Lane 11C final order/symbolic records `x 6 = 108`).
- **Built-in Classical-Reduction Rejector**: **9 / 9 structural self-tests passed** (real certificates and matrix artifacts, zero caller-supplied hints), **18 total logged rejections** (`9` self-tests + `6` Lane 11A exact `Q(p)` rate-invariance rejections + `3` Lane 11B regrouping/symmetry/reduction rejections).
- **Runtime**: `92.728 s` (`--json` run) on 32 Rayon threads (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32`).
- **Novelty status**: External literature and OEIS novelty checks are deferred to Step 11.3. This report makes no novelty claim; it records exact verification evidence and structural independence against Stages 2–10 and the built-in classical-reduction checks.

---

## 2. Built-In Classical-Reduction Rejector Log

`ClassicalReductionRejector` programmatically inspects actual certificates and matrix artifacts in Rust (zero caller-supplied classification booleans or strings, zero float64 rate comparisons) before any candidate enters the headline table.
It enforces nine structural checks:

1. Reject any contracted PCF with companion-step length `stride > 1` or `MatrixGauge` shift `|shift| > 1` (classical `k`-contraction).
2. Reject any `g(n)` equivalence scaling of its source PCF or any `TrackBRegistry` (`800` tail keys) or Stage 4/6 `6C` (`8,800` tail keys) PCF via exact 13-ratio tail signatures.
3. Reject any telescoping Euler factor extracted from the root `EulerDirect` certificate where `gcd(u(n), v(n + 1))` has degree at least `1` in `n` (such as `(5n + 4)/(5n - 1)` in Stage 10).
4. Reject any `3x3` conservative matrix field (CMF) lift `M(n, p)` possessing a proper invariant coordinate subspace (block-triangular reducibility).
5. Reject any classical `${}_1F_0$` (`(1 + c/p)^alpha`) or `${}_2F_1(a, b; c; z/p)` anchor already covered by Gauss's faster continued fraction (Cohen `2607.06581`), detected directly from the reduced root Euler ratio (`deg_n(u_red, v_red) <= 1`, or `deg_n <= 2` with `n | v_red(n)`).
6. Reject any PCF transform that does not strictly improve the single-step asymptotic exponential convergence rate: checked by exact rational-function equality `L_new(p) == L_old(p)` in `Q(p)` (`L(p) = lc_n(a) / lc_n(b)^2`) and exact `BigRational` hyperbolic comparison `L_new^2 / (1 + 4*L_new) < L_old^2 / (1 + 4*L_old)`.
7. Reject any WZ certificate (`TwoIndexDeformedSumCert` / `ShiftDeformedTwoIndexSumCert`) whose `n = n_start` boundary `p_k / q_k` admits an exact rational antidifference via Gosper's algorithm in `Q[k]` (1-line rational telescope).
8. Reject any WZ certificate exhibiting exact `m`-step regrouping `F(m*n, k)` (`m in 2..=4`, detected via `gcd(P_red(n), P_red(n + 1/m))` and `gcd(Q_red(n), Q_red(n + 1/m))`), unreduced bivariate common factors in `p_n/q_n` or `p_k/q_k` (`Dougall -> Dixon` reduction), `s -> -s` sign-flip symmetry against previously accepted certificates, or Stage 6/8 (`6A-1`, `6A-2`, `6A-3`, `Row 138`) kernel fingerprint collisions.
9. Reject any weight-0 Lambert log identity (`6B` corollary) or low-order (`p <= 5`) unit-ratio `C(P*n, n)` law already covered by Stages 2 and 4 (`FC-MS`).

### Complete Filter Log (18 Logged Rejections)

| # | Lane | Candidate | Self-Test | Rejection Reason |
|---|---|---|---|---|
| 1 | SelfTest | `ST1_stride3_contraction` | Yes | `stride=3 > 1 (classical contraction)` |
| 2 | SelfTest | `ST2_g_scaling_equivalence` | Yes | `g(n) equivalence scaling of known PCF (source_euler_at_p=7)` |
| 3 | SelfTest | `ST3_stage10_telescoping_euler_10A01` | Yes | `telescoping Euler factor gcd(u(n), v(n+1)) = 4/5 + n` |
| 4 | SelfTest | `ST4_reducible_3x3_lift` | Yes | `reducible block-triangular 3x3 CMF lift` |
| 5 | SelfTest | `ST5_classical_2F1_anchor` | Yes | `classical reduced Euler ratio deg_n=(1,1) <= 1 (1F0 power or 2F1(1,b;c)) anchor covered by Gauss CF in Cohen 2607.06581` |
| 6 | SelfTest | `ST6_stage8_rational_gosper_telescope` | Yes | `rational-evaluating 1-line Gosper telescope (F(0,k) ratio (1 + 2*k)/(5 + 2*k) admits exact Gosper antidifference x(k) = -1/2)` |
| 7 | SelfTest | `ST7_regrouping_D4_2_2_of_D2_1_1` | Yes | `regrouping or parameter-shift duplicate (exact 2-step regrouping F(2*n, k) detected via P(n+1/2) & Q(n+1/2) polynomial GCD)` |
| 8 | SelfTest | `ST8_weight0_6B_lambert` | Yes | `weight-0 Lambert log identity (6B classical corollary)` |
| 9 | SelfTest | `ST9_stage4_unit_p4` | Yes | `unit-ratio C(3n, 1n) low order power=4 <= 5 already covered by Stage 2/4 FC-MS` |
| 10 | 11A | `11A-P1` | No | `non-improving asymptotic exponential rate: L_old(p)=8/49 == L_new(p)=8/49 (rho_new == rho_old)` |
| 11 | 11A | `11A-P2` | No | `non-improving asymptotic exponential rate: L_old(p)=8/49 == L_new(p)=8/49 (rho_new == rho_old)` |
| 12 | 11A | `11A-P3` | No | `non-improving asymptotic exponential rate: L_old(p)=8/49 == L_new(p)=8/49 (rho_new == rho_old)` |
| 13 | 11A | `11A-P4` | No | `non-improving asymptotic exponential rate: L_old(p)=8/49 == L_new(p)=8/49 (rho_new == rho_old)` |
| 14 | 11A | `11A-P5` | No | `non-improving asymptotic exponential rate: L_old(p)=32/961 == L_new(p)=32/961 (rho_new == rho_old)` |
| 15 | 11A | `11A-P6` | No | `non-improving asymptotic exponential rate: L_old(p)=8/49 == L_new(p)=8/49 (rho_new == rho_old)` |
| 16 | 11B | `D4_2_2_regrouping` | No | `regrouping or parameter-shift duplicate (exact 2-step regrouping F(2*n, k) detected via P(n+1/2) & Q(n+1/2) polynomial GCD)` |
| 17 | 11B | `D4_1_3_s_neg_symmetry` | No | `regrouping or parameter-shift duplicate (s -> -s sign-flip symmetry of accepted kernel 11B-1)` |
| 18 | 11B | `Dougall_4_1_2_2_dixon_reduction` | No | `regrouping or parameter-shift duplicate (unreduced bivariate factor in p_n/q_n (at k=17: gcd=19/2 + n) — classical hypergeometric reduction)` |

---

## 3. Lane 11A — Non-`${}_2F_1$` Polylog / Lerch and `${}_3F_2$` `stride = 1` Cleared Bauer–Muir PCFs

### 3.1 Exact Asymptotic Rate Invariance Theorem (Why Strict Headline Count = 0)

Let an Euler PCF have `u(n) / v(n) -> -c / p` with `deg_n(u) = deg_n(v) = d >= 2`.
Its Poincaré asymptotic ratio is `L_0(p) = lc_n(a_0) / lc_n(b_0)^2 = c*p / (p - c)^2`, which yields the single-step exponential convergence rate `rho_0(p) = c / p`.
Under any `stride = 1` polynomial Bauer–Muir transform (any polynomial `w(n, p)`) or any `stride = 1` polynomial `2x2` matrix coboundary (`ParametricPcfCert::MatrixGauge`), the Poincaré invariant `L(p) = lc_n(a) / lc_n(b)^2` is preserved identically in `Q(p)`.
Therefore `rho_new(p) == rho_old(p)` holds for every `stride = 1` polynomial Bauer–Muir depth tower on these anchors.

When `d = 2`, the Bauer–Muir Casoratian `phi(n, p) = a_0(n, p) - w(n - 1, p)*(b_0(n, p) + w(n, p))` is irreducible in `Q[n, p]`, which blocked Stage 4's `ParametricPcfCert::BauerMuir` rule.
Using `w(n, p) = -(1/2)*u(n)` and clearing the denominator via `g(n) = phi_hat(n - 1) = 4*phi(n - 1)` lifts the transform into `ParametricPcfCert::MatrixGauge` (`lambda_1 = 1`, `lambda_2 = phi_hat(n)`, `deg_n(a_tgt) = 12`, `deg_n(b_tgt) = 6`, product degree `16 <= MAX_BIV_DEGREE = 16`).
For `w = -(1/2)*u`, the target satisfies both `PositiveRatioBound` and the Worpitzky-disk gauge-limit margin (`b_tgt * |U[1][1]| >= 2 * |U[0][1]|`) for all real `p >= 7`, whereas `w = -u` hits the Worpitzky-disk cancellation boundary (`(p - 1) - 2*p < 0`).

All **6** degree-2 anchors verify at `EvidenceLevel::Proved` via `verify_parametric_pcf(..., MatrixGauge)` with **36 / 36** negative mutations rejected and strictly positive finite-`N` digit gains (`+0.31` to `+0.33` digits at `N = 20` and `N = 40`).
Because `L_new(p) == L_old(p)` (`rho_new == rho_old`), the Classical-Reduction Rejector excludes all 6 from the strict exponential-rate headline count (`0` headline families).

### 3.2 Verified `EvidenceLevel::Proved` Finite-`N` Accelerators (Filtered by Strict Rate Gate)

| ID | Anchor Function | `p_min` | `deg_n(a, b)` | `L(p_min)` (Old = New) | Digits `N = 20` (Euler -> BM) | Digits `N = 40` (Euler -> BM) | Mutations Rejected |
|---|---|---|---|---|---|---|---|
| `11A-P1` | `-p * Li_2(-1/p)` | `7` | `(12, 6)` | `7/36` | `20.49 -> 20.81 (+0.33)` | `37.95 -> 38.28 (+0.33)` | `6/6` |
| `11A-P2` | `(1/4)*Phi(-1/p, 2, 1/2)` | `7` | `(12, 6)` | `7/36` | `21.07 -> 21.39 (+0.33)` | `38.54 -> 38.87 (+0.33)` | `6/6` |
| `11A-P3` | `(1/9)*Phi(-1/p, 2, 1/3)` | `7` | `(12, 6)` | `7/36` | `21.41 -> 21.74 (+0.33)` | `38.89 -> 39.22 (+0.33)` | `6/6` |
| `11A-P4` | `(1/16)*Phi(-1/p, 2, 1/4)` | `7` | `(12, 6)` | `7/36` | `21.66 -> 21.99 (+0.33)` | `39.14 -> 39.47 (+0.33)` | `6/6` |
| `11A-P5` | `${}_3F_2(1, 1, 1; 3/2, 3/2; -1/(4p))$` | `7` | `(12, 6)` | `28/729` | `31.85 -> 32.15 (+0.31)` | `61.07 -> 61.38 (+0.31)` | `6/6` |
| `11A-P6` | `${}_3F_2(1, 1/2, 1/2; 2, 3/2; -1/p)$` | `7` | `(12, 6)` | `7/36` | `21.69 -> 22.01 (+0.33)` | `39.30 -> 39.63 (+0.33)` | `6/6` |

Programmatically computed first 6 terms `(a(1..6), b(1..6))` at `p = 7` (from `--json`):
- `11A-P1`: `a = [-1, 163/2, 157696, 769312404, 24817565696, 364866932500]`; `b = [57/2, 61, 34341, 226812, 952537, 3036396]`
- `11A-P2`: `a = [-131/4, 1927/4, 857973627/4, 338093354375, 20320582695847, 420122496147543]`; `b = [127/2, 23299/4, 631098, 6085954, 31034682, 111904674]`
- `11A-P3`: `a = [-226, 3249/2, 18472495104, 18453095529876, 1462984830720000, 34596538259928372]`; `b = [225/2, 78959, 4366593, 50326668, 277283349, 1048033692]`
- `11A-P4`: `a = [-3163/4, 16391/4, 1751671376875/4, 365608008370647, 34013673157971143, 864379326506581879]`; `b = [351/2, 1827643/4, 18663426, 239310258, 1374653986, 5326511442]`
- `11A-P5`: `a = [-1, 331/2, 905184, 12397108500, 591308028416, 10739079508500]`; `b = [127/2, 173, 222291, 1984148, 9787223, 34435596]`
- `11A-P6`: `a = [-173/4, 2613/4, 463283793, 638680565250, 31988652711624, 595445308033590]`; `b = [169/2, 18429/2, 984549, 8369823, 39663897, 136490739]`

### 3.3 Exact Degree-Cap Obstructions (Lane 11A)

Four higher-degree anchors exceed `MAX_BIV_DEGREE = 16` in `crates/verify/src/pcf/parametric.rs` under the `w = -u/2` cleared `MatrixGauge` construction (where `deg_n(a_src) = 2d`, `deg_n(phi_hat) = 2d`, `deg_n(a_tgt) = 6d`, `deg_n(U[1,1]) = 2d`, and `deg_n(a_tgt * U[1,1]) = 8d`) and also obey `L_new(p) == L_old(p)` in `Q(p)`:
- `-p * Li_3(-1/p)` (`deg_u_v = 3`, cleared `deg_n(a_tgt) = 18 > 16`, `MatrixGauge` product `deg_n(a_tgt * U[1,1]) = 24 > 16`).
- `(1/8)*Phi(-1/p, 3, 1/2)` (`deg_u_v = 3`, cleared `deg_n(a_tgt) = 18 > 16`, product `deg_n = 24 > 16`).
- `${}_3F_2(1/2, 1/2, 1/2; 1, 3/2; -1/p)` (`deg_u_v = 3`, cleared `deg_n(a_tgt) = 18 > 16`, product `deg_n = 24 > 16`).
- `${}_4F_3(1/2, 1/2, 1/2, 1/2; 1, 1, 3/2; -1/p)` (`deg_u_v = 4`, cleared `deg_n(a_tgt) = 24 > 16`, product `deg_n = 32 > 16`).

---

## 4. Lane 11B — Non-Telescoping Asymmetric 2D Deformed and Shift-Deformed WZ Transcendental Series

### 4.1 Five `EvidenceLevel::Proved` Independent Families (Dual-Verified)

Each Lane 11B family uses a primitive asymmetric Pochhammer kernel (`gcd(c_1, c_2) = 1`, `D = c_1 + c_2`, `u = k + t + 1`):

$$F_{c_1, c_2}(n, k; s, t) = (-1)^{c_2 n} \frac{(1 - s)_{c_1 n}\,(1 + s)_{c_2 n}}{(u)_{D n + 1}\,(u + c_2 n + s)}$$

At `n = 0`, every kernel has the non-zero Hurwitz zeta generating-function boundary:

$$F_{c_1, c_2}(0, k; s, t) = \frac{1}{(k + t + 1)(k + t + 1 + s)} = \sum_{m \ge 0} (-1)^m \frac{s^m}{(k + t + 1)^{m + 2}}$$

Summing over `k >= 0` produces `zeta(m + 2, t + 1)` formally for `m >= 0` (reducing to `zeta(m + 2)` at `t = 0`).
Every family is distinct from `6A-2/6A-3`, `Row 138`, Au, Pilehrood, and Sun because `c_1 != c_2`, `gcd(c_1, c_2) = 1`, and the `(n, k)` rational certificate has a distinct irreducible `(c_1, c_2)` pole structure (verified programmatically by the structural Rejector's fingerprint, regrouping, and `s -> -s` checks).
Note that `(c_1, c_2) = (1, 3)` (`11B-2`) is NOT the `s -> -s` image of `(3, 1)` (`11B-1`): the trailing pole is `u + 3n + s` rather than `u + n - s`, giving a distinct 49-term WZ partner (`11B-2`) versus 30 terms (`11B-1`) and distinct `s^0` and `s^1` series terms.

Every family passes BOTH independent `crates/verify` verifiers at `EvidenceLevel::Proved` with exact verified scope at `a_0 = 1`:
1. `verify_two_index_deformed_sum`: proves exact infinite-sum equality `sum_{k >= 0} F(0, k; s, t) = sum_{n >= 0} G(n, 0; s, t)` **modulo `(s^5, t^4)`** around `(s, t) = (0, 0)` (all Taylor coefficients `[s^a t^b]` for `0 <= a <= 4, 0 <= b <= 3` on the certified polydisc `|s| <= 1/32, |t| <= 1/32`).
2. `verify_shift_deformed_two_index_sum`: proves exact shift-deformed (`u = k + 1 + s`, `s_inner = 0`, `base_f_den = (t + 1)^2`) infinite-sum equality `[s^a] sum_{k >= 0} F(0, k + s) = [s^a] sum_{n >= 0} G(n, s)` specifically at **orders `a in 1..=4`** (evaluating `zeta(3), zeta(4), zeta(5), zeta(6)` at `a_0 = 1`; the `s^0` constant term is excluded by the growing-disc Cauchy estimate). These certificates do not establish unrestricted generating-function equivalence at arbitrary finite rational shifts `t` without instantiating `a_0` at each shift.

| ID | `(c_1, c_2)` | Asymptotic Rate `rho_n` | Cert Terms `(num, den)` | Certified `n`-Ratio | Dual Verifiers | Mutations Rejected |
|---|---|---|---|---|---|---|
| `11B-1` | `(3, 1)` | `-27 / 256` | `(30, 26)` | `1/2` | `2/2 Proved` | `12/12` (`6 + 6`) |
| `11B-2` | `(1, 3)` | `-27 / 256` | `(49, 45)` | `1/2` | `2/2 Proved` | `12/12` (`6 + 6`) |
| `11B-3` | `(4, 1)` | `-256 / 3125` | `(45, 40)` | `1/2` | `2/2 Proved` | `12/12` (`6 + 6`) |
| `11B-4` | `(3, 2)` | `+108 / 3125` | `(56, 51)` | `1/2` | `2/2 Proved` | `12/12` (`6 + 6`) |
| `11B-5` | `(5, 1)` | `-3125 / 46656` | `(63, 57)` | `1/2` | `2/2 Proved` | `12/12` (`6 + 6`) |

Programmatically computed first 6 `n = 0..5` terms of `G(n, 0; s, t = 0)` at `[s^0]` (summing to `pi^2 / 6`) and `[s^1]` (summing to `-zeta(3)`), from `--json`:
- `11B-1` (`(3, 1)`, `-27/256`):
  - `[s^0]`: `241/144, -21251/705600, 5261/3430350, -524009/5246841600, 1803359/246082898880, -1011049/1750585725504`
  - `[s^1]`: `-119/96, 9523/241920, -194939/99792000, 126023903/1017080064000, -941630227/105594705216000, 584664793/843934544538624`
- `11B-2` (`(1, 3)`, `-27/256`):
  - `[s^0]`: `239/144, -10877/705600, 510731/768398400, -10313/256512256, 316889303/111967718990400, -77567179/357119488002816`
  - `[s^1]`: `-1031/864, -18703/2016000, 8659169/16003008000, -1483397999/41022229248000, 334226264963/124918536270528000, -423675206467/2002523421367332864`
- `11B-3` (`(4, 1)`, `-256/3125`):
  - `[s^0]`: `5989/3600, -123191/6350400, 911447/1202401200, -26842403/703093996800, 2375507399/1094116078440000, -681969269/5137913889108000`
  - `[s^1]`: `-197/160, 549917/18144000, -74386607/63567504000, 3492487409/60339831552000, -22258412742767/6856968174376320000, 2699844065844031/13747909509252959040000`
- `11B-4` (`(3, 2)`, `+108/3125`):
  - `[s^0]`: `5899/3600, 39559/6350400, 1984639/21643221600, 698261849/378967664275200, 3649690727/85341054118320000, 19698511831/18255008048000724000`
  - `[s^1]`: `-115/96, -24721/6048000, -1645991/31783752000, -2840213791/2956651746048000, -891173147/41981437802304000, -1088342494117/2100375063913646520000`
- `11B-5` (`(5, 1)`, `-3125/46656`):
  - `[s^0]`: `5969/3600, -10399091/768398400, 5851876571/13647035001600, -14640604639/831528219614400, 913089193/1116937801980000, -52554144007/1287268124017075200`
  - `[s^1]`: `-5293/4320, 529973/22176000, -6893423093/9153720576000, 41816413750733/1371393634875264000, -1132179327717769/808700559367821120000, 231197921664382913111/3334997499636602733373440000`

### 4.2 Unproved Diagnostics and Verifier-Cap Obstructions (Lane 11B)

- **`9C-077` (rate `4/27`, `sum_{n>=1} (138n^2 - 102n + 21) / (n^2 (2n-1)^2 C(3n, n)) = 2*pi^2`)**: Exact rational Gosper search proves `9C-077(n + 1) - 12 * G_{6A3}(n, 0; a_0 = 1)` has no rational Gosper antidifference in `Q(n) / C(3n, n)`, confirming `9C-077` is not a 1-line Gosper shift of `6A-3`. No positive-slope degree `<= 12` shift-deformed WZ pair was found; status remains `Numeric` (not counted).
- **`9D-019` (rate `2/27`, `sum_{n>=1} 8^n (20n - 6) / (n^3 C(2n, n)^2 C(3n, n)) = pi^2`)**: Its Pochhammer kernel `(2/27)^n (1)_n^3 / ((1/2)_n (1/3)_n (2/3)_n)` requires `8^n` scaling. No positive-`(n, t)`-slope seed in the searched Gauss/Dixon/Watson/Whipple/Dougall box (`MAX_NK_DEGREE = 12`, `MAX_POLY_TERMS = 64`) yields `9D-019`; status remains `Numeric` (not counted).
- **Exact kernel-cap obstructions**:
  - `D5 (2, 3)` (rate `-108/3125`): exact WZ partner has `68 > MAX_POLY_TERMS = 64` terms in `crates/verify/src/deform_series.rs`.
  - `Dougall (3, 1, 1, 1)` (rate `27/64`) and `Dixon (4, 1, 1)` (rate `256/729`): exact positive-denominator WZ partners exist (`<= 60` terms), but `LC_k(p_{n0}/q_{n0}) -> 1` from above, violating the uniform geometric contraction ratio `< 1` required by `verify_shift_deformed_two_index_sum`.
  - `Dougall (4, 1, 1, 1)` (rate `16384/19683`): uniform contraction `deg_k(p) = 8 < deg_k(q) = 10` holds, but `p_{n0}` has `72 > MAX_POLY_TERMS = 64` terms.

---

## 5. Lane 11C — Higher-Order `p in {6, 7}` and Non-Unit `C(P*n, Q*n)` L0 Binomial Polylog-Cancellation & Obstruction Families

### 5.1 Generalized L0 Algebraic Curve and Differential Recurrence

On the rational curve `z(t) = t^Q (1 - t)^{P - Q}` with `gcd(P, Q) = 1`, `P > Q >= 1`, the logarithmic differential operator is:

$$\theta_z = z \frac{d}{dz} = \frac{t(1 - t)}{Q - P t} \frac{d}{dt}$$

For any primitive weight vector `w = (w_1, ..., w_k)` on shifts `j in {1, ..., k}`, Lane 11C constructs polynomials `V_1(t), ..., V_p(t) in Q[t]` and exact rational residues `C_2, ..., C_p in Q` satisfying two exact polynomial differential identities verified verbatim in `Q[t]` by `verify::verify_proof` (`L0Rule::PolyIdentity`, `PolyLimits::default()`, `max_degree = 24`):

1. **Base Beta-kernel identity (`s = 1`)**, with `K_1(t) = t\,V_1(t)` and initial condition `K_1(0) = 0` (`C_1 = 0`, no separate `V_0(t) = sum_j w_j (1 - t)^j` step):

$$\frac{d}{dt}\bigl(t\,V_1(t)\bigr) = \sum_{j=1}^{k} w_j\,t^{Q j - 1}(1 - t)^{(P - Q)j - 1}$$

2. **Differential lift recurrence (`s = 2, ..., p`)**, with `(t\,V_s(t))|_{t = 0} = 0` and intermediate cancellations `C_2 = ... = C_{p - 1} = 0` (plus `C_p = 0` for pure-rational laws):

$$Q\,(1 - t)\,\frac{d}{dt}\bigl(t\,V_s(t)\bigr) - Q\,C_s = (Q - P\,t)\,V_{s - 1}(t)$$

Equivalently, `(1 - t) * (V_s(t) + t * V_s'(t)) - C_s = ((Q - P * t) / Q) * V_{s - 1}(t)`. Evaluating at `t = 1` uniquely fixes the exact residue:

$$C_s = \frac{P - Q}{Q}\,V_{s - 1}(1) \qquad (s = 2, \dots, p)$$

**Exact verification scope**: The `80` L0 `PolyIdentity` certificates (`77` concrete univariate identities in `Q[t]` for `11C-1..8` + `3` symbolic identities in `Q[P, t, u]` and `Q[P]` for `11C-9`) establish these exact polynomial differential recurrences and algebraic residue cancellations for the cores `(V_s, C_s)`. Linking the polynomial cores `(V_s, C_s)` to the infinite binomial series

$$S_p(z) = \sum_{n \ge 1} \left(\sum_{j=1}^{k} w_j \binom{P n + j}{Q n}\right) \frac{z^n}{n^p}$$

relies on the classical Beta-integral / `ExactBinomialSeriesLiftCert` framework rather than a separate L0 infinite-series convergence proof inside Lane 11C.
All weight-0 Lambert log identities (`6B`) and unit-ratio `p <= 5` laws (`FC-MS` from Stages 2/4) are excluded by the Rejector.

### 5.2 Nine `EvidenceLevel::Proved` Independent Families

| ID | Kernel `C(P*n, Q*n)` | Curve `z(t)` | Proved Orders (`p`, mode, shifts) | Primitive Integer Weights `w` | Final `C_p` | `deg(V_p)` | L0 Steps | Mutations Rejected |
|---|---|---|---|---|---|---|---|---|
| `11C-1` | `C(3n, n)` | `t (1-t)^2` | `p=6` (`1`-log), `p=6` (pure-rat), `p=7` (`1`-log) | `p=6` (`1`-log): `[4743992274012, -1762170426888490, 79431504799144827, -1016873061943044843, 3836716176111969969]`; `p=6` pure-rat / `p=7` (`1`-log): `[15191819059499550650052, -14460367353124649953626790, 1322308544815364971993073085, -34142601685589199610234702605, 323825441705748418005268970535, -1012855432225612506627530981376]` | `268762022715918021/560560`; `0`; `81680009858283185791869065603/65345280` | `13, 16, 16` | `19` | `18/18` |
| `11C-2` | `C(4n, n)` | `t (1-t)^3` | `p=6` (`1`-log), `p=7` (`1`-log) | `p=6`: `[2188982748187058719446696, -1129618848813434249238888528, 71207533745670563210719000515, -1277488239084787478895436763564, 6760788236711844807889907048376]` (and 6-shift `p=7` in JSON) | `940030833954246364242403455602522743/4399779384000`; `p=7` exact in JSON | `18, 22` | `13` | `12/12` |
| `11C-3` | `C(5n, n)` | `t (1-t)^4` | `p=6` (`1`-log) | `[563403354477557983601130937749250, -372347840765871341638903435436871750, 30158772583512093244636574359375803125, -695874762378275302975111048366073105144, 4738406794954470255610022494700556463220]` | `179886460558976082580182889813725271137708639853/3324590630000640` | `23` | `6` | `6/6` |
| `11C-4` | `C(5n, 2n)` | `t^2 (1-t)^3` | `p=3` (`1`-log & pure-rat), `p=4` (`1`-log), `p=5` (`1`-log) | `p=3`: `[1, -42]`; `p=3` pure-rat & `p=4`: `[21766, -3825080, 104064961]`; `p=5`: `[5638891875386198, -3085978631148227416, 255305663338879942481, -5149500017316372980352]` | `727/40320`; `0`; `132649316903/1210809600`; `5473664692588186196526910139/563171761152000` | `8, 13, 13, 18` | `15` | `24/24` |
| `11C-5` | `C(7n, 2n)` | `t^2 (1-t)^5` | `p=3` (`1`-log), `p=4` (`1`-log) | `p=3`: `[3, -286]`; `p=4`: `[62664765, -24876057778, 1537011551808]` | `25577/720720`; `26676282492965051/130363833600` | `12, 19` | `7` | `12/12` |
| `11C-6` | `C(7n, 3n)` | `t^3 (1-t)^4` | `p=3` (`1`-log), `p=4` (`1`-log) | `p=3`: `[5, -858]`; `p=4`: `[7915925, -5616728502, 625204051980]` | `99877/9729720`; `139893267807209461/47517617347200` | `12, 19` | `7` | `12/12` |
| `11C-7` | `C(8n, 3n)` | `t^3 (1-t)^5` | `p=3` (`1`-log), `p=4` (`1`-log) | `p=3`: `[1, -286]`; `p=4`: `[1649882983, -1946822733856, 361234602696726]` | `3673/2522520`; `66724044695267442619/154127656267200` | `14, 22` | `7` | `12/12` |
| `11C-8` | `C(9n, 4n)` | `t^4 (1-t)^5` | `p=3` (`1`-log) | `[7, -4862]` | `3320497/1568286720` | `16` | `3` | `6/6` |
| `11C-9` | Universal `C(P*n, 2n)` (`Q = 2`) | `t^2 (1-t)^{P-2}` | Symbolic `P` (`p=3`) + `p=4` obstruction | `w(P) = (3, -2*(2P - 1)*(2P - 3))` | `C_2^{(1)}(P) = 1/(2(P-1))`, `C_2^{(2)}(P) = 3/(4(P-1)(2P-3)(2P-1))` | Symbolic in `Q[P, t, u]` | `3` | `6/6` |

Programmatically computed first 6 binomial sequence terms `C(P*n, Q*n)` (`n = 0..5`) for `11C-1..11C-8` and ratio sequence `C_2^{(1)}(P) / C_2^{(2)}(P)` for `11C-9` (`P = 5, 7, 9, 11, 13, 15`):
- `11C-1` (`C(3n, n)`): `1, 3, 15, 84, 495, 3003`
- `11C-2` (`C(4n, n)`): `1, 4, 28, 220, 1820, 15504`
- `11C-3` (`C(5n, n)`): `1, 5, 45, 455, 4845, 53130`
- `11C-4` (`C(5n, 2n)`): `1, 10, 210, 5005, 125970, 3268760`
- `11C-5` (`C(7n, 2n)`): `1, 21, 1001, 54264, 3108105, 183579396`
- `11C-6` (`C(7n, 3n)`): `1, 35, 3003, 293930, 30421755, 3247943160`
- `11C-7` (`C(8n, 3n)`): `1, 56, 8008, 1307504, 225792840, 40225345056`
- `11C-8` (`C(9n, 4n)`): `1, 126, 43758, 17383860, 7307872110, 3169870830126`
- `11C-9` (`Q = 2, p = 3` weight ratios at odd `P = 5..15`): `42, 286/3, 170, 266, 1150/3, 522`

### 5.3 Exact `Q = 2, p = 4` Degree-`<= 5` Polynomial Obstruction (`11C-9`)

For `Q = 2` and `p = 3`, `11C-9` proves in `Q[P, t, u]` and `Q[P]` (via `verify::verify_proof` `L0Rule::PolyIdentity`) the two symbolic Beta-integral residues `C_2^{(1)}(P) = 1/(2(P - 1))` and `C_2^{(2)}(P) = 3/(4(P - 1)(2P - 3)(2P - 1))` and their cancellation by the polynomial weight pair `w(P) = (3, -2(2P - 1)(2P - 3))` for all integers `P >= 3`.
In contrast, for `Q = 2` and `p = 4`, exact `BigRational` Lagrange interpolation of `(w_2(P), w_3(P))` (normalized to `w_1 = 1`) on the 6 odd values `P in {5, 7, 9, 11, 13, 15}` fails at `P = 17` with exact non-zero mismatches on both weights:
- `w_2(17)` actual: `-782060025417419703779924 / 276312426018273436419` (mismatch against degree-5 Lagrange prediction).
- `w_3(17)` actual: `230521923260921341596117235 / 184208284012182290946` (mismatch against degree-5 Lagrange prediction).

This excludes normalized polynomial weights `(w_2(P), w_3(P))` of degree `<= 5` in `P` for `C(P*n, 2n)` at `p = 4` (consistent with harmonic-number growth of `C_3(P)` across odd `P`; it does not rule out higher-degree polynomials or rational functions without further proof).

---

## 6. Verification and Reproduction Commands

Run formatting, workspace Clippy, unit tests, summary report, and full machine-readable JSON output:

```bash
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --offline -- -D warnings
cargo test --release --offline -p discover --bin track_b_stage11
cargo run --release --offline -p discover --bin track_b_stage11
cargo run --release --offline -p discover --bin track_b_stage11 -- --json
```
