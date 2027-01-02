# Stage 12.2: Track B Unqualified & End-to-End `Proved` L2 Discovery Surge

**Date**: 2027-01-02
**Binary**: [track_b_stage12.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_stage12.rs)
**Pure-Rust Kernel Updates**:
- [deform_series.rs](file:///data/user/GenesisDiscovery/crates/verify/src/deform_series.rs) (`MAX_POLY_TERMS: 64 -> 160`, `MAX_NK_DEGREE: 12 -> 18`, `MAX_GRID_DEGREE: 32 -> 56`)
- [parametric.rs](file:///data/user/GenesisDiscovery/crates/verify/src/pcf/parametric.rs) (`ParametricConvergenceCert::SeidelSternInverseSquare` + `adj(U)` positive-tail gauge limit check)
- [cmf_pcf.rs](file:///data/user/GenesisDiscovery/crates/verify/src/pcf/cmf_pcf.rs) (`SeidelSternInverseSquare` + positive-tail left-coboundary limit check)

---

## 1. Executive Summary (Measured Facts)

Stage 12.2 implements three orthogonal pure-Rust discovery lanes with independent verification in `crates/verify` (100% pure Rust, zero C dependencies, zero `.unwrap()`/`.expect()` across all modified files, zero `benchmarks/` references in `crates/discover/`).

- **Total headline `EvidenceLevel::Proved` independent families**: **`26`** (target: `>= 10`).
  - **Lane 12A** (Unqualified-corpus parabolic & shifted-factor non-Gauss PCF towers): **`10`** `Proved` independent families (`126/126` negative mutations rejected).
  - **Lane 12B** (Higher-complexity asymmetric & Catalan/Dirichlet-`chi_{-3}` 2D deformed WZ series): **`9`** `Proved` independent dual-verified families (`108/108` negative mutations rejected), plus **`1`** exact analytic obstruction diagnosis on positive-step `Dougall (4, 1, 1, 1)` (not counted in headline families).
  - **Lane 12C** (Universal symbolic-`P` non-unit binomial cancellation laws for `Q in {3, 4}` and higher coprime `(P, Q)` families): **`7`** `Proved` independent families across `69` independent `verify_proof` L0 `PolyIdentity` certificates (`96/96` negative mutations rejected).
- **Total negative mutations**: **`330/330` rejected (`100%`, `0` accepted)**.
- **Classical-Reduction Rejector (Stage 12 upgrade)**: **`10/10` self-tests passed**, `10` total logged rejections, exact `BigRational` arithmetic (zero `f64` acceptance). *Scope notes (post-Astra audit)*: `screen_binomial_family` takes caller-supplied `(family_key, p_mult, q_mult, power, is_symbolic_universal)` metadata and `screen_pcf` takes caller-supplied `p_check` points; equal-degree rate comparisons are exact at `{p_min + 1, p_min + 2}` plus rational non-identity rather than universal over all real `p >= p_min`.
- **Measured runtime & test checks** (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32`):
  - `cargo fmt --all -- --check`: passed (`0` diffs).
  - `cargo clippy --workspace --all-targets --offline -- -D warnings`: passed (`0` warnings).
  - `cargo test --release --offline -p verify`: **`192` passed, `0` failed** (`163` unit + `29` integration tests, including `enforces_stage12_resource_caps_exactly` and `verifies_and_rejects_seidel_stern_inverse_square_parabolic_pcf`).
  - `cargo test --release --offline -p discover --bin track_b_stage12`: **`4` passed, `0` failed** (`29.34 s`).
  - `cargo run --release --offline -p discover --bin track_b_stage12`: **`107.400 s`** wall time (`32` worker threads; `--json` run `109.296 s`: Lane 12A `3.402 s`, Lane 12B `87.12 s` cumulative, Lane 12C `22.172 s`).

---

## 2. Pure-Rust Trusted Kernel Updates (`crates/verify`)

All kernel changes preserve de Bruijn separation, exact `BigRational` arithmetic, and zero soundness loosening:

1. **2D WZ Resource-Cap Bump ([deform_series.rs](file:///data/user/GenesisDiscovery/crates/verify/src/deform_series.rs))**:
   - Raised `MAX_POLY_TERMS` from `64` to `160`, `MAX_NK_DEGREE` from `12` to `18`, and `MAX_GRID_DEGREE` from `32` to `56`.
   - Every algebraic identity, polydisc pole-exclusion, uniform tail majorant, and growing-disc Cauchy check remains unchanged.
   - Added unit test `enforces_stage12_resource_caps_exactly` verifying acceptance at the raised caps and exact rejection at `161` terms and degree `19`.
2. **Parabolic Seidel–Stern Convergence & Positive-Tail Gauge Preservation ([parametric.rs](file:///data/user/GenesisDiscovery/crates/verify/src/pcf/parametric.rs), [cmf_pcf.rs](file:///data/user/GenesisDiscovery/crates/verify/src/pcf/cmf_pcf.rs))**:
   - Added `ParametricConvergenceCert::SeidelSternInverseSquare { n0, eps, p_weight }` certifying positive-term parabolic PCFs ($a(n,p) > 0, b(n,p) > 0$ for all $n \ge n_0, p \ge p_{\min}$) via the exact bivariate nonnegativity certificate
     $$(n + w_p p)^2 b(n,p) b(n-1,p) - \varepsilon\, a(n,p) \ge 0$$
     with $w_p \ge 0$, $\varepsilon > 0$ (which implies $\sum_{n \ge n_0} \sqrt{b(n,p)b(n-1,p)/a(n,p)} = +\infty$ by the Seidel–Stern theorem), plus exact univariate prefix continuant nonvanishing and same-sign verification on $Q_{n_0-1}(p), Q_{n_0-2}(p)$.
   - Extended `verify_gauge_limit_preserved` and `verify_left_coboundary_limit_preserved` (`mobius[1][0] == 0`) with an exact $\operatorname{adj}(U)$ positive-entry convex-combination check for positive-term source tails.
   - Added positive and 6-mutation negative tests in `verifies_and_rejects_seidel_stern_inverse_square_parabolic_pcf`.

---

## 3. Built-In Classical-Reduction Rejector (Stage 12 Upgrade)

`ClassicalReductionRejector` inspects certificate structures in exact `BigRational` arithmetic (zero `f64` acceptance) and deduplicates against `TrackBRegistry` (`800` tail keys) and Stages 2–11 (`6C` `8,800` tail keys, `6A-1..4`, Row 138, `11B-1..5`, `FC-MS`, `11C-1..9`). For binomial families, metadata `(family_key, p_mult, q_mult, power, is_symbolic_universal)` is passed by the caller.

**Stage 12 upgrade to `screen_pcf`**: For parabolic towers ($L_0 = \infty$ or $L_0 = -1/4$), `screen_pcf` requires strict exact `BigRational` improvement in either $L(p)$ or the sub-exponential polynomial rate tuple $(2\deg_n(b) - \deg_n(a),\; \operatorname{lc}_n(b)^2/\operatorname{lc}_n(a))$ evaluated at `{p_min + 1, p_min + 2}` (with rational non-identity check; not a universal proof over all real $p \ge p_{\min}$).

| Self-Test ID | Target Failure Class | Result |
| :--- | :--- | :--- |
| `ST1_stride3_contraction` | `stride = 3 > 1` classical contraction | Rejected |
| `ST2_g_scaling_equivalence` | $g(n)$ equivalence scaling of known PCF | Rejected |
| `ST3_telescoping_euler` | Telescoping Euler factor $\gcd(u(n), v(n+1)) = n + 4/5$ | Rejected |
| `ST4_reducible_3x3_cmf` | Reducible block-triangular $3\times 3$ CMF lift | Rejected |
| `ST5_classical_2F1_anchor` | Reduced Euler ratio $\deg_n \le 1$ ($_{2}F_1$ Gauss CF in Cohen `2607.06581`) | Rejected |
| `ST6_rational_gosper` | Rational-evaluating 1-line Gosper telescope | Rejected |
| `ST7_regrouping_D4_2_2` | Exact 2-step regrouping $F(2n, k)$ via $P(n+1/2), Q(n+1/2)$ GCD | Rejected |
| `ST8_weight0_6B` | Weight-0 Lambert log identity (`6B` classical corollary) | Rejected |
| `ST9_stage11_known_5_2` | Duplicate of Stage 11 binomial catalog `11C (5, 2)` | Rejected |
| `ST10_parabolic_non_accelerating` | Parabolic tower without strict `(2*deg_b - deg_a, lc(b)^2/lc(a))` gain (`4 -> 4`) | Rejected |

---

## 4. Lane 12A — Unqualified-Corpus Parabolic & Shifted-Factor Parametric PCF Towers

**Headline count**: **`10`** independent `Proved` families (`126/126` mutations rejected).
**Verifiers**: `verify_parametric_pcf` (`BauerMuir` and `MatrixGauge` with `SeidelSternInverseSquare`) and `verify_coboundary_parametric_pcf` (`stride = 1` dense non-Bauer-Muir coboundary).

### 4.1 Sublane 12A-i: Alternating Hurwitz–Lerch $s = 2$ and $s = 3$ Towers (`12A-1..5`)

For $p^2 \sum_{k \ge 0} (-1)^k / (q k + p)^2$ ($q \in \{1, 2, 3, 4\}$), each family `12A-1..4` is **triple-verified**:
1. **Parametric Depth-1 `BauerMuir`** over all real $p \ge p_{\min} = q + 1$ with constant Casoratian $\phi_1 = -4 q^4$, boosting $\operatorname{lc}_n(b)^2 / \operatorname{lc}_n(a): 4 \to 36$ ($9\times$ exact `BigRational` boost).
2. **`stride = 1` dense non-Bauer-Muir `CoboundaryParametricPcfCert`** over all real $p \ge q + 1$.
3. **Concrete $p = 1$ Depth-1..4 `BauerMuir` tower**, with constant Casoratians $\phi_d = -4 d^4 q^4$ ($d = 1, 2, 3, 4$), boosting $\operatorname{lc}_n(b)^2 / \operatorname{lc}_n(a): 4 \to 36 \to 100 \to 196 \to 324$ ($81\times$ exact `BigRational` boost).

*Shift-structure disclosure*:
- For `12A-1` ($q = 1$), integer shifts $p \mapsto p + 1$ correspond to index shifts $n \mapsto n + 1$ of $\eta(2) = \zeta(2)/2$; the certificate holds over all continuous real $p \ge 2$.
- For `12A-2..4` ($q \in \{2, 3, 4\}$), $p \mapsto p + q$ shifts $n \mapsto n + 1$, whereas distinct residue classes $p \bmod q$ are genuinely distinct parametric families (for example, at $q = 2$, $p = 1$ gives Catalan's constant $G$ while $p = 2$ gives $\eta(2)$).
- *Degree-cap note*: At parametric Depth 2, the prefix product `tgt_ak * phi_k_prev` reaches $\deg_p = 24 > \text{MAX\_BIV\_DEGREE} = 16$, so parametric verification stops at Depth 1 while $p = 1$ ($\deg_p = 0$) verifies through Depth 4.
- *Apéry–Hurwitz $\zeta(2, p)$ note*: The Stieltjes J-fraction for $\zeta(2, p) = \sum_{k \ge 0} 1/(k+p)^2$ admits the constant-in-$n$ Bauer–Muir shift $w_1(n,p) = n^2 - 2pn + 2p^2$ ($\phi_1 = -4p^4$, boosting $4(2p-1)^2 \to 4(2p+1)^2$), but its `EulerDirect` source has $a_0(n,p) = -(n-1+p)^4 < 0$ ($L_0 = -1/4$), outside positive-term `SeidelSternInverseSquare`. Anchored to positive-term `EulerDirect`, `12A-1` verifies the alternating companion $\eta(2, p)$ (which equals $\zeta(2)/2$ at $p = 1$).

| ID | Target Function | $p_{\min}$ | Verified Boost ($\operatorname{lc}_n(b)^2/\operatorname{lc}_n(a)$) | Depth-1 $\phi_1$ | First 6 $a_n$ at $p_{\min}$ (Depth 1) | First 6 $b_n$ at $p_{\min}$ (Depth 1) | $N=20$ Digits (Euler $\to$ Final) | Mut. Rej. |
| :--- | :--- | :---: | :--- | :---: | :--- | :--- | :---: | :---: |
| `12A-1` | $p^2 \sum (-1)^k/(k+p)^2$ | $2$ | $4 \to 36$ (param), $4 \to 324$ ($p=1$ D4) | $-4$ | `-32, -16, 2592, 256, 625, 1296` | `14, 536, 21, 27, 33, 39` | $2.41 \to 4.50$ ($p=1$: $2.97 \to 5.10$) | `18/18` |
| `12A-2` | $p^2 \sum (-1)^k/(2k+p)^2$ | $3$ | $4 \to 36$ (param), $4 \to 324$ ($p=1$ D4) | $-64$ | `-199, -576, 124375, 2401, 6561, 14641` | `38, 10227, 72, 96, 120, 144` | $2.64 \to 4.75$ ($p=1$: $3.55 \to 5.70$) | `18/18` |
| `12A-3` | $p^2 \sum (-1)^k/(3k+p)^2$ | $4$ | $4 \to 36$ (param), $4 \to 324$ ($p=1$ D4) | $-324$ | `-756, -5184, 1815156, 10000, 28561, 65536` | `74, 79164, 153, 207, 261, 315` | $2.73 \to 4.85$ ($p=1$: $3.90 \to 6.05$) | `18/18` |
| `12A-4` | $p^2 \sum (-1)^k/(4k+p)^2$ | $5$ | $4 \to 36$ (param), $4 \to 324$ ($p=1$ D4) | $-1024$ | `-2099, -25600, 13771539, 28561, 83521, 194481` | `122, 370907, 264, 360, 456, 552` | $2.79 \to 4.91$ ($p=1$: $4.14 \to 6.30$) | `18/18` |
| `12A-5` | $\sum (-1)^k/(qk+1)^3$, $q \in \{1..4\}$ | $1$ | $9 \to 49$ (cleared `MatrixGauge`) | $\hat{\phi}(n)$ deg 2 | $q=1$: `-151/16, -575/16, 818420, 1025721225, ...` | $q=1$: `45/4, 1053/4, 35415, 149769, ...` | Exact `MatrixGauge` (`q=1..4`) | `24/24` |

*Scope note for `12A-5`*: At symbolic $p$, the cleared `MatrixGauge` tail fits $\max\deg = (16, 16) \le 16$, while the prefix boundary $P_{\text{target}}(3) U(3)$ reaches $\deg_p = 27 > \text{MAX\_BIV\_DEGREE} = 16$. All 4 concrete $p = 1$ instances ($\eta(3), \beta(3) = \pi^3/32, L_3(3), L_4(3)$) verify at `EvidenceLevel::Proved`.

### 4.2 Sublane 12A-ii: Non-Gauss $_{3}F_2$ Parametric Parabolic Bauer–Muir Towers (`12A-6..10`)

All five families are non-Gauss $_{3}F_2(-1)$ series whose reduced Euler ratio has $\deg_n = (2, 2)$ (distinct from `6C-1..3`, and genuinely parametric in $p$ rather than an integer index shift $n \mapsto n + p$). *Post-audit note*: [STAGE12_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE12_L2_AUDIT.md) subsequently downgraded `12A-1..4` (Cohen `CF 6.12.1`) and `12A-6..8` (Cohen `CF 6.10.42`) to `Known` (`0` novelty credit); only `12A-5`, `12A-9`, and `12A-10` remain unqualified `L2-Confirmed`.

| ID | Non-Gauss $_{3}F_2$ Target | $p_{\min}$ | Verified Depth | $\operatorname{lc}_n(b)^2/\operatorname{lc}_n(a)$ | Depth-1 $\phi_1(p)$ | Depth-2 $\phi_2(p)$ | Final Tail $b(n,p)$ | $N=20$ Digits | Mut. Rej. |
| :--- | :--- | :---: | :--- | :---: | :--- | :--- | :--- | :---: | :---: |
| `12A-6` | ${}_3F_2(1, \tfrac{1}{2}, p; \tfrac{3}{2}, p+1; -1)$ | $5$ | Depth 1 & 2 | $4 \to 36 \to 100$ | $4p^2 - 4p - 15$ | $16p^2 - 16p - 252$ | $20n + 10p - 45$ | $2.64 \to 4.71$ | `6/6` |
| `12A-7` | ${}_3F_2(1, \tfrac{1}{3}, p; \tfrac{4}{3}, p+1; -1)$ | $5$ | Depth 1 & 2 | $4 \to 36 \to 100$ | $9p^2 - 6p - 35$ | $36p^2 - 24p - 572$ | $30n + 15p - 70$ | $2.81 \to 4.89$ | `6/6` |
| `12A-8` | ${}_3F_2(1, \tfrac{1}{4}, p; \tfrac{5}{4}, p+1; -1)$ | $5$ | Depth 1 (Depth 2 not verified) | $4 \to 36$ | $16p^2 - 8p - 63$ | not verified | $24n + 12p - 33$ | $2.93 \to 5.01$ | `6/6` |
| `12A-9` | ${}_3F_2(1, \tfrac{1}{2}, p; \tfrac{5}{2}, p+2; -1)$ | $7$ | Depth 1 & 2 | $16 \to 64 \to 144$ | $8p^2 - 8p - 70$ | $24p^2 - 24p - 594$ | $24n + 12p - 42$ | $4.24 \to 8.30$ | `6/6` |
| `12A-10` | ${}_3F_2(1, p, p+1; p+2, p+3; -1)$ | $1$ | Depth 1 (Depth 2 not verified) | $16 \to 64$ | $-16$ | not verified | $8n + 8p - 4$ | $4.63 \to 8.70$ | `6/6` |

---

## 5. Lane 12B — Higher-Complexity Asymmetric & Catalan/Dirichlet-`chi_{-3}` 2D Deformed WZ Series

**Headline count**: **`9`** independent `Proved` families (`108/108` mutations rejected), plus **`1`** exact analytic obstruction report (`Dougall (4, 1, 1, 1)`, not counted in headline).

**Exact verified scope (verbatim)**:
- Every headline family `12B-1..9` is **dual-verified** at `EvidenceLevel::Proved` by:
  1. `verify_two_index_deformed_sum`: exact infinite-sum equality $\sum_{n \ge 0} G(n, 0; s, t) = \sum_{k \ge 0} F(0, k; s, t)$ in the truncated bivariate ring $\mathbb{R}[s, t]/(s^5, t^4)$ around $(s, t) = (0, 0)$ with uniform geometric $n$-majorant and uniform Raabe $k$-majorant ($\alpha = 3/2$).
  2. `verify_shift_deformed_two_index_sum`: exact shifted-parameter equality $[s^a] \sum_{n \ge 0} G(n, s) = [s^a] \sum_{k \ge 0} F(0, k + s)$ for all orders $a \in \{1, 2, 3, 4\}$ with growing-disc Cauchy estimate ($s^0$ excluded by the shift-deformed verifier; covered by `verify_two_index_deformed_sum`).

All nine families use the shifted asymmetric Pochhammer kernel
$$F_{c_1, c_2}^{(\delta, a_0)}(n, k; s, t) = \frac{(-1)^{c_2 n}\,(1 - \delta - s)_{c_1 n}\,(1 + \delta + s)_{c_2 n}}{(k + a_0 + t)_{(c_1 + c_2)n + 1}\,(k + a_0 + t + c_2 n + \delta + s)}$$
where:
- `12B-1..5` ($\delta = 0, a_0 = 1$) prove previously blocked `D5 (2, 3)` (`68 > 64` terms) and higher primitive kernels `D6 (1, 5)` (`121` terms, distinct from Stage 11's `11B-5 D6 (5, 1)`), `D7 (6, 1)`, `D7 (5, 2)`, and `D7 (4, 3)`.
- `12B-6..7` ($\delta = 1/2, a_0 = 1/4$) change the Pochhammer arguments to $(1/2 - s)_{c_1 n}(3/2 + s)_{c_2 n}$ (genuinely non-equivalent to $\delta = 0$, not a $k$-shift), yielding the **single-kernel Catalan boundary** $F(0, k + t; 0) = \frac{1}{(k + 1/4 + t)(k + 3/4 + t)}$ where $\pi^2$ cancels identically: $[t^0] = 2\pi$, $[t^1] = -32 G$, $[t^2] = 4\pi^3$, $[t^3] = -512 \beta(4)$.
- `12B-8..9` ($\delta = 1/3, a_0 = 1/3$) change the Pochhammer arguments to $(2/3 - s)_{c_1 n}(4/3 + s)_{c_2 n}$, yielding the **single-kernel Dirichlet-$\chi_{-3}$ boundary** $F(0, k + t; 0) = \frac{1}{(k + 1/3 + t)(k + 2/3 + t)}$ where $\pi^2$ cancels identically: $[t^0] = \pi\sqrt{3}$, $[t^1] = -27 L(2, \chi_{-3})$, $[t^2] = 81 L(3, \chi_{-3})$, $[t^3] = -243 L(4, \chi_{-3})$.

| ID | Kernel $(c_1, c_2)$ | $(\delta, a_0)$ | Rate | Boundary Target (`[t^1]` / `[s^0]`) | `cert_num` / `cert_den` Terms | First 3 Terms of $G(n, 0; s=0)$ (`12B-1..5`) or Shifted $[s^1] G(n, s)$ (`12B-6..9`) | Mut. Rej. |
| :--- | :---: | :---: | :---: | :--- | :---: | :--- | :---: |
| `12B-1` | `D5 (2, 3)` | $(0, 1)$ | $-108/3125$ | Hurwitz $\zeta(m, 1)$ (unblocked from Stage 11) | `68 / 63` | `5939/3600, -30833/6350400, 8889247/129859329600` | `12/12` |
| `12B-2` | `D6 (1, 5)` | $(0, 1)$ | $-3125/46656$ | Hurwitz $\zeta(m, 1)$ (distinct from `11B-5 (5,1)`) | `121 / 115` | `2969/1800, -1776659/384199200, 17740922687/150117385017600` | `12/12` |
| `12B-3` | `D7 (6, 1)` | $(0, 1)$ | $-46656/823543$ | Hurwitz $\zeta(m, 1)$ | `84 / 77` | `291881/176400, -1295611379/129859329600, 1831265081/6890321168640` | `12/12` |
| `12B-4` | `D7 (5, 2)` | $(0, 1)$ | $+12500/823543$ | Hurwitz $\zeta(m, 1)$ | `99 / 92` | `289781/176400, 281864521/129859329600, 5294870327/378967664275200` | `12/12` |
| `12B-5` | `D7 (4, 3)` | $(0, 1)$ | $-6912/823543$ | Hurwitz $\zeta(m, 1)$ | `115 / 108` | `290341/176400, -128993927/129859329600, 142430417/42107518252800` | `12/12` |
| `12B-6` | `D3 (2, 1)` | $(1/2, 1/4)$ | $-4/27$ | **Catalan**: $[t^1] = -32 G$, $[t^3] = -512 \beta(4)$ | `18 / 15` | `-62896/2025, 374793344/193849929, -509405320963072/2465795328121125` | `12/12` |
| `12B-7` | `D5 (2, 3)` | $(1/2, 1/4)$ | $-108/3125$ | **Catalan**: $[t^1] = -32 G$, $[t^3] = -512 \beta(4)$ | `68 / 63` | `-17378835506224/586396035225, 10858848818153316336128/32558032864336035931875, ...` | `12/12` |
| `12B-8` | `D4 (3, 1)` | $(1/3, 1/3)$ | $-27/256$ | **Dirichlet $\chi_{-3}$**: $[t^1] = -27 L(2, \chi_{-3})$ | `30 / 26` | `-86049/3920, 38663920809/42091329280, -9138978175304907/135073330552160000` | `12/12` |
| `12B-9` | `D5 (3, 2)` | $(1/3, 1/3)$ | $+108/3125$ | **Dirichlet $\chi_{-3}$**: $[t^1] = -27 L(2, \chi_{-3})$ | `56 / 51` | `-1974447/94640, -3285469085553/14468894440000, ...` | `12/12` |

### 5.1 Honest Obstruction Diagnosis: Positive-Step `Dougall (4, 1, 1, 1)` (`+16384/19683`, NOT Counted in Headline)

With `MAX_POLY_TERMS = 160`, the reduced `Dougall (4, 1, 1, 1)` certificate at $(1, 1/2, 1/2, 1/2)$ (`p_n0`: `72` terms, `q_n0`: `77` terms, `cert_num0`: `36` terms, `cert_den0`: `44` terms) now passes the resource caps, the exact cleared WZ identity check, and the pole-exclusion checks inside `verify_shift_deformed_two_index_sum`. However, `verify_shift_deformed_two_index_sum` **soundly rejects** it at `uniform tail majorant check failed: geometric majorant fails at monomial n^0 k^1`.

**Exact mathematical cause**: Because positive-step `Dougall (4, 1, 1, 1)` satisfies $F(n, k) > 0$ and $\sum_{k \ge 0} F(n, k) = 1$ for every $n \ge 0$, its mass concentrates along the saddle ray $k / n \approx 0.24$, where $F(n, x n)^{1/n} \to 1$ and $|P_n(n, x n)/Q_n(n, x n)|$ peaks at $1.22546 > 1$ (and at $k^1$, $(16384/19683) \cdot (9/7) = 1.0702 > 1$). Therefore, **no uniform-in-$k$ `TailMajorant::Geometric` exists** for positive-step `Dougall (4, 1, 1, 1)`. Proving its $s^1..s^4$ infinite-sum lift requires a future saddle/Cauchy boundary rule rather than loosening `TailMajorant::Geometric`.

---

## 6. Lane 12C — Universal Symbolic-`P` Non-Unit Binomial Cancellation Laws (`Q in {3, 4}`) & Higher Coprime `(P, Q)` Families

**Headline count**: **`7`** independent `Proved` families (`69` L0 `PolyIdentity` certificates in `verify::verify_proof`, `96/96` mutations rejected).

**Exact verified scope (verbatim)**:
- Every `verify_proof` certificate in Lane 12C proves the exact **Beta-differential polynomial recurrence** for $(V_s, C_s)$ in $\mathbb{Q}[t]$ (or $\mathbb{Q}[P, t, u]$ and $\mathbb{Q}[P]$ for `12C-1..2`):
  $$(t V_1(t))' = \sum_j w_j\, t^{Q j - 1} (1 - t)^{(P - Q) j - 1}, \qquad Q (1 - t) (t V_s(t))' - Q C_s = (Q - P t)\, V_{s-1}(t), \qquad C_s = \frac{P - Q}{Q}\, V_{s-1}(1).$$
- Linking these exact polynomial cores to convergent polylogarithm series $\sum_{n \ge 1} \binom{P n + j}{Q n} z^n / n^p$ on $z(t) = t^Q (1 - t)^{P - Q}$ uses the classical Beta-integral / `ExactBinomialSeriesLiftCert` framework (`verify::fuss_catalan`).

### 6.1 Universal Symbolic-`P` Laws for `Q = 3` and `Q = 4` & Degree-5 `p = 4` Obstructions (`12C-1..2`)

| ID | Kernel Class | Universal Symbolic-$P$ $p = 3$ Cancellation Weight $w_Q(P)$ (`verify_proof` L0 `PolyIdentity`) | Exact Symbolic Residues $C_2^{(1)}(P), C_2^{(2)}(P)$ | First 6 Ratios $C_2^{(1)}/C_2^{(2)}$ | $p = 4$ Degree-$\le 5$ Lagrange Obstruction (`BigRational`) | L0 / Mut. |
| :--- | :--- | :--- | :--- | :--- | :--- | :---: |
| `12C-1` | $\binom{P n}{3 n}$ ($Q = 3$) | $w_3(P) = \bigl(15,\; -2(2P-5)(2P-3)(2P-1)\bigr)$ | $C_2^{(1)} = \frac{2}{3(P-2)(P-1)}$, $C_2^{(2)} = \frac{5}{(P-2)(P-1)(2P-5)(2P-3)(2P-1)}$ | `858/5, 286, 646, 4522/5, 1610, 2070` | Interpolated on $P \in \{7,8,10,11,13,14\}$; both $w_2(16)$ and $w_3(16)$ mismatch exact prediction | `3` / `6/6` |
| `12C-2` | $\binom{P n}{4 n}$ ($Q = 4$) | $w_4(P) = \bigl(105,\; -2(2P-7)(2P-5)(2P-3)(2P-1)\bigr)$ | $C_2^{(1)} = \frac{3}{2(P-3)(P-2)(P-1)}$, $C_2^{(2)} = \frac{315}{4(P-3)(P-2)(P-1)(2P-7)(2P-5)(2P-3)(2P-1)}$ | `4862/7, 1938, 4370, 60030/7, 534006/35, 25234` | Interpolated on $P \in \{9,11,13,15,17,19\}$; both $w_2(21)$ and $w_3(21)$ mismatch exact prediction | `3` / `6/6` |

### 6.2 Five New Coprime Concrete Higher-Order `(P, Q)` Families (`12C-3..7`)

Deduplicated against `FC-MS` and Stage 11's `11C-1..9` (`(5,2), (5,3), (7,2), (7,3), (7,4), (8,3), (9,4)` plus symbolic `Q = 2`), Stage 12 adds `(8,5), (9,2), (10,3), (11,2), (11,3)`. *(Symmetry disclosure: $\binom{8n}{5n} = \binom{8n}{3n}$ identically, so `12C-3` is the $t \leftrightarrow 1-t$ symmetry partner of `11C-7`; see [STAGE12_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE12_L2_AUDIT.md) for extension-only accounting covering `p = 4` pure-rational, `p = 5`, and `p = 6`.)*

| ID | Kernel & Curve $z(t)$ | First 6 $\binom{P n}{Q n}$ | Orders Verified ($p$, pure-rational flag) | Max $\deg V_p$ | L0 Certs | Mut. Rej. |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| `12C-3` | $\binom{8n}{5n}$, $t^5(1-t)^3$ | `1, 56, 8008, 1307504, 225792840, 40225345056` | $p = 4$ (std + pure-rat $C_4=0$), $p = 5$, **$p = 6$** | $38$ ($p=6$) | `19` | `24/24` |
| `12C-4` | $\binom{9n}{2n}$, $t^2(1-t)^7$ | `1, 36, 3060, 296010, 30260340, 3190187286` | $p = 4$ (std + pure-rat $C_4=0$), $p = 5$ | $34$ ($p=5$) | `13` | `18/18` |
| `12C-5` | $\binom{10n}{3n}$, $t^3(1-t)^7$ | `1, 120, 38760, 14307150, 5586853480, 2250829575120` | $p = 4$, $p = 5$ | $38$ ($p=5$) | `9` | `12/12` |
| `12C-6` | $\binom{11n}{2n}$, $t^2(1-t)^9$ | `1, 55, 7315, 1107568, 177232627, 29248649430` | $p = 4$ (std + pure-rat $C_4=0$), $p = 5$ | $42$ ($p=5$) | `13` | `18/18` |
| `12C-7` | $\binom{11n}{3n}$, $t^3(1-t)^8$ | `1, 165, 74613, 38567100, 21090682613, 11899700525790` | $p = 4$, $p = 5$ | $42$ ($p=5$) | `9` | `12/12` |

*(Note: `(11, 2)` at $p = 6$ has $\deg V_6 = 53$ and exceeds `expr::parse`'s untouched `20,000`-byte input DoS cap when serialized as a rational polynomial; `p = 6` is instead verified on `(8, 5)` at $\deg V_6 = 38$, staying strictly within every existing verifier limit.)*

---

## 7. Open Questions & Future Proposals (Separated from Facts)

- **Literature check**: Post-Stage-12.3 audit ([STAGE12_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE12_L2_AUDIT.md)) downgraded `12A-1..4` and `12A-6..8` to `Known` (`0` novelty credit), leaving `3` unqualified `L2-Confirmed` (`12A-5`, `12A-9`, `12A-10`) and `16` corpus-qualified `L2-Confirmed` (`12B-1..9`, `12C-1..7`).
- **Proposal (future verifier work)**:
  1. Adding a saddle/Cauchy boundary rule in `crates/verify/src/deform_series.rs` (for non-monotone positive-sum kernels where $\sum_{k \ge 0} F(n, k) = 1$) would unlock end-to-end infinite-sum verification of positive-step `Dougall (4, 1, 1, 1)` (`+16384/19683`).
  2. Raising `MAX_BIV_DEGREE` above `16` (or factoring prefix products in `verify_parametric_pcf`) and logging exact `apply_const_n_bauer_muir` failure reasons would clarify Depth-2 verification for `12A-8` and `12A-10` and symbolic-$p$ `MatrixGauge` for `12A-5`.
