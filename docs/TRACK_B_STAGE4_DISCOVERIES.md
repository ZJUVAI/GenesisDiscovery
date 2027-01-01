# Track B Stage 4 Discoveries: Higher-Order Deformed Series and Multi-Parameter PCFs

Audit date: `2027-01-01`.
Scope: Milestone M4 Stage 4 discovery engine in [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs).
All proof certificates pass pure-Rust verification in `crates/verify/` with zero C dependencies and zero `.unwrap()` or `.expect()` calls.
All deduplication checks run against `TrackBRegistry` (`1,359` series records, `155` basis pivots, `429` canonical $p = 2$ lift laws, `32` PCF reference classes).

This report keeps verified facts, external analytic hypotheses, heuristic numerical cross-checks, obstructions, and literature status strictly separate.
Evidence levels are never merged.
No novelty claim is made in this report; Section 5 records the 47-query `Gemini Helium (High)` prior-art audit and its honest priority verdicts.

---

## 1. Executive Summary

| Target | Pure-Rust Verifier | Verified Certificates | Tested Negative Mutations Rejected | Evidence Level | Registry Deduplication | Literature Status |
|---|---|---|---|---|---|---|
| **4.1A — Genuine 2-Index `(n, k)` Deformed WZ Families** | [deform_series.rs](../crates/verify/src/deform_series.rs) | **18** `DeformedWzCert` (`9` 2D pairs across both `TailAxis::N` and `TailAxis::K`), **61** `DeformedHarmonicGoal` over $\mathbb{Q}[s, t]/(s^4, t^3)$ and $\mathbb{Q}[s, t]/(s^5, t^3)$ | **151 / 151** (0 accepted) | **`proved`** (under `verify::deform_series` truncated polydisc profile; full 2D sum equality is an external analytic derivation, see §2.1) | Bivariate 2D deformed WZ pairs outside single-harmonic V7 grammar; 4.1A-4 is the exact 2-step regrouping of 4.1A-1 | `known` (boundary/method) / `known method, exact-form priority unresolved` (exact $(s,t)$ WZ certs; see §5.1) |
| **4.1B — Order-4 Terminal-Decay Telescoping** | [deform_series.rs](../crates/verify/src/deform_series.rs) | **3** `DeformedWzCert`, **15** `DeformedHarmonicGoal` with `TelescopingNegativeInitialG` on `TailAxis::K` over $\mathbb{Q}[s, t]/(s^4, t^3)$ | **48 / 48** (45 per-goal + 3 targeted traps: missing terminal decay, `ratio >= 1`, tight `ratio`; 0 accepted) | **`proved`** (under `verify::deform_series` polydisc profile) | Weight-3 and weight-4 mixed harmonic families outside V7 grammar | `known method, exact-form priority unresolved` (see §5.1) |
| **4.2A — Universal Symbolic-$j$ Fuss–Catalan Law** | [checker.rs](../crates/verify/src/checker.rs) (`verify_proof`) and [fuss_catalan.rs](../crates/verify/src/fuss_catalan.rs) | **5** L0 `verify_proof` expanded-identity certs in $\mathbb{Q}[j, t, u]$ ($d \in \{1..4\}$ diff. identity + $p=3$ cancellation), **44** exact residue checks ($d \in \{1..4\}, j \in 2..=12$), **22** `MultiShiftLiftCert` ($p \in \{3, 4\}, j \in 2..=12$) + **22** $10^{-24}$ interval checks | **115 / 115** (5 L0 + 110 lift; 0 accepted) | **`proved`** (L0 kernel for the 5 expanded polynomial identities only); **`checked`** (endpoint evaluations, residue checks, `MultiShiftLiftCert`, and interval checks) | Strictly outside Stage 1 $p = 2$ lift catalog (`429` canonical laws) | $C_2$: `known`; $C_3/C_2, C_4^{(1)}$: `known method, exact-form priority unresolved`; $p=4, m=1$ $w(j)$: `unresolved` (see §5.2) |
| **4.2B — Iterated Bauer–Muir Parametric PCFs** | [parametric.rs](../crates/verify/src/pcf/parametric.rs) | **14** accelerated parametric PCFs (from `12,376` modifiers across `14` certified Euler sources + `2` documented `EulerDirect` obstructions) across all real $p \ge 2$ | **56 / 56** (4 per survivor; 0 accepted) | **`proved`** (under `verify::pcf::parametric` profile for Euler-series equivalence over all real $p \ge 2$); **`numeric`** ($N=20$ gains at 4 sampled $p$ values) | **56 / 56** exact-key lookups ($p \in \{2, 3, 5, 10\}$) returned `no_match_within_bounds` against `TrackBRegistry` (**label-restricted**, see §4.2) | `known method, exact-form priority unresolved` across 4B-1..4B-4 (full PDF of Cohen `2607.06581` unindexed; see §5.3) |

Total negative mutations tested across all targets: **370 / 370 rejected (0 accepted)**.

---

## 2. Target 4.1 — Higher-Order Genuine 2D Deformed WZ Harmonic Identities

A *bivariate deformed WZ pair* is a pair of hypergeometric terms $(F(n, k; s, t), G(n, k; s, t))$ over the exact truncated power-series ring $\mathbb{Q}[s, t]/(s^{M+1}, t^{N+1})$ that satisfies the discrete telescoping equation:

$$F(n + 1, k; s, t) - F(n, k; s, t) = G(n, k + 1; s, t) - G(n, k; s, t).$$

In Stage 2, Subfamilies 3A–3C used 1D telescoping ($p_n = 2 q_n$).
In Stage 4, Part 4.1A constructs and verifies **genuine 2-index `(n, k)`** pairs where both shift ratios $p_n / q_n$ and $p_k / q_k$ depend non-trivially on $n$, $k$, $s$, and $t$.

### 2.1 Part 4.1A — Verified Genuine 2D Two-Parameter Deformed WZ Families

Each family below is certified by `verify::deform_series::verify_deformed_wz` on **both** summation axes:
- `TailAxis::N` with `TailMajorant::Geometric` starting at $n = 2$ (limiting ratios $\rho_n \in \{1/4, 4/27, 1/16\}$; certified upper bounds `ratio` $\in \{1/2, 1/3, 1/8\}$ respectively), and
- `TailAxis::K` with `TailMajorant::Raabe` ($\alpha \in \{5/4, 3/2\} > 1$).

For strictly positive (non-alternating) pairs (`stride3_cubic_pos_2d_a1` and `stride4_quartic_koecher_pos_2d_a1`), `verify_deformed_harmonic_goal` also certifies symbolic harmonic-polynomial extraction directly on **both** `TailAxis::N` (`BoundaryBinding::InitialCertG`) and `TailAxis::K` (`BoundaryBinding::InitialSummandF`).
For alternating pairs in $n$, `RisingFactorSpec` encodes positive shift ratios only; therefore `verify_deformed_harmonic_goal` certifies `TailAxis::K` (`InitialSummandF`), `verify_deformed_wz` certifies `TailAxis::N` (`Geometric`), and `extract_harmonic_poly` extracts the exact $n$-axis rising-factorial harmonic polynomial.

*Verification boundary:* `verify_deformed_wz` and `verify_deformed_harmonic_goal` prove the truncated algebraic WZ identity, denominator non-vanishing on the closed polydisc $|s| \le s_0, |t| \le t_0$, uniform geometric and Raabe majorants on each axis, and exact symbolic harmonic-polynomial extraction.
The full 2D sum equality $\sum_{k \ge 0} F(0, k; s, t) = \sum_{n \ge 0} G(n, 0; s, t)$ follows from an external analytic derivation (not replayed by the current verifier): combining the certified majorants gives $|F(n, k)| \le C r^n (1 + k)^{-\alpha}$ ($r < 1, \alpha > 1$) after absorbing finite prefixes, and the explicit rational prefactors satisfy $|G(n, k) / F(n, k)| \le C'(1 + k)$ uniformly on the polydisc (numerator degree in $k$ exceeds denominator degree by 1 in every family), so $\sum_k |F(N, k)| = O(r^N) \to 0$ and $\sum_n |G(n, K)| = O(K^{1 - \alpha}) \to 0$.
All `f64` partial-sum values and agreement digits below are heuristic (`numeric`) cross-checks only.

#### Family 4.1A-1 — Two-Parameter $(s, t)$ Koecher–Apéry 2D WZ Pair ($\rho_n = 1/4$, $\mathbb{Q}[s, t]/(s^5, t^3)$)

For shift parameter $a_0 > 0$, define $u = k + a_0 + t$ and:

$$F(n, k; s, t) = \frac{(-1)^n (1 - s)_n (1 + s)_n}{(u)_{2n + 1} (u + n - s)(u + n + s)},$$

$$G(n, k; s, t) = \frac{u^2 + (4n + 2) u + 5n^2 + 6n + 2 - s^2}{(2n + 2)(u + 2n + 1)} \, F(n, k; s, t).$$

At $n = 0$, $F(0, k; s, t) = \frac{1}{(k + a_0 + t)((k + a_0 + t)^2 - s^2)}$.
We verified four instances: $a_0 \in \{1, 1/2, 1/4, 3/4\}$ (`8` `DeformedWzCert`, `24` `DeformedHarmonicGoal`, `88 / 88` mutations rejected).
For $a_0 = 1$, the $N = 22$ heuristic `f64` partial sum $\sum_{n=0}^{21} G(n, 0; s, t)$ matches exact Riemann zeta values across orders up to 4:

| Order | $n$-Axis Rising-Factor Harmonic Polynomial ($m = n$) | Analytic Target ($a_0 = 1$) | $N = 22$ Approx. Value | Heuristic Agreement Digits |
|---|---|---|---|---|
| $[s^0 t^1]$ | $-H_{2m+1}$ | $-3 \zeta(4)$ | `-3.246969701133` | `14.88` |
| $[s^2 t^0]$ | $-H_m^{(2)}$ | $+\zeta(5)$ | `1.036927755143` | `15.65` |
| $[s^0 t^2]$ | $\frac{1}{2} H_{2m+1}^2 + \frac{1}{2} H_{2m+1}^{(2)}$ | $+6 \zeta(5)$ | `6.221566530860` | `16.00` |
| $[s^2 t^1]$ | $H_m^{(2)} H_{2m+1}$ | $-5 \zeta(6)$ | `-5.086715309922` | `14.75` |
| $[s^2 t^2]$ | $-\frac{1}{2} H_m^{(2)} H_{2m+1}^2 - \frac{1}{2} H_m^{(2)} H_{2m+1}^{(2)}$ | $+15 \zeta(7)$ | `15.125239160729` | `14.27` |
| $[s^4 t^0]$ | $\frac{1}{2} (H_m^{(2)})^2 - \frac{1}{2} H_m^{(4)}$ | $+\zeta(7)$ | `1.008349277382` | `15.35` |

At $a_0 = 1/2$, the same six orders match $(-1)^q \binom{2p + q + 2}{q} (2^{2p+q+3} - 1) \zeta(2p + q + 3)$ to `12.64`–`16.00` heuristic digits.
Taking the difference of the $a_0 = 1/4$ and $a_0 = 3/4$ instances yields Dirichlet beta evaluations $(-1)^q \binom{2p + q + 2}{q} 4^{2p+q+3} \beta(2p + q + 3)$ across $m \in \{3, 4, 5, 6, 7\}$ (`16.00` digits at $[s^0 t^0]$ for $64 \beta(3) = 2 \pi^3$, `12.94` digits at $[s^0 t^1]$ for $-768 \beta(4)$, `12.25` digits at $[s^2 t^0]$ for $1024 \beta(5)$, `11.44` digits at $[s^2 t^1]$ for $-20480 \beta(6)$, and `10.06`–`11.26` digits at $[s^2 t^2], [s^4 t^0]$ for $\beta(7)$).

#### Family 4.1A-2 — Asymmetric Alternating Cubic-Binomial 2D WZ Pair ($\rho_n = 4/27$, $\mathbb{Q}[s, t]/(s^4, t^3)$)

For $u = k + a_0 + t$, define:

$$F(n, k; s, t) = \frac{(-1)^n (1 - s)_{2n} (1 + s)_n}{(u)_{3n + 1} (u + n + s)}, \qquad G(n, k; s, t) = \frac{A_{\text{alt}}(n, u, s)}{3 (n + 1)(3n + 1)(3n + 2)(u + 3n + 1)(u + 3n + 2)} F(n, k; s, t),$$

where $A_{\text{alt}}(n, u, s)$ is the exact 36-term degree-5 integer polynomial verified in [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs).
Unlike the symmetric Koecher–Apéry kernel, this pair breaks $s \mapsto -s$ symmetry: at $n = 0$, $F(0, k; s, t) = \frac{1}{(k + a_0 + t)(k + a_0 + t + s)}$, so **all five** higher mixed orders $[s^2 t^1], [s^1 t^2], [s^2 t^2], [s^3 t^0], [s^3 t^1]$ are non-zero.
We verified three instances: $a_0 \in \{1, 1/4, 3/4\}$ (`6` `DeformedWzCert`, `15` `DeformedHarmonicGoal`, `30 / 30` mutations rejected).

- At $a_0 = 1$, $N = 18$ heuristic partial sums match:
  - $[s^2 t^1]$: $-4 \zeta(5)$ (`-4.147711020573`, `14.75` digits),
  - $[s^1 t^2]$: $-6 \zeta(5)$ (`-6.221566530860`, `14.75` digits),
  - $[s^2 t^2]$: $+10 \zeta(6)$ (`10.173430619844`, `14.75` digits),
  - $[s^3 t^0]$: $-\zeta(5)$ (`-1.036927755143`, `15.65` digits),
  - $[s^3 t^1]$: $+5 \zeta(6)$ (`5.086715309922`, `15.05` digits).
- Taking the difference of $a_0 = 1/4$ and $a_0 = 3/4$ yields **Catalan's constant $G = \beta(2)$** and higher Dirichlet beta values at $\rho_n = 4/27$:
  - $[s^0 t^0]$: $+16 G$ (`14.655449506836`, `14.75` digits),
  - $[s^1 t^0]$: $-64 \beta(3)$ (`-62.012553360600`, `13.55` digits),
  - $[s^0 t^1]$: $-128 \beta(3)$ (`-124.025106721199`, `16.00` digits),
  - $[s^2 t^1]$: $-4096 \beta(5)$ (`-4080.262463803751`, `11.87` digits),
  - $[s^1 t^2]$: $-6144 \beta(5)$ (`-6120.393695705631`, `11.56` digits),
  - $[s^2 t^2]$: $+40960 \beta(6)$ (`40906.146702067221`, `11.14` digits),
  - $[s^3 t^0]$: $-1024 \beta(5)$ (`-1020.065615950938`, `12.94` digits),
  - $[s^3 t^1]$: $+20480 \beta(6)$ (`20453.073351033625`, `10.96` digits).

#### Family 4.1A-3 — Positive Non-Alternating Asymmetric Cubic-Binomial 2D WZ Pair ($\rho_n = 4/27$, $\mathbb{Q}[s, t]/(s^4, t^3)$)

For $a_0 = 1$ and $u = k + 1 + t$, define:

$$F(n, k; s, t) = \frac{(1 + s)_{2n} (1 - s)_n}{(u)_{3n + 1} (u + 2n + s)}, \qquad G(n, k; s, t) = \frac{A_{\text{pos}}(n, u, s)}{3 (n + 1)(3n + 1)(3n + 2)(u + 2n + 1 + s)(u + 3n + 1)(u + 3n + 2)} F(n, k; s, t),$$

where $A_{\text{pos}}(n, u, s)$ is the 63-term degree-6 integer polynomial in [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs) (whose truncated image modulo $s^4$ is verified by `verify::deform_series`; terms of degree $s^4$ vanish in the quotient ring and were confirmed independently in full symbolic form by GPT 6.3 Astra).
Because $F(n, k; s, t)$ has strictly positive shift ratios on both axes, `verify_deformed_harmonic_goal` certifies **10** goals across both `TailAxis::N` (`InitialCertG`, `Geometric` `ratio = 1/3`) and `TailAxis::K` (`InitialSummandF`, `Raabe` `alpha = 5/4`), rejecting `15 / 15` mutations.
At $N = 18$, heuristic partial sums agree with $-4 \zeta(5), -6 \zeta(5), +10 \zeta(6), -\zeta(5), +5 \zeta(6)$ to `15.65`–`16.00` digits.

#### Family 4.1A-4 — Positive Quartic-Symmetric Koecher–Apéry 2D WZ Pair ($\rho_n = 1/16$, $\mathbb{Q}[s, t]/(s^5, t^3)$)

For $a_0 = 1$ and $u = k + 1 + t$, define:

$$F(n, k; s, t) = \frac{(1 - s)_{2n} (1 + s)_{2n}}{(u)_{4n + 1} (u + 2n - s)(u + 2n + s)},$$

$$G(n, k; s, t) = \frac{A_4(n, u, s^2)}{4(n + 1)(2n + 1)\bigl((u + 2n + 1)^2 - s^2\bigr)(u + 4n + 1)(u + 4n + 2)(u + 4n + 3)} F(n, k; s, t),$$

where $A_4(n, u, s^2)$ is the 65-term degree-7 integer polynomial in [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs) (whose truncated image modulo $s^5$ is verified by `verify::deform_series`; terms of degree $s^6$ vanish in the quotient ring and were confirmed independently in full symbolic form by GPT 6.3 Astra).
This positive-term family is the exact two-step regrouping of Family 4.1A-1: $F_4(n, k) = F_1(2n, k)$ and $G_4(n, k) = G_1(2n, k) + G_1(2n + 1, k)$.
Consequently, its limiting geometric contraction is $(1/4)^2 = 1/16$, doubling the asymptotic decimal digits gained per term relative to Family 4.1A-1.
Both `TailAxis::N` (`Geometric` `ratio = 1/8` + `InitialCertG`) and `TailAxis::K` (`Raabe` `alpha = 3/2` + `InitialSummandF`) pass `verify_deformed_harmonic_goal` across all 6 orders (**12** goals verified, `18 / 18` mutations rejected).
At only $N = 12$ terms, heuristic partial sums agree to `14.75`–`16.00` digits:

| Order | $n$-Axis Rising-Factor Harmonic Polynomial ($m = n$) | Analytic Target ($a_0 = 1$) | $N = 12$ Approx. Value | Heuristic Agreement Digits |
|---|---|---|---|---|
| $[s^0 t^1]$ | $-H_{4m+1}$ | $-3 \zeta(4)$ | `-3.246969701133` | `15.05` |
| $[s^2 t^0]$ | $-H_{2m}^{(2)}$ | $+\zeta(5)$ | `1.036927755143` | `15.65` |
| $[s^0 t^2]$ | $\frac{1}{2} H_{4m+1}^2 + \frac{1}{2} H_{4m+1}^{(2)}$ | $+6 \zeta(5)$ | `6.221566530860` | `14.75` |
| $[s^2 t^1]$ | $H_{2m}^{(2)} H_{4m+1}$ | $-5 \zeta(6)$ | `-5.086715309922` | `16.00` |
| $[s^2 t^2]$ | $-\frac{1}{2} H_{2m}^{(2)} H_{4m+1}^2 - \frac{1}{2} H_{2m}^{(2)} H_{4m+1}^{(2)}$ | $+15 \zeta(7)$ | `15.125239160729` | `14.75` |
| $[s^4 t^0]$ | $\frac{1}{2} (H_{2m}^{(2)})^2 - \frac{1}{2} H_{2m}^{(4)}$ | $+\zeta(7)$ | `1.008349277382` | `15.65` |

### 2.2 Part 4.1B — Order-4 Certified Terminal-Decay Telescoping and Hardened Mutation Tests

To exercise the hardened `BoundaryBinding::TelescopingNegativeInitialG` check on `TailAxis::K` at orders up to 4 over $\mathbb{Q}[s, t]/(s^4, t^3)$, [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs) verified three telescoping families across all five orders $[s^2 t^1], [s^1 t^2], [s^2 t^2], [s^3 t^0], [s^3 t^1]$ (**15** goals, `45 / 45` per-goal mutations rejected):

1. `tele_inv_central_binom_order4` ($\rho = 1/4$, `Geometric`): exact boundaries `-3, -3, 6, -1, 4` (`15.05`–`16.00` digits agreement at $K = 35$).
2. `tele_inv_cubic_binom_order4` ($\rho = 4/27$, `Geometric`): exact boundaries `-3, -3, 6, -1, 4` (`15.05`–`16.00` digits agreement at $K = 35$).
3. `tele_raabe_balanced_order4` (`Raabe` $\alpha = 3/2$, certifying $\alpha + \deg_k(\text{cert\_den}) - \deg_k(\text{cert\_num}) > 0$): exact boundaries `-1/108, -1/108, 1/162, -1/324, 1/243` (`8.57`–`9.83` digits agreement at $K = 35$).

**Targeted soundness mutations rejected (`3 / 3` + 2D `TelescopingNegativeInitialG` trap):**
- **Missing terminal decay trap** ($F(k; s) = \frac{1}{(k+1+s)(k+2+s)}$, $G(k; s) = -1 - \frac{1}{k+1+s}$, where $G(\infty) = -1 \neq 0$, `cert_num = -(k+2+s)^2`): passes `verify_deformed_wz` with Raabe $\alpha = 3/2$, and is **rejected** by `verify_deformed_harmonic_goal` with `terminal boundary G(n_start, k) does not decay: alpha + deg_k(cert_den) - deg_k(cert_num) = -1/2 <= 0`. Note that the test goal selects $[s^1 t^0]$ (where both sides equal $-1$); the defect alters the constant coefficient $[s^0 t^0]$ by $1$.
- **Invalid geometric ratio $\ge 1$** (`ratio = 3/2` and `ratio = 1`): **rejected** with `geometric contraction ratio must satisfy 0 < ratio < 1`.
- **Too-tight geometric ratio** (`ratio = 1/10` for $\rho = 1/4$, `ratio = 1/8` for $\rho = 1/4$, `ratio = 1/32` for $\rho = 1/16$): **rejected** with `geometric majorant fails`.
- **2D telescoping misuse trap**: applying `TelescopingNegativeInitialG` to a genuine 2D WZ pair ($p_n \neq 2 q_n$) is **rejected**.

---

## 3. Target 4.2A — Universal Symbolic-$j$ Fuss–Catalan Law

### 3.1 Exact Multivariate Polynomial Proof in $\mathbb{Q}[j, t, u]$ (`verify::verify_proof`, L0 Kernel)

For $m = 1$, $a = 1$, and integer $j \ge 2$, introduce the auxiliary variable $u = (1 - t)^{j - 1}$, which satisfies the exact differential relation $(1 - t) \frac{du}{dt} = -(j - 1) u$.
For each shift $d \ge 1$, define:

$$D_d(j) = d (j - 1) \prod_{r=1}^{d-1} (d j - r), \qquad Q_d(j, t) = (d - 1)! \sum_{r=0}^{d-1} \frac{\bigl((j - 1) d\bigr)_r}{r!} t^r, \qquad P_d(j, t, u) = (d - 1)! - u^d Q_d(j, t).$$

Using `expr::Poly` and independent L0 kernel replay via `verify::verify_proof` (`L0Rule::PolyIdentity`), [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs) submits **4** expanded polynomial differential identities in $\mathbb{Q}[j, t, u]$ ($d \in \{1, 2, 3, 4\}$, `4 / 4` negative mutations rejected):

1. $(1 - t) \frac{\partial P_d}{\partial t} - (j - 1) u \frac{\partial P_d}{\partial u} = D_d(j) \, t^{d - 1} u^d$ (**`proved`** via `verify_proof` on the expanded polynomials; derivation from $P_d, Q_d, D_d$ is computed outside the kernel).
2. $P_d(j, 0, 1) = 0$ (**`checked`** inside `discover`).
3. $P_d(j, 1, 0) = (d - 1)!$ (**`checked`** inside `discover`).

Under the external analytic identification $K_1^{(d)}(t) = P_d(j, t, (1 - t)^{j-1}) / D_d(j)$ (integrating $(K_1^{(d)})'(t) = t^{d-1} (1 - t)^{(j-1)d - 1}$ from $0$ to $t$) and setting $t = 1$ in $(1 - t) \frac{d}{dt}[t V_2^{(d)}(t)] + C_2^{(d)} = (1 - j t) V_1^{(d)}(t)$, this gives for every symbolic integer $j \ge 2$:

$$C_2^{(d)}(j) = -(j - 1) K_1^{(d)}(1) = -(j - 1) B\bigl(d, (j - 1) d\bigr) = -\frac{(d - 1)!}{d \prod_{r=1}^{d-1} (d j - r)}.$$

For $p = 3, m = 1$ with shifts $(1, 2)$ and $w(j) = (1, -2(2j - 1))$, a 5th L0 `verify_proof` certificate (`1 / 1` mutation rejected) proves the cleared identity $1 \cdot (-2(2j - 1)) + (-2(2j - 1)) \cdot (-1) = 0$ in $\mathbb{Q}[j]$, so $C_2(w(j)) = 0$ identically for all $j \ge 2$.

### 3.2 Exact Harmonic Residue Laws and $p = 4, m = 1$ Polynomial Obstruction

For all $d \ge 1$ and $j \ge 2$ (setting $l = j - 1$), applying the formal moment functional $L_z(t^i) = (1-z)_i / (1-jz)_i$ to the linear lift recurrence yields the residue generating function (external derivation, not L0-replayed):

$$\sum_{h \ge 2} C_h^{(d)} z^{h - 1} = \frac{(1 - z)_{d - 1} (-l z)_{l d}}{(1 - j z)_{j d - 1}}.$$

Logarithmic differentiation after removing the factor $z$ yields the exact closed-form harmonic-number law for the order-3 residue across all $d \ge 1$ and $j \ge 2$:

$$\frac{C_3^{(d)}(j)}{C_2^{(d)}(j)} = j H_{d j - 1} - (j - 1) H_{(j - 1) d} - H_{d - 1} + \frac{1}{d}.$$

This identity is **`checked`** with zero discrepancy for all **44** pairs $(d, j) \in \{1, 2, 3, 4\} \times \{2, \dots, 12\}$.
Two immediate exact corollaries follow:

1. **Universal $p = 3, m = 1$ closed-form residue** (`checked` for all $j \in 2..=12$ via `check_multi_shift_lift` and $10^{-24}$ interval checks, `55 / 55` mutations rejected):
   $$C_3(j) = H_{2j - 2} - H_{j - 1} - 1 + \frac{1}{2(2j - 1)}.$$
2. **Order-4 single-shift $d = 1$ closed-form residue** (`checked` for all $j \in 2..=12$):
   $$C_4^{(1)}(j) = -\left(\frac{H_{j - 1}^2 + H_{j - 1}^{(2)}}{2} + H_{j - 1} + (j - 1) H_{j - 1}^{(2)} + 1\right).$$

**Exact polynomial-weight obstruction for normalized $p = 4, m = 1$ weights ($w_1 = 1$):**
Let $R_d(j) = C_3^{(d)}(j) / C_2^{(d)}(j)$ and $\Delta_{ab}(j) = R_b(j) - R_a(j)$.
Setting $x = j - 1 \ge 1$, direct simplification gives $\Delta_{23}(j) = H_{3x} - H_{2x} - \frac{27x^3 + 36x^2 + 14x + 1}{3(2x+1)(3x+1)(3x+2)}$. Since $H_{3x} - H_{2x} < \ln(3/2)$ while the rational term is at least $13/30 > \ln(3/2)$, we have $\Delta_{23}(j) < 0$ for all $j \ge 2$, so the normalized weights in $\mathbb{Q}(j, H_{j-1}, H_{2j-2}, H_{3j-3})^3$ are well-defined:

$$w_1(j) = 1, \qquad w_2(j) = -2(2j - 1) \frac{\Delta_{13}(j)}{\Delta_{23}(j)}, \qquad w_3(j) = \frac{3(3j - 1)(3j - 2)}{2} \frac{\Delta_{12}(j)}{\Delta_{23}(j)}.$$

For fixed $d$, $R_d(j) = \ln j + \gamma + \ln d + 1 - H_{d-1} + O(j^{-1})$, so $\Delta_{23}(j) \to \ln(3/2) - 1/2 \neq 0$ and the harmonic differences converge to nonzero constants.
Consequently, $w_2(j) = O(j)$ and $w_3(j) = O(j^2)$, meaning any polynomial representation of the normalized weights ($w_1 = 1$) must have $\deg(w_2) \le 1$ and $\deg(w_3) \le 2$.
Exact `BigRational` degree-5 Lagrange interpolation over $j \in \{2, 3, 4, 5, 6, 7\}$ fails to predict $j = 8$, which therefore excludes all polynomials of degree $\le 5$ — and in particular excludes all polynomial representations of normalized $w_2(j)$ and $w_3(j)$:
- $w_2(8)$ Lagrange prediction: `-668202743246618439762808/5239542488616392300685` vs actual `-12936973086/101453183`,
- $w_3(8)$ Lagrange prediction: `861845224796835791176340/349302832574426153379` vs actual `1251512265894/507265915`.

(Arbitrary non-normalized polynomial rescalings are outside this bound. Note also that the prime `2647` at $j = 4$ in the table below is the reduced denominator of the normalized weight ratio, not of any individual harmonic number $H_m$ with $m \le 11$.)

Every $p = 4, m = 1$ law for $j \in 2..=12$ built from the harmonic formula above passed `verify::fuss_catalan::check_multi_shift_lift`, passed $10^{-24}$ exact rational interval consistency (`check_multi_shift_interval_consistency`), and rejected `55 / 55` negative mutations (evidence level: **`checked`**):

| $j$ | Primitive Integer Weight Vector $w_{\text{prim}}(j)$ | Normalized $C_4(j)$ ($w_1 = 1$) | Small-Branch Point $r$ |
|---|---|---|---|
| `2` | `(1, -26, 100)` | `-1/5` | `1/11` |
| `3` | `(81, -3470, 22344)` | `-16843/90720` | `1/19` |
| `4` | `(2647, -158102, 1426590)` | `-398942227/2201245200` | `1/26` |
| `5` | `(34274, -2627226, 30489459)` | `-42286366231/235791410400` | `1/33` |
| `6` | `(581487, -54426020, 772108584)` | `-266852119174477/1496148838984800` | `1/40` |
| `7` | `(22071005, -2440032894, 40912555980)` | `-209270356686350611/1177061245856496000` | `1/47` |
| `8` | `(507265915, -64684865430, 1251512265894)` | `-742136595568437397231/4182667430376242808000` | `1/54` |
| `9` | `(2535104246, -366282816714, 8031971780625)` | `-433350763350333054401303/2445678341300082294806400` | `1/61` |
| `10` | `(110239695949, -17798778430337, 436225737917025)` | `-6551570990892078435696790933/37010143204747545951114796800` | `1/68` |
| `11` | `(13666353259861, -2438467904480622, 66055900679497440)` | `-251604465387298322789704857135491/1422319273767924235187812840512000` | `1/75` |
| `12` | `(13663825508791, -2669961542847766, 79216187857748550)` | `-237457651131016710306799063410523/1343053077085302611223789161568000` | `1/82` |

---

## 4. Target 4.2B — Iterated Bauer–Muir Parametric PCF Hierarchies

### 4.1 Casoratian Mechanism and Exact Obstructions on Requested Series

For an Euler continued fraction derived from $c_0 + \sum_{k \ge 1} \prod_{j=1}^k \frac{u(j, p)}{v(j, p)}$, the initial coefficients are $b_0 = c_0, a_1 = u(1, p), b_1 = v(1, p)$, and the generic partial numerators and denominators for $n \ge 2$ are $a_0(n, p) = -u(n, p) v(n - 1, p)$ and $b_0(n, p) = u(n, p) + v(n, p)$.
Choosing $w_1(n) = -u(n)$ produces the Casoratian residual $\phi(n, p) = u(n - 1) v(n) - u(n) v(n - 1)$.
Exact polynomial Bauer–Muir division succeeds when **both** $\phi(n - 1) \mid a_0(n - 1) \phi(n)$ (numerator) and $\phi(n - 1) \mid w(n - 2) \phi(n)$ (denominator) hold (`track_b_stage4.rs` checks both).
Multiplying $(u, v)$ by $n$ (which preserves the Euler series identically) forces $w_1(0) = 0$ and $\phi_1 = a_1$, removing low-index sign and divisibility obstructions at $n = 2$.

Across the `728` non-zero quadratic modifiers $w(n, p) = c_0 + c_1 n + c_2 n^2$ ($|c_i| \le 4$), [track_b_stage4.rs](../crates/discover/src/bin/track_b_stage4.rs) established two exact obstruction classes on three of the four requested series:

1. **`EulerDirect` convergence-profile obstruction on positive-term degree-2 ratios:**
   - $4p \arcsin^2\!\left(\frac{1}{2\sqrt{p}}\right)$ ($u = n^2, v = 2(n+1)(2n+1)p$) and $p \operatorname{Li}_2(1/p)$ ($u = n^2, v = (n+1)^2 p$) both yield negative $a_0(n, p) = -u(n) v(n-1)$ with $\deg_n(a_0) = 4 > \deg_n(b_0) = 2$.
   - None of the three convergence certificates in `verify::pcf::parametric` (`WorpitzkyPringsheim`, `PositiveRatioBound`, `BauerMuirContraction`) accept negative $a_0$ when $\deg_n(a_0) > \deg_n(b_0)$.
2. **Irreducible-Casoratian zero-hit obstruction (`0 / 728` quadratic modifiers):**
   - Catalan-type $\sum_{k \ge 0} \frac{(-1)^k}{(2k+1)^2 p^k}$: Casoratian $p(32n^2 - 32n - 8)$, **`0 / 728`** survivors.
   - Alternating twin $4p \operatorname{arsinh}^2\!\left(\frac{1}{2\sqrt{p}}\right)$: Casoratian $p(6n^2 - 2n - 2)$, **`0 / 728`** survivors.
   - Alternating twin $-p \operatorname{Li}_2(-1/p)$: Casoratian $p(2n^2 - 1)$, **`0 / 728`** survivors.

### 4.2 Verified Accelerated Parametric PCF Families (14 Survivors, All Real $p \ge 2$)

All **14** survivors below passed `verify::pcf::parametric::verify_parametric_pcf` in exact `BigRational` arithmetic over all real $p \ge 2$, rejected **56 / 56** negative mutations (4 per survivor), and returned `no_match_within_bounds` on **56 / 56** exact-key registry lookups ($p \in \{2, 3, 5, 10\}$).
*Registry lookup caveat:* `PcfTailKey` in `crates/discover/src/registry.rs` includes the assigned constant name (`pi`, `ln2`, `e`, `sqrt2`, `cbrt2`), and `registry.rs` currently contains no `sqrt2` or `cbrt2` entries. Therefore those `56` `no_match_within_bounds` results confirm the behavior of the current label-restricted exact-key lookup rather than full equivalence screening across all 32 classes.
Every `N = 20` digit measurement compares exact `BigRational` convergents against 81-summand exact Euler partial sums ($c_0$ plus 80 terms); `f64` base-10 logarithm values and gains are heuristic (`numeric`) ranking metrics at four sampled parameter values only, not universal acceleration proofs over all real $p \ge 2$.
*Verification boundary:* `verify::pcf::parametric` certifies equivalence to the named `EulerDirect` series over all real $p \ge 2$; closed-form special-function identifications are separate external analytic identities.

**Essential initial coefficients** ($b_0 = 1$ for all rows below; the generic tail polynomials start at $n = 2$ or $n = 3$ where overridden):

| Family | $a_1$ | $b_1$ | $a_2$ | $b_2$ |
|---|---|---|---|---|
| Cubic companion ($q = 3$, numerator $2x$) | $-2$ | $5p + 2$ | $18p$ | $16p$ |
| Hypergeometric Depth 1 ($r \in \{2, 3, 4\}$) | $-1$ | $(4r + 2)p + 1$ | generic tail | generic tail |
| Hypergeometric Depth 2 ($r \in \{2, 3, 4\}$) | $-1$ | $(4r + 2)p$ | $(16r + 8)p$ | $(8r + 12)p$ |
| Inverse square root $(1 + 1/p)^{-1/2}$ | $-1$ | $2p + 1$ | $4p$ | $8p$ |
| Inverse cube root $(1 + 1/p)^{-1/3}$ | $-1$ | $3p + 1$ | $12p$ | $12p$ |

#### Subfamily 4B-1 — Unified $q$-th Root Lerch–$\arctan$ Quadratic Bauer–Muir Family ($q \in \{2, 3, 4\}$)

For $F_q(p) = \int_0^1 \frac{dx}{1 + x^q / p} = \sum_{k=0}^\infty \frac{(-1)^k}{(q k + 1) p^k}$ ($u = -n(q n - q + 1)$, $v = n(q n + 1) p$), the quadratic modifier $w_1(n) = q n^2 - (q - 1) n$ produces the exact parametric PCF certified by `BauerMuirContraction { n0: 2, eps: 1/2 }`:

$$b_0 = 1, \quad a_1 = -1, \quad b_1 = (q + 1)p + 1, \quad a_2 = 2 q^2 p, \quad b_2 = (4q + 2) p,$$

$$a^{(1)}(n, p) = n p (n - 1)(q n - 2q + 1)^2, \qquad b^{(1)}(n, p) = q(p - 1) n^2 + (p + 3q - 1) n.$$

- **$q = 2$ ($\sqrt{p} \arctan(1/\sqrt{p})$, requested target):** $w_1 = 2n^2 - n$, gain at $N = 20$: **`+2.95`** ($p=2$, `8.12 -> 11.07`), **`+2.85`** ($p=3$), **`+2.77`** ($p=5$), **`+2.70`** ($p=10$, `22.67 -> 25.37`).
- **$q = 3$ ($\int_0^1 \frac{dx}{1 + x^3/p}$):** $w_1 = 3n^2 - 2n$, gain at $N = 20$: **`+2.94`** ($p=2$) to **`+2.69`** ($p=10$).
- **$q = 4$ ($\int_0^1 \frac{dx}{1 + x^4/p}$):** $w_1 = 4n^2 - 3n$, gain at $N = 20$: **`+2.94`** ($p=2$) to **`+2.69`** ($p=10$).
- **Companion ($q = 3$, numerator $2x$):** $2 \int_0^1 \frac{x\,dx}{1 + x^3/p}$, $w_1 = 3n^2 - n$, gain **`+2.96`** ($p=2$) to **`+2.71`** ($p=10$).

#### Subfamily 4B-2 — Iterated Depth-1 and Depth-2 Non-Linear Quadratic Bauer–Muir Hierarchy for ${}_2F_1(1, 1; r + 1/2; -1/(4p))$ ($r \in \{2, 3, 4\}$)

Extending Stage 2 Subfamily 4A ($r = 1$) into a two-index $(r, k)$ hierarchy for $F_r(p) = {}_2F_1(1, 1; r + 1/2; -1/(4p)) = \sum_{k=0}^\infty \frac{(-1)^k (2r-1)! \, k! (k + r - 1)!}{(r - 1)! (2k + 2r - 1)! \, p^k}$, all three new indices $r \in \{2, 3, 4\}$ admit **both** Depth-1 ($w_1 = n^2$) and iterated Depth-2 ($w_1 = n^2, w_2 = n^2 - 2n$) verified PCFs certified by `PositiveRatioBound { n0: 2, eps: 1/16 }`:

$$a^{(k)}(n, p) = 2 n p (n - 1)(n - k)(2n + 2r - 2k - 3), \qquad b^{(k)}(n, p) = (4p - 1) n^2 + \bigl((4r - 2)p + 2k\bigr) n, \qquad k \in \{0, 1, 2\}.$$

| Index $r$ | Depth 1 ($w_1 = n^2$) Gain at $p \in \{2, 3, 5, 10\}$ | Depth 2 ($w_1 = n^2, w_2 = n^2 - 2n$) Gain at $p \in \{2, 3, 5, 10\}$ | Depth-2 $N = 20$ Digits ($p=2 / p=10$) |
|---|---|---|---|
| $r = 2$ ($c = 5/2$) | `+2.57 / +2.54 / +2.52 / +2.50` | **`+4.57 / +4.51 / +4.46 / +4.43`** | `25.48` / `39.98` |
| $r = 3$ ($c = 7/2$) | `+2.36 / +2.34 / +2.31 / +2.29` | **`+4.23 / +4.18 / +4.13 / +4.10`** | `26.11` / `40.62` |
| $r = 4$ ($c = 9/2$) | `+2.23 / +2.21 / +2.18 / +2.17` | **`+4.01 / +3.96 / +3.91 / +3.88`** | `26.73` / `41.25` |

*Depth-3 algebraic extension and verifier boundary:* exact `BivPoly` division verifies that the Depth-3 modifier $w_3(n) = n^2 - 4n$ continues the exact polynomial tail for all $r \in \{1, 2, 3, 4\}$ with $\phi^{(3)}(n, p) = (12r + 18) n (n - 1) p$, $a^{(3)}(n, p) = 2np(n-1)(n-3)(2n+2r-9)$, and $b^{(3)}(n, p) = (4p-1)n^2 + ((4r-2)p + 6)n$.
Full certificate replay at Depth 3 is currently blocked by `verify::pcf::parametric::BauerMuir` rejecting sources with `a2` or `b2` overrides; therefore Depth-3 tails carry algebraic-tail-checked status only, distinct from the `proved` Depth-1 and Depth-2 certificates.
*Contiguity note:* Gauss contiguous relations connect ${}_2F_1(1, 1; r + 1/2; z)$ for $r \ge 2$ linearly to ${}_2F_1(1, 1; 3/2; z)$ (the Stage 2 `arsinh` function) plus rational functions of $p$, which must be weighed during the literature audit.

#### Subfamily 4B-3 — Confluent Hypergeometric $\operatorname{erf}$ and Incomplete Gamma Family (`WorpitzkyPringsheim`)

Certified by `WorpitzkyPringsheim { n0: 2, delta: 1/2 }` with $w_1(n) = -1$:
- **Error function ${}_1F_1(1; 3/2; 1/(2p)) = \sqrt{\frac{\pi p}{2}} e^{1/(2p)} \operatorname{erf}\!\left(\frac{1}{\sqrt{2p}}\right)$:** $b_0 = 0, a_1 = 3p, b_1 = 3p - 1, a_2 = 2/3, b_2 = 5p + 2/3, a = -p(2n - 3), b = 2np + p + 1$; gain **`+1.30` to `+1.31`** digits at $N = 20$ (`33.07 -> 34.37` at $p=2$, `47.75 -> 49.06` at $p=10$).
- **Incomplete gamma ${}_1F_1(1; 2; 1/p) = p(e^{1/p} - 1)$:** $b_0 = 0, a_1 = 2p, b_1 = 2p - 1, a_2 = 1/2, b_2 = 3p + 1/2, a = -p(n - 1), b = np + p + 1$; gain **`+1.30` to `+1.32`** digits at $N = 20$.

#### Subfamily 4B-4 — Quadratic-Modifier Algebraic-Root Family (`BauerMuirContraction`)

Certified by `BauerMuirContraction { n0: 2, eps: 1/2 }`:
- **$(1 + 1/p)^{-1/2}$** ($w_1 = 2n^2 - n$): $a = 2np(n-1)(n-2)(2n-3)$, $b = 2(p-1)n^2 + 5n$, gain **`+3.25` to `+2.99`** digits at $N = 20$.
- **$(1 + 1/p)^{-1/3}$** ($w_1 = 3n^2 - 2n$): $a = 3np(n-1)(n-2)(3n-5)$, $b = 3(p-1)n^2 + 8n$, gain **`+3.11` to `+2.86`** digits at $N = 20$.

---

## 5. Literature and Priority Audit (`Gemini Helium (High)`, 47 `search_web` Queries)

Audit date: `2027-01-01`.
All claims separate retrieved metadata/snippets, algebraic comparisons, and coverage limits.
**Coverage caveat:** `search_web` returns paper metadata, abstracts, and short snippets only. Full PDFs or LaTeX sources of Cohen (`arXiv:2607.06581`, 664–676 pp.), K. C. Au (`arXiv:2312.14051`, `arXiv:2602.08721`), Hou & Sun (`arXiv:2604.15172`), Ce Xu (`arXiv:2512.18121`), Pilehrood & Pilehrood (`arXiv:0801.3310`, `arXiv:1104.3659`), Chu & Zhang (2014), Chen & Liu (2025, `10.3390/math13152332`), Stachowiak (`arXiv:2406.01295`), Bowman & Mc Laughlin (`arXiv:1812.08251`), Cuyt et al. (2008), and Lorentzen & Waadeland (1992) were not inspected.
Absence of an exact polynomial match in snippets does **not** prove novelty.
All verdicts remain conservative until full-text PDF checks complete.

### 5.1 Target 4.1 — Genuine 2D Deformed WZ Harmonic Identities

Closest published references:
- **Koecher (1980) & Leshchiner (1981)**: exact match to the initial boundary $F(0, k; s, 0) = \frac{1}{(k+1)((k+1)^2 - s^2)}$ of **4.1A-1** and **4.1A-4**.
- **Almkvist & Granville (1999)**: different kernel ($n/(n^4 - b^4)$).
- **Bailey, Borwein, & Bradley (2006)** (`math/0505270`): WZ-proved even-zeta generating functions.
- **Pilehrood & Pilehrood** (`arXiv:0801.3310`, `arXiv:1104.3659`): bivariate Hurwitz-zeta generating functions via Markov–WZ pairs; directly matches the generating-function structure of **4.1A-1** with $u = k + a_0 + t$.
- **Amdeberhan & Zeilberger (1997)** and **Chu & Zhang (2014)**: accelerated $\zeta(3)$ and $\rho = 1/16$ hypergeometric series.
- **K. C. Au (`arXiv:2312.14051`, `arXiv:2602.08721`)**: systematically extracts coefficients from parameterized WZ pairs to obtain harmonic-number hypergeometric series (exact same methodological paradigm as $\mathbb{Q}[s, t]/(s^{M+1}, t^{N+1})$ extraction), including $\rho = 4/27$ binomial series.
- **Hou & Sun (`arXiv:2604.15172`, Apr 2026)**: WZ evaluations of binomial/harmonic zeta series.

| Subfamily | Verdict | Rationale |
|---|---|---|
| **4.1A-1** (Koecher–Apéry 2D $(s, t)$ WZ, $\rho_n = 1/4$) | `known` (boundary/method) / `known method, exact-form priority unresolved` (exact $(s, t)$ WZ cert) | Boundary is classical Koecher–Leshchiner / Hurwitz-zeta GF; extraction method matches Au (`2602.08721`) and Pilehrood (`1104.3659`). |
| **4.1A-2** (Asymmetric alternating cubic-binomial, $\rho_n = 4/27$) | `known method, exact-form priority unresolved` | Exact 36-term numerator $A_{\text{alt}}(n, u, s)$ not matched in snippets; full texts not inspected. |
| **4.1A-3** (Positive asymmetric cubic-binomial, $\rho_n = 4/27$) | `known method, exact-form priority unresolved` | Exact 63-term numerator $A_{\text{pos}}(n, u, s)$ not matched in snippets; full texts not inspected. |
| **4.1A-4** (Positive quartic-symmetric Koecher–Apéry, $\rho_n = 1/16$) | `known method, exact-form priority unresolved` | Exact 2-step regrouping of **4.1A-1** ($F_4(n,k)=F_1(2n,k)$, $G_4(n,k)=G_1(2n,k)+G_1(2n+1,k)$); exact 65-term degree-7 numerator $A_4(n, u, s^2)$ not matched in snippets. |
| **4.1B** (Order-4 terminal-decay telescoping) | `known method, exact-form priority unresolved` | Standard WZ/Zeilberger telescoping with parameter extraction; contribution is verified pure-Rust terminal-decay certification. |

### 5.2 Target 4.2A — Symbolic-$j$ Fuss–Catalan Law & Harmonic Weights

Closest published references:
- **DLMF §5.12 & §8.17** (Beta and Incomplete Beta functions): $C_2^{(d)}(j) = -(j-1) B(d, (j-1)d)$ is classical; parameter derivatives yield $-(j-1)\partial_\beta \ln B(d, (j-1)d) - \partial_\alpha \ln B(d, (j-1)d) = j H_{dj-1} - (j-1) H_{(j-1)d} - H_{d-1} + 1/d$, matching $C_3^{(d)}(j)/C_2^{(d)}(j)$ identically.
- **Davydychev & Kalmykov (`hep-th/0303162`)**: inverse binomial and harmonic sums from parameter derivatives of hypergeometric/Beta integrals.
- **Borwein, Broadhurst, & Kamnitzer (`hep-th/0004153`)** and **Ce Xu (`arXiv:2512.18121`)**: central-binomial / cyclotomic Apéry-like series via Clausen values and contour integration (different target/method from multi-shift Fuss–Catalan cancellation).

| Component | Verdict | Rationale |
|---|---|---|
| $C_2^{(d)}(j) = -(j-1) B(d, (j-1)d)$ | `known` | Classical Beta integral; Stage 4 contributes a formal L0 polynomial proof in $\mathbb{Q}[j, t, u]$ for $d \in \{1..4\}$ and $p = 3$ cancellation. |
| $C_3^{(d)}(j)/C_2^{(d)}(j)$ and $C_4^{(1)}(j)$ harmonic residue formulas | `known method, exact-form priority unresolved` | Matches DLMF §5.12 Beta parameter-derivative mechanism; exact multi-shift Fuss–Catalan residue statements not matched in snippets. |
| $p = 4, m = 1$ harmonic weight vector $w(j) \in \mathbb{Q}(j, H_{j-1}, H_{2j-2}, H_{3j-3})^3$ & polynomial obstruction | `unresolved` | No matching published multi-shift cancellation vector or non-polynomiality statement found. Instances remain `checked` ($j \in 2..=12$), not symbolically `proved` for all $j$. |

### 5.3 Target 4.2B — Iterated Bauer–Muir Parametric PCFs

Closest published references:
- **Henri Cohen (`arXiv:2607.06581`)**: *Continued Fractions of Polynomial Type: Theory and Encyclopedic Dictionary* (664–676 pp.); covers Bauer–Muir–Apéry acceleration for $\arctan$, $\operatorname{erf}$, incomplete gamma, and hypergeometric functions. Full PDF dictionary entries not indexed in snippets.
- **Kwang-Wu Chen & Chia-Hsin Liu (July 2025, `10.3390/math13152332`)**: *Continued Fractions with Quadratic Numerators via the Bauer–Muir Transform* (*Mathematics* 13(15):2332). Direct methodological overlap with **4B-1** and **4B-4**.
- **Tomasz Stachowiak (`arXiv:2406.01295`)**: iterated Bauer–Muir with irrational coefficients (distinct ring from rational $(n, p)$ polynomials).
- **Lorentzen & Waadeland (1992)**, **Cuyt et al. (2008)**, **Bowman & Mc Laughlin (`arXiv:1812.08251`)**, and **DLMF §13.5, §8.9, §7.9** (confluent hypergeometric / incomplete gamma / error-function continued fractions).

| Subfamily | Verdict | Rationale |
|---|---|---|
| **4B-1** (Unified $q$-th root Lerch–$\arctan$, $q \in \{2,3,4\}$) | `known method, exact-form priority unresolved` | Quadratic Bauer–Muir of Euler CF (cf. Chen–Liu 2025, Cohen `2607.06581`, Cuyt et al. 2008). |
| **4B-2** (Iterated Depth-1/2 ${}_2F_1(1,1; r+1/2; -1/(4p))$, $r \in \{2,3,4\}$) | `known method, exact-form priority unresolved` | Classical iterated Bauer–Muir; Gauss contiguous relations link $r \ge 2$ linearly to $r = 1$ (`arsinh`). |
| **4B-3** (Confluent $\operatorname{erf}$ and incomplete gamma, $w_1 = -1$) | `known method, exact-form priority unresolved` | Classical ${}_1F_1$ / $\operatorname{erf}$ / incomplete-gamma CFs (DLMF §13.5, §8.9, §7.9; Cuyt et al. 2008); exact $w_1 = -1$ form unchecked in Cohen `2607.06581`. |
| **4B-4** (Algebraic roots $(1+1/p)^{-1/2}$, $(1+1/p)^{-1/3}$) | `known method, exact-form priority unresolved` | Quadratic Bauer–Muir of binomial Euler CF; exact polynomials unchecked in Cohen `2607.06581` and Chen–Liu 2025. |

### 5.4 Search Coverage Summary

`47` `search_web` queries were executed across arXiv IDs (`2312.14051`, `2602.08721`, `2604.15172`, `0801.3310`, `1104.3659`, `2512.18121`, `hep-th/0004153`, `hep-th/0303162`, `2607.06581`, `2406.01295`, `1812.08251`), DOIs (`10.3390/math13152332`), monographs (Lorentzen–Waadeland 1992, Cuyt et al. 2008), DLMF (§5.12, §8.17, §13.5, §8.9, §7.9), and exact coefficient/polynomial signatures for all four Stage 4 targets.

---

## 6. Reproducibility Commands

Run offline with thread cap $\le 32$:

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt -p discover -- --check
cargo clippy --offline -p discover --bin track_b_stage4 -- -D warnings
cargo run --release --offline -p discover --bin track_b_stage4
```
