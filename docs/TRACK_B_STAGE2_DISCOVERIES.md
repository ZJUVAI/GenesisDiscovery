# Track B Stage 2 Frontier Discoveries

Audit date: `2027-01-01`.
Scope: Milestone M2.3 frontier discovery searches in [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs), independently verified by pure-Rust checkers in `crates/verify/` (zero C dependencies) and deduplicated against `TrackBRegistry`.

This report states measured facts, external analytic hypotheses, literature verdicts, and open items separately.
Evidence levels are never merged.
Every `proved` verdict below applies under the named `crates/verify` domain profile and is distinct from the minimal L0 ordered-field kernel.

---

## 1. Executive Summary

The binary [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) ran four systematic exact-algebra searches over `BigRational` without `.unwrap()` or `.expect()` and without access to `benchmarks/`.
Every accepted proof certificate was verified exclusively in exact pure-Rust `BigRational` arithmetic.
In Family 4, `f64` base-10 logarithm estimates (`gain <= 0.15`) are used strictly as a heuristic selection filter to rank candidates before reporting and are never used for proof acceptance.
Across all four families, **732 / 732** tested negative certificate mutations failed verification (0 tested mutations accepted).

| Family | Pure-Rust Verifier | Verified Survivors | Tested Mutations Rejected | Evidence Level | Registry Deduplication | Priority Verdict |
|---|---|---|---|---|---|---|
| **1. Higher-Power Multi-Shift Fuss–Catalan Cancellation** ($p \in \{3, 4, 5\}$) | [fuss_catalan.rs](../crates/verify/src/fuss_catalan.rs) | **114** laws (**57** single-log + **57** pure-rational) across $j \in 2..=6, m \in 1..=3, p \in \{3,4,5\}$ + **11** parametric $p=3, m=1$ instances ($j \in 2..=12$) | **570 / 570** (0 accepted) | **`checked`** (plus $10^{-24}$ exact rational interval checks on all 114 laws + $r=1/3$ $\ln 2$ points) | Strictly outside Stage 1 $p=2$ lift catalog (`429` canonical $p=2$ laws) and `155`-row V7 basis | **`open explicit formula of known method`** (explicit higher-power multi-shift polylogarithm-cancellation weights and universal $w = (1, -2(2j-1))$ law) |
| **2. Asymmetric & Multi-Parameter Coupled Parametric WZ** | [parametric_wz.rs](../crates/verify/src/parametric_wz.rs) | **4** Rank-2 coupled theorems (**1** asymmetric stride-$(2n, k)$ $\rho = 1/9$ regrouping of Pfaff + **3** Pfaff / Gauss-Beta companions) | **16 / 16** (0 accepted) | **`proved`** (under `verify::parametric_wz` profile) | Symbolic continuous-parameter theorems outside fixed-point V7 catalog | **`known`** (all 4 theorems are classical Pfaff or Gauss-Beta consequences; zero novelty credit for even-odd regrouping) |
| **3. Parametric $(s, t)$-Deformed Inverse-Binomial Harmonic WZ** | [deform_series.rs](../crates/verify/src/deform_series.rs) | **7** `DeformedWzCert` proofs, **42** `DeformedHarmonicGoal` theorems across orders $(1,1),(2,0),(0,2),(2,1),(1,2),(2,2)$ | **114 / 114** (0 accepted) | **`proved`** (under `verify::deform_series` polydisc profile; subject to re-run after pending P0 soundness repairs to `deform_series.rs`) | Bivariate weight-2/3/4 mixed-harmonic families outside V7 single-harmonic grammar | **Open explicit 1D telescoping extractions** (Subfamilies 3A–3C are direct 1D telescoping constructions); Subfamily 3D (2D Gauss) labeled **`known`** |
| **4. Parametric Convergent Iterated Bauer–Muir PCFs** | [parametric.rs](../crates/verify/src/pcf/parametric.rs) | **8** accelerated parametric PCFs (from `35,112` modifiers across `14` Euler sources): **2** iterated quadratic Euler-series PCFs + **5** Beta-log PCFs ($r \in \{1..=5\}$) + **1** shifted $\exp(1/p)$ | **32 / 32** (0 accepted) | **`proved`** (under `verify::pcf::parametric` profile for Euler-series equivalence over all real $p \ge 2$) | **32 / 32** specializations ($p \in \{2,3,5,10\}$) certified `no_match_within_bounds` against all **32** `TrackBRegistry` classes | **`open explicit formula of known method`** in Subfamily 4A (pending full-PDF check of `arXiv:2607.06581`); Subfamily 4B ($r \ge 2$) reduces linearly to $\ln(1+1/p)$ (limiting function novelty); $r=1$ and $\exp(1/p)$ labeled **`known`** |

**Scope and novelty separation:** Verification status (`checked` or `proved` under a named pure-Rust profile) is tracked independently from literature priority.
Literature audits below combine the initial 19 `search_web` queries with a 48-query deep prior-art audit executed by `Gemini Helium (High)` on `2027-01-01` (scope caveat: web searches cover indexed pages, abstracts, and catalogs, not full PDF bodies).
Family 1 (`checked`, **`open explicit formula of known method`**), Subfamilies 3A–3C (direct 1D telescoping constructions), and Subfamily 4A (`proved` for Euler-series equivalence, **`open explicit formula of known method`** pending full-PDF check of `arXiv:2607.06581`) have no exact published match in the indexed sources checked; Family 2, Subfamily 3D, Subfamily 4B ($r=1$), and Subfamily 4C are classified as **`known`** with zero novelty credit.

---

## 2. Family 1 — Higher-Power ($p \in \{3, 4, 5\}$) Multi-Shift Fuss–Catalan Polylogarithm-Cancellation Master Family

### 2.1 Definitions and Discovered Master Theorem

A *Fuss–Catalan series* is a generalized binomial series with multiplier $j \ge 2$, stride $m \ge 1$, variable $t = r^m$, argument $z(r) = t(1 - t)^{j - 1}$, and small-branch domain $0 < r < j^{-1/m}$ where the contraction ratio $\rho(r) = z(r) j^j / (j - 1)^{j - 1}$ satisfies $0 < \rho(r) < 1$.
For each shift $d \ge 1$ such that $b = (j - 1)d / m$ is a positive integer, set $x(r) = r(1 - t)^{(j - 1)/m}$ so $x(r)^d = r^d (1 - t)^b$ is a polynomial in $r$.
Define the order-$s$ iterated integral:

$$K_s^{(d)}(r) = x(r)^d \sum_{n=0}^{\infty} \binom{jn}{n} \frac{z(r)^n}{(mn + d)^s}.$$

All shifts $d_1 < d_2 < \dots < d_k$ that share the same residue $a = 1 + ((d_i - 1) \bmod m)$ obey the same linear differential recurrence:

$$(1 - t) \frac{d}{dr} K_s(r) = \frac{1 - jt}{r} K_{s-1}(r), \qquad K_s(0) = 0.$$

For a single shift $d$ at power $p \ge 3$, the order-2 logarithm residue $C_2^{(d)} \neq 0$ integrates into a non-elementary dilogarithm-like integral $L_{a,2}(r) = \int_0^r \frac{1 - j v^m}{v(1 - v^m)} L_a(v)\,dv$, where $L_a(r) = \int_0^r \frac{v^{a-1}}{1 - v^m}\,dv$.
By exact `BigRational` right-nullspace elimination over the intermediate residue matrix $[C_2, \dots, C_{p-1}]$, [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) discovered two complementary cancellation modes across all 19 valid $(j, m, a)$ classes in $j \in 2..=6, m \in 1..=3$ for every $p \in \{3, 4, 5\}$ (**114 laws total**):

1. **Single-log polylogarithm-cancellation mode ($k = p - 1$ shifts, 57 laws: 19 at $p=3$, 19 at $p=4$, 19 at $p=5$):**
   Primitive integer weights $w = (w_1, \dots, w_{p-1})$ annihilate $C_2(w) = \dots = C_{p-1}(w) = 0$.
   The entire iterated-integral tower $L_{a,2}, \dots, L_{a,p-1}$ cancels identically, leaving an exact polynomial plus single logarithm for all $0 < r < j^{-1/m}$:
   $$\sum_{i=1}^{p-1} w_i \, x(r)^{d_i} \sum_{n=0}^{\infty} \binom{jn}{n} \frac{z(r)^n}{(mn + d_i)^p} = r^a V_p(r^m) + C_p L_a(r), \qquad C_p \neq 0, \quad \text{dilog\_coeff} = 0.$$
2. **Pure-rational complete-cancellation mode ($k = p$ shifts, 57 laws: 19 at $p=3$, 19 at $p=4$, 19 at $p=5$):**
   Primitive integer weights $w = (w_1, \dots, w_p)$ annihilate $C_2(w) = \dots = C_p(w) = 0$.
   Even the single logarithm $L_a(r)$ cancels identically, leaving a pure rational polynomial $r^a V_p(r^m)$ for a $p$-th power Fuss–Catalan series.
   Every pure-rational weight vector for power $p$ equals the single-log weight vector for power $p + 1$, because both solve $C_2(w) = \dots = C_p(w) = 0$.

### 2.2 Notable Discovered Laws and Explicit $\ln 2, \ln 3$ Evaluations

**Universal $p = 3, m = 1$ parametric weight law (verified for all $j \in 2..=12$):**
For $m = 1$ and shifts $(d_1, d_2) = (1, 2)$, the Stage 1 formula gives $C_2^{(1)} = -1$ and $C_2^{(2)} = -\frac{1}{2(2j - 1)}$.
Therefore the primitive integer weight vector

$$w(j) = \bigl(1, \; -2(2j - 1)\bigr)$$

cancels $C_2$ identically for every $j \ge 2$.
Measured $C_3(j)$ values verified through `check_multi_shift_lift` and $10^{-24}$ interval checks:
$j=2$: $-1/3$; $j=3$: $-19/60$; $j=4$: $-131/420$; $j=5$: $-781/2520$; $j=6$: $-8563/27720$; $j=7$: $-111109/360360$; $j=8$: $-110977/360360$; $j=9$: $-754043/2450448$; $j=10$: $-14318809/46558512$; $j=11$: $-71564873/232792560$; $j=12$: $-1645488199/5354228880$.

**Central-binomial ($j = 2, m = 1$) cancellation hierarchy:**
- $p = 3$, shifts $(1, 2)$: $w = (1, -6)$, $C_3 = -1/3$.
- $p = 4$, shifts $(1, 2, 3)$: $w = (1, -26, 100)$, $C_4 = -1/5$ (and pure-rational $p=3$ with $C_3 = 0$).
- $p = 5$, shifts $(1, 2, 3, 4)$: $w = (1, -82, 968, -2744)$, $C_5 = -1/7$ (and pure-rational $p=4$ with $C_4 = 0$).
- Pure-rational $p = 5$, shifts $(1, 2, 3, 4, 5)$: $w = (1, -226, 6116, -46736, 104976)$, $C_5 = 0$.

Notice the observed exact residue pattern $C_p = -\frac{1}{2p - 3}$ for $p \in \{2, 3, 4, 5\}$ at $j = 2, m = 1$ (proved for $p \le 5$; generalization to all $p \ge 6$ is an open conjecture).

**Explicit cubic-binomial ($j = 3, m = 2, a = 1$) $\ln 2$ and $\ln 3$ evaluations:**
Because $L_1(r) = \operatorname{atanh}(r) = \frac{1}{2} \ln\frac{1+r}{1-r}$ at $m = 2, a = 1$, setting $r = 1/3$ ($z = 64/729$, $\rho = 16/27$, $L_1(1/3) = \frac{1}{2}\ln 2$) and $r = 1/2$ ($z = 9/64$, $\rho = 243/256$, $L_1(1/2) = \frac{1}{2}\ln 3$) yields explicit higher-power cubic-binomial formulas:

- **$p = 3$, shifts $(1, 3)$, $w = (8, -105)$, $r = 1/3$ (explicit $10^{-24}$ interval check passed at $r = 1/3$):**
  $$8 x \sum_{n=0}^{\infty} \binom{3n}{n} \frac{(64/729)^n}{(2n+1)^3} - 105 x^3 \sum_{n=0}^{\infty} \binom{3n}{n} \frac{(64/729)^n}{(2n+3)^3} = \frac{486424}{99225} - \frac{132}{35} \ln 2, \qquad x = \frac{8}{27}.$$
- **$p = 3$, shifts $(1, 3)$, $w = (8, -105)$, $r = 1/2$:**
  $$8 x \sum_{n=0}^{\infty} \binom{3n}{n} \frac{(9/64)^n}{(2n+1)^3} - 105 x^3 \sum_{n=0}^{\infty} \binom{3n}{n} \frac{(9/64)^n}{(2n+3)^3} = \frac{1092713}{156800} - \frac{132}{35} \ln 3, \qquad x = \frac{3}{8}.$$
- **$p = 4$, shifts $(1, 3, 5)$, $w = (8768, -794616, 6073353)$, $r = 1/3$ (explicit $10^{-24}$ interval check passed at $r = 1/3$):**
  evaluates to $\frac{3185271166576}{711485775} - \frac{197968}{65} \ln 2$.
- **$p = 5$, shifts $(1, 3, 5, 7)$, $w = (13855857152, -6115259041728, 160377914237904, -866836259131689)$, $r = 1/3$ (explicit $10^{-24}$ interval check passed at $r = 1/3$):**
  evaluates to $\frac{1753488915680766921271785088}{277778264749430445} - \frac{1287071189699136}{323323} \ln 2$.
- Quintic-binomial ($j = 5, m = 2$) $\ln 2$ evaluations at $p = 3, 4, 5$ ($z = 4096/59049$, e.g. $p=3$ shifts $(1,3)$, $w = (128, -3003)$, $C_3 = -21110272/135135$) also pass `check_multi_shift_lift` and small-branch $10^{-24}$ interval checks.

### 2.3 Verification, Mutations, and External Analytic Hypotheses

- **Pure-Rust checks passed:** `15` `GeneratingFunctionCert` ODE identities (`check_generating_function`), `114` `MultiShiftLiftCert` derivative chains + zero intermediate residue checks (`check_multi_shift_lift`), `114` small-branch $10^{-24}$ exact rational interval checks (`check_multi_shift_interval_consistency`), `11` parametric $j=2..=12$ checks, and `3` explicit $r=1/3$ $\ln 2$ interval checks at $p=3,4,5$.
- **Negative mutations rejected:** `570 / 570` (5 mutations per law: `rat_poly[0]`, `log_coeff`, `dilog_coeff`, `terms[0].weight`, `steps[0].poly[0]`).
- **Remaining external analytic hypotheses:** Lagrange inversion $D(r) = \sum_{n \ge 0} \binom{jn}{n} z(r)^n = 1/(1 - j r^m)$ on $0 < r^m < 1/j$, termwise integration with zero constants at $r=0$, and $L_1(r) = \operatorname{atanh}(r)$ for $m = 2$.
- **Evidence level:** **`checked`** (matches [fuss_catalan.rs](../crates/verify/src/fuss_catalan.rs) policy; interval checks serve as consistency/disproof guards only).

### 2.4 Literature Audit (Date: `2027-01-01`)

**Search scope:** 6 initial `search_web` queries below plus deep prior-art queries from the 48-query `Gemini Helium (High)` audit on `2027-01-01` (scope caveat: indexed web pages, abstracts, and OEIS entries, not full PDF bodies).

**Initial `search_web` queries executed:**
1. `Fuss-Catalan "C(jn,n)" OR "binom(jn,n)" "(mn+d)^3" OR "(n+d)^3" polylogarithm cancellation multi-shift`
2. `"1, -6" OR "1, -26, 100" OR "1, -82, 968" binomial series central binomial "(n+1)^3" OR "(n+1)^4" OR "(n+1)^5"`
3. `"486424/99225" OR "132/35" OR "8" "105" "binom(3n,n)" OR "C(3n,n)" "2n+1" "2n+3" "ln 2" OR "log 2"`
4. `"C(jn,n)" OR "binom(jn,n)" "(mn+d)^3" OR "(n+d)^3" OR "(n+d)^4" polylogarithm cancellation rational logarithm`
5. `"OEIS" "1, 26, 100" OR "1, 82, 968, 2744" OR "1, 226, 6116"`
6. `"Borwein" "Broadhurst" "Kamnitzer" OR "Lehmer" "1985" central binomial "(n+1)^3" OR "(2n+1)^3" polylogarithm`

**Closest prior art and exact differences:**
- **Graham, Knuth, and Patashnik**, *Concrete Mathematics*, §5.4 eqs. (5.59)–(5.60): establishes the Fuss–Catalan generating function $B_j(z)$ and $D(z) = 1/(1 - jt)$, without multi-shift higher-power polylogarithm cancellation.
- **D. H. Lehmer** (1985, *Amer. Math. Monthly* 92(7):449–457; corrigenda `arXiv:0905.0215`) and **J. M. Borwein, D. J. Broadhurst, and J. Kamnitzer** (2001, `arXiv:hep-th/0004153`, *Exp. Math.* 10(1):25–34): evaluate $j=2$ central-binomial sums with higher denominator powers in terms of polylogarithms and multiple Clausen values, rather than constructing multi-shift nullspace combinations that annihilate the polylogarithm tower for general $j \ge 2$ and $p \in \{3, 4, 5\}$.
- **Ce Xu** (2025), *"Contour Integration and Cyclotomic Apéry-Like Series Involving Generalized Binomial Coefficients"*, `arXiv:2512.18121` [math.NT]: evaluates generalized binomial Apéry-like series via contour integration and polylogarithms, without explicit multi-shift cancellation weight tables for $p \in \{3, 4, 5\}$.
- **Incomplete-beta structure ($m = 1$):** for $m = 1$, $K_1^{(d)}(t) = B_t(d, (j - 1)d)$ is an incomplete beta polynomial, giving the exact order-2 residue $C_2^{(d)} = -(j - 1) B(d, (j - 1)d)$. This immediately explains the universal $p = 3, m = 1$ cancellation weight law $w(j) = (1, -2(2j - 1))$ and aligns with the observed trailing weights $(4d - 2)^{d - 1}$ for $j = 2, m = 1$ ($d = 2 \mapsto 6$, $d = 3 \mapsto 100$, $d = 4 \mapsto 2744$, $d = 5 \mapsto 104976$).
- **OEIS check:** `A026915` ($49 \cdot 2^n - 24n - 48$) and `A261064` ($(3^n-1)(n+1)/4$) share the prefix `1, 26, 100` by coincidence only (their next term is `272`), and `A220676` overlaps `968` and `104976` coincidentally; our weight vectors are alternating 2D nullspace rows `(1, -6)`, `(1, -26, 100)`, `(1, -82, 968, -2744)`, `(1, -226, 6116, -46736, 104976)`.
- **Priority verdict:** **`open explicit formula of known method`** (evidence level: **`checked`**). Extends the classical Stage 1 $p=2$ incomplete-beta / Lagrange-inversion mechanism to $p \in \{3, 4, 5\}$ with explicit multi-shift cancellation weights annihilating the polylogarithm tower (single-log mode) and complete logarithm term (pure-rational mode) across general $(j, m, a)$.

---

## 3. Family 2 — Asymmetric & Multi-Parameter Coupled Parametric WZ Acceleration Family

### 3.1 Algorithmic Discovery and Verified Theorems

Using exact multivariate `BigRational` nullspace fitting over $\mathbb{Q}[n, k, a, b]$ (and $\mathbb{Q}[n, k, a, b, c]$) for Rank-2 coupled WZ pairs $F(n, k; \vec{p}) = H(n, k; \vec{p}) (p_0(n; \vec{p}) + p_1(n; \vec{p}) k) / f_{\text{den}}$ verified by `verify_coupled_parametric_wz`, [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) discovered **4** verified continuous-parameter WZ theorems (all **16 / 16** negative mutations rejected):

1. **`coupled_rank2_two_param_asym_2n_2f1_neghalf` (Asymmetric Stride-$(2n, k)$ Even-Odd Regrouping of Pfaff, $\rho = 1/9$, `known`):**
   Kernel $H(n, k; a, b) = \frac{(a)_{2n} (b)_k}{9^n (-2)^k (a+b)_{2n+k}}$ on $a \ge 1, b \ge 1$, with Rank-2 state polynomials $p_0(n; a, b) = 9a + 9ab + 36an + 9a^2 + 18bn + 18n + 36n^2$, $p_1(n; a, b) = 9a + 18n$, and $f_{\text{den}} = g_{\text{den}} = (a+b+2n+k)(a+b+2n+k+1)$.
   Simplifying $F(0, k; a, b)$ and $G(n, 0; a, b)$ yields for all real $a \ge 1, b \ge 1$:
   $$\sum_{k=0}^{\infty} \frac{(b)_k}{(-2)^k (a+b)_{k+1}} = \frac{1}{9a} \sum_{n=0}^{\infty} \frac{(a)_{2n}}{9^n (a+b)_{2n}} \frac{8a^2 + 6ab + 8a + (32a + 12b + 16)n + 32n^2}{(a+b+2n)(a+b+2n+1)}.$$
   - *Non-decomposability scope:* for generic (non-integer) real $a$, the $k$-summand contains the non-rational Pochhammer ratio $(b)_k / (a+b)_{k+1}$ and does not split by partial fractions into independent single-shift Hurwitz sums. When $a$ is a positive integer, $(b)_k / (a+b)_{k+1}$ reduces to a rational function of $k$ that admits partial-fraction decomposition.
   - *Measured numerical agreement at $(a, b) = (9/2, 3/2)$:* for the unnormalized WZ sums $\sum_k F(0, k)$ and $\sum_n G(n, 0)$, `LHS(K=80) = 6.121783666334` and `RHS(N=25) = 6.121783666334` (**24.51 digits** agreement; $\rho = 1/9$ vs $\rho_k = 1/2$). Dividing by $9a = 40.5$ yields the normalized displayed identity value ($\approx 0.151155152255$).
2. **`coupled_rank2_two_param_2f1_neghalf` (Classical Rediscovery — Pfaff Transformation, `known`):**
   Kernel $H(n, k; a, b) = \frac{(a)_n (b)_k}{3^n (-2)^k (a+b)_{n+k}}$ on $a \ge 1, b \ge 1$, with $p_0 = 3b, p_1 = 3$, proving:
   $${}_2F_1\!\left(1, b+1; a+b+1; -\frac{1}{2}\right) = \frac{2}{3} \, {}_2F_1\!\left(1, a; a+b+1; \frac{1}{3}\right).$$
   Measured agreement at $(9/2, 3/2)$: **13.98 digits** (`0.639603629703`). This is the classical Pfaff linear transformation (NIST DLMF 15.8.1) at $z = -1/2 \mapsto 1/3$ — honestly labeled **`known`** (zero novelty credit).
3. **`coupled_rank2_two_param_asym_2n_raabe` (Classical Rational-Sum Companion, `known`):**
   Asymmetric stride-$(2n, k)$ Raabe-decay ($a \ge 3, b \ge 1$, $\rho = 1/4$) WZ pair whose $n=0$ sum is $4a \sum_{k \ge 0} \frac{(b)_k}{(a+b)_{k+1}} = 4$ (Gauss ${}_2F_1(1, b; a+b+1; 1) = (a+b)/a$; agreement 5.91 digits at $K=80, N=25$). Labeled **`known`** (zero novelty credit).
4. **`coupled_rank2_three_param_2f1_neghalf` (3-Parameter Rational-Sum Companion, `known`):**
   Three-parameter $(a, b, c) \ge (1, 1, 1)$ Rank-2 coupled WZ pair ($\rho = 1/3, \rho_k = 1/2$) whose sum telescopes to the constant `6` (agreement 13.40 digits). Labeled **`known`** (zero novelty credit).

### 3.2 Literature Audit (Date: `2027-01-01`)

**Exact `search_web` queries executed:**
1. `"1104.3659" OR "0801.3310" "Hessami Pilehrood" WZ Hurwitz zeta`
2. `"2604.15172" "Hou" "Sun" series WZ`
3. `"2F1(1, b; a+b+1; -1/2)" OR "Pfaff transformation" "1/9" WZ acceleration hypergeometric`
4. `"Chu" "Zhang" 2014 "Math. Comp." "Accelerating Dougall" OR "inverse binomial" harmonic numbers`

**Closest prior art and honest priority verdict:**
- **Kh. & T. Hessami Pilehrood** (`arXiv:0801.3310`, `arXiv:1104.3659`, *Electron. J. Combin.* 2012), **W. Chu & W. Zhang** (2014, *Math. Comp.* 83(285):475–512), and **Q.-H. Hou & Z.-W. Sun** (`arXiv:2604.15172`): establish general Markov-WZ and accelerated Dougall/Hurwitz transformations.
- **NIST DLMF 15.8.1** (Pfaff transformation): ${}_2F_1(1, b; a+b+1; -1/2) = \frac{2}{3} {}_2F_1(1, a+1; a+b+1; 1/3)$.
- **Exact mathematical relation:** `coupled_rank2_two_param_asym_2n_2f1_neghalf` is the exact even-odd 2-step contraction (combining terms $2n$ and $2n+1$) of the classical Pfaff partner at $z = -1/2$, certified symbolically as a Rank-2 coupled parametric WZ theorem with $\rho = 1/9$ for all $a \ge 1, b \ge 1$. Because it is an algebraic stride-2 regrouping of Pfaff's classical transformation, all four Family 2 theorems are honestly labeled **`known`** (zero standalone novelty credit).

---

## 4. Family 3 — Parametric $(s, t)$-Deformed Inverse-Binomial Harmonic WZ Extraction Master Family

### 4.1 Discovered Master Family and Verified Extractions

A *bivariate deformed WZ certificate* works over the exact truncated power-series ring $\mathbb{Q}[s, t] / (s^3, t^3)$ (`BivSeries`) with a certified uniform geometric or Raabe tail majorant on a closed polydisc $|s| \le s_0, |t| \le t_0$ ($0 < s_0, t_0 < 1/2$), justifying termwise coefficient extraction $[s^a t^b]$.

[track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) constructed and verified **7** `DeformedWzCert` proofs and **42** `DeformedHarmonicGoal` theorems across all six mixed/higher-weight orders $(a, b) \in \{(1,1), (2,0), (0,2), (2,1), (1,2), (2,2)\}$ (weight 2 through weight 4), rejecting **114 / 114** tested negative mutations.
*Soundness note:* P0 soundness repairs are currently being applied to [deform_series.rs](../crates/verify/src/deform_series.rs); [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) will be re-run against the hardened verifier once those repairs land.
*Construction note:* Subfamilies 3A, 3B, and 3C are direct 1D telescoping constructions $F(k; s, t) = G(k+1; s, t) - G(k; s, t)$ from explicit deformed hypergeometric antiderivatives $G$, rather than non-trivial creative telescoping discoveries.

**Subfamily 3A — Unified Stride-$m$ ($m \in \{2, 3, 4\}$) Bivariate Deformed Inverse-Binomial Telescoping Family:**
Define for integer stride $m \ge 2$:

$$G_m(k; s, t) = -\frac{(1 + s)_k \, (1 + t)_{(m-1)k}}{(1 + s + t)_{mk + 1}}, \qquad F_m(k; s, t) = G_m(k+1; s, t) - G_m(k; s, t).$$

At $(s, t) = (0, 0)$, the base factor is $-G_m(k; 0, 0) = \frac{k! ((m-1)k)!}{(mk + 1)!} = \frac{1}{(mk + 1) \binom{mk}{k}}$, which has automatic geometric contraction $\rho_m = \frac{(m-1)^{m-1}}{m^m} < 1$ ($\rho_2 = 1/4$, $\rho_3 = 4/27$, $\rho_4 = 27/256$) at $z = 1$ with no external exponential parameter.
Its deformed boundary is $-G_m(0; s, t) = \frac{1}{1 + s + t} = \sum_{a, b \ge 0} (-1)^{a+b} \binom{a+b}{a} s^a t^b$.
Extracting $[s^a t^b]$ of the **normalized rising-factorial product** yields exact symbolic harmonic polynomials (`expected_harmonic_poly` in `DeformedHarmonicGoal`) in harmonic numbers up to order $a + b \le 4$: $\{H_k, H_{(m-1)k}, H_{mk+1}\}$ and their higher-order counterparts $H_k^{(r)}, H_{(m-1)k}^{(r)}, H_{mk+1}^{(r)}$ for $r \in \{2, 3, 4\}$ (with 4th-order harmonic numbers appearing at $[s^2 t^2]$).
Because $F_m(k; s, t) = (-G_m(k; s, t)) \cdot \frac{\text{extra\_num}(k; s, t)}{\text{extra\_den}(k; s, t)}$ carries an $(s, t)$-dependent rational multiplier, the full summand coefficient $[s^a t^b] F_m(k; s, t)$ is obtained by the Leibniz product rule combining `[s^i t^j]` of the normalized rising-factorial product with `[s^{a-i} t^{b-j}]` of $\text{extra\_num} / \text{extra\_den}$; its infinite sum over $k \ge 0$ equals the exact rational boundary $(-1)^{a+b}\binom{a+b}{a}$ (`2` at $[s^1 t^1]$, `1` at $[s^2 t^0]$ and $[s^0 t^2]$, `-3` at $[s^2 t^1]$ and $[s^1 t^2]$, and `6` at $[s^2 t^2]$):

- **$m = 2$ (`deform_inv_central_binom_1`, $\rho = 1/4$, 6 goals, 18 mutations rejected):**
  - $[s^1 t^1]$ normalized rising-factor harmonic polynomial: $H_k^2 - 2 H_k H_{2k+1} + H_{2k+1}^2 + H_{2k+1}^{(2)}$; full-summand boundary `2`; $K=35$ exact `BivSeries` agreement **21.57 digits** (`21.16` digits at $[s^2 t^2]$).
- **$m = 3$ (`deform_inv_cubic_binom_c3k`, $\rho = 4/27$, 6 goals, 18 mutations rejected):**
  - $[s^1 t^1]$ normalized rising-factor harmonic polynomial: $H_k H_{2k} - H_k H_{3k+1} - H_{2k} H_{3k+1} + H_{3k+1}^2 + H_{3k+1}^{(2)}$; full-summand boundary `2`; $K=35$ agreement **29.65 digits** (`29.22` digits at $[s^2 t^2]$).
- **$m = 4$ (`deform_inv_quartic_binom_c4k`, $\rho = 27/256$, 6 goals, 18 mutations rejected):**
  - $[s^1 t^1]$ normalized rising-factor harmonic polynomial: $H_k H_{3k} - H_k H_{4k+1} - H_{3k} H_{4k+1} + H_{4k+1}^2 + H_{4k+1}^{(2)}$; full-summand boundary `2`; $K=35$ agreement **34.92 digits** (`34.48` digits at $[s^2 t^2]$).

**Subfamily 3B — Squared Inverse Central-Binomial Telescoping Family (`deform_inv_sq_central_binom`, $\rho = 1/16$, 6 goals, 18 mutations rejected):**
$G(k; s, t) = -\frac{(1+s)_k^2 (1+t)_k^2}{(1+s+t)_{2k+1} (2+s-t)_{2k}}$, with base factor $\frac{(k!)^4}{(2k+1)!^2} = \frac{1}{(2k+1)^2 \binom{2k}{k}^2}$ and opposing deformation $(2 + s - t)_{2k}$.
At $[s^1 t^1]$, the normalized rising-factor harmonic polynomial is $4 H_k^2 - 4 H_k H_{2k+1} + H_{2k+1}^2 + H_{2k+1}^{(2)} - (H_{2k}(2))^2 - H_{2k}^{(2)}(2)$ (and 4th-order harmonic numbers appear at $[s^2 t^2]$); full-summand boundary is `2` with $K=35$ agreement **43.52 digits** (**42.55 digits** at $[s^2 t^2]$).

**Subfamily 3C — Balanced Non-Geometric Raabe Telescoping Family (`deform_raabe_balanced_3f2`, $z = 1$, 6 goals, 18 mutations rejected):**
$G(k; s, t) = -\frac{(1+s)_k (2+t)_k}{(3+s+t)_{k+1} (4)_{k+1}}$ has balanced deformation weights (sum $s + t$ in numerator and denominator). Because `offset = 1` shifts the denominator step bases from $(3, 4)$ to $(4, 5)$, the leading $k$-coefficient of $E(k) = g_{\text{den}} - g_{\text{num}}$ equals $(4 + 5) - (1 + 2) = 6$ (strictly independent of $s, t$), passing `TailMajorant::Raabe { alpha: 3/2, shift: 8, start_index: 2 }` on $|s|, |t| \le 1/16$.
Full-summand boundary values: `1/54` at $[s^1 t^1]$, `1/108` at $[s^2 t^0], [s^0 t^2]$, `-1/108` at $[s^2 t^1], [s^1 t^2]$, and `1/162` at $[s^2 t^2]$ (8.36–9.97 digits agreement at $K=35$).

**Subfamily 3D — 2D Asymmetric Deformed Gauss WZ Pairs (`deform_2d_gauss_asymmetric_1_2_5`, `deform_2d_gauss_asymmetric_2_2_6`, 12 goals, 24 mutations rejected):**
Asymmetric weights $(u_s, v_t) \in \{(1, 2), (2, 1)\}$ on 2D deformed Gauss ${}_2F_1(a_0 + u_s s, b_0 + v_t t; c_0 + u_s s + v_t t; 1)$ WZ pairs with certified `TailMajorant::Raabe` (`alpha = 11/10`, `s0 = t0 = 1/20`).
Note on code labels: despite the legacy `_5` / `_6` suffixes in the label strings, the verified Gauss denominator parameters are $c_0 = a_0 + b_0 + 1 \in \{4, 5\}$, namely $(a_0, b_0, c_0) = (1, 2, 4)$ and $(2, 2, 5)$.
Honestly labeled **`known`** classical Gauss parameter-deformations (zero novelty credit).

### 4.2 Literature Audit (Date: `2027-01-01`)

**Exact `search_web` queries executed:**
1. `"2312.14051" OR "2602.08721" "Au" binomial harmonic series WZ`
2. `"H_{3k+1}" OR "H_{4k+1}" OR "H_{2k+1}" "binom(3k,k)" OR "C(3k,k)" OR "C(4k,k)" harmonic inverse binomial series WZ`
3. `"Sofo" OR "Adegoke" OR "Frontczak" OR "Boyadzhiev" OR "Prodinger" inverse binomial harmonic series "C(3k,k)" OR "C(4k,k)" OR "C(2k,k)^2"`

**Closest prior art and honest priority verdict:**
- **K. C. Au** (`arXiv:2312.14051`, *J. Symbolic Comput.* 130 (2025), 102421; `arXiv:2602.08721`): applies parameter-differentiation / coefficient extraction to WZ seeds to derive hypergeometric harmonic and multiple-zeta series.
- **W. Chu & W. Zhang** (2014, *Math. Comp.* 83(285):475–512) and **A. Sofo, K. Adegoke, R. Frontczak, K. Boyadzhiev, H. Prodinger**: evaluate numerous univariate inverse-binomial harmonic series (typically linear or quadratic in $H_k, H_{2k}$) via contour integration, beta integrals, and parameter differentiation.
- **Priority verdict:** **Open explicit 1D telescoping mixed-harmonic families** (Subfamilies 3A, 3B, 3C). While the parameter-differentiation WZ mechanism is established in Au (`arXiv:2602.08721`) and Chu–Zhang (2014) and Subfamilies 3A–3C are direct 1D telescoping constructions ($F = G(k+1) - G(k)$), the unified stride-$m$ bivariate $(s, t)$-deformed inverse-binomial family $G_m(k; s, t)$ ($m \in \{2, 3, 4\}$) and the opposing-weight squared inverse central-binomial family generating simultaneous weight-2/3/4 mixed harmonic polynomials (up to 4th-order harmonics at $[s^2 t^2]$) with exact rational boundaries $(-1)^{a+b}\binom{a+b}{a}$ were not found in the checked literature. Subfamily 3D is labeled **`known`**.

---

## 5. Family 4 — Parametric Convergent Iterated Bauer–Muir Accelerated PCF Families

### 5.1 Systematic Search and Discovered Parametric Families

Starting from 14 convergent parametric `EulerDirect` PCFs (valid for all real $p \ge 2$), [track_b_frontier.rs](../crates/discover/src/bin/track_b_frontier.rs) searched **35,112** polynomial Bauer–Muir modifiers $w(n, p) = c_0 + c_1 n + c_2 p + c_3 n^2$ across depths 1, 2, and 3 using exact bivariate polynomial division in $\mathbb{Q}[n, p]$ and automatic `ParametricConvergenceCert` synthesis.
Every survivor passed `verify_parametric_pcf` in exact `BigRational` arithmetic, cleared the heuristic `f64` convergence-speedup filter (`gain > 0.15` digits at $N = 20$ across all four points $p \in \{2, 3, 5, 10\}$ compared against 80-term exact Euler partial sums), rejected **32 / 32** tested negative mutations, and passed `TrackBRegistry::classify_pcf` with **`no_match_within_bounds`** at all **32 / 32** specializations ($p \in \{2, 3, 5, 10\}$) after exact 3-step prefix Möbius shifting.

**Subfamily 4A — Iterated Non-Linear Quadratic Bauer–Muir PCF Master Family for Inverse Central-Binomial $\operatorname{arsinh}$ (Headline Discovery):**
Source Euler series for all real $p \ge 2$:

$$F(p) = \sum_{k=0}^{\infty} \frac{(-1)^k (k!)^2}{(2k+1)! \, p^k} = \frac{4p}{\sqrt{4p + 1}} \operatorname{arsinh}\!\left(\frac{1}{2\sqrt{p}}\right),$$

with `EulerDirect` parameters $c_0 = 1$, $u(n, p) = -n^2$, $v(n, p) = 2n(2n+1)p$, $a_0(n, p) = 2pn^2(n-1)(2n-1)$, $b_0(n, p) = (4p - 1)n^2 + 2pn$.
(Check: as $p \to \infty$, $\frac{4p}{\sqrt{4p+1}} \cdot \frac{1}{2\sqrt{p}} = \frac{2\sqrt{p}}{\sqrt{4p+1}} \to 1$, and the $p^{-1}$ coefficient is $-(\frac{1}{8} + \frac{1}{24}) = -\frac{1}{6}$, matching the $k = 0, 1$ series terms.)
*Verification boundary:* `verify::pcf::parametric` certifies equivalence of the Bauer–Muir PCFs to the `EulerDirect` series $\sum_{k=0}^{\infty} \frac{(-1)^k (k!)^2}{(2k+1)! \, p^k}$ for all real $p \ge 2$; the closed-form evaluation $\frac{4p}{\sqrt{4p+1}} \operatorname{arsinh}\!\left(\frac{1}{2\sqrt{p}}\right)$ is a separate external analytic identification.
Our search discovered a **depth-1 and iterated depth-2 non-linear quadratic Bauer–Muir hierarchy** certified for all $p \ge 2$ by `PositiveRatioBound { n0: 2, eps: 1/16 }`:

- **Depth 1 ($w_1(n, p) = n^2$):**
  $$b_0 = 1, \quad a_1 = -1, \quad a^{(1)}(n, p) = 2 p n (n - 1)^2 (2n - 3), \quad b^{(1)}(n, p) = (4p - 1)n^2 + (2p + 2)n.$$
- **Depth 2 ($w_1(n, p) = n^2$, $w_2(n, p) = n^2 - 2n$):**
  $$b_0 = 1, \quad a_1 = -1, \quad b_1 = 6p, \quad a_2 = 24p, \quad b_2 = 20p,$$
  $$a^{(2)}(n, p) = 2 p n (n - 1)(n - 2)(2n - 5), \quad b^{(2)}(n, p) = (4p - 1)n^2 + (2p + 4)n.$$

**Measured exact `BigRational` convergence speedup at depth $N = 20$ (`digits = -log10 |P_20/Q_20 - S_80|`):**

| Parameter $p$ | Source Euler ($N=20$, digits/term) | Depth-1 $w_1 = n^2$ ($N=20$, digits/term) | Depth-2 $w_1 = n^2, w_2 = n^2 - 2n$ ($N=20$, digits/term) | Net Depth-2 Gain | Registry Verdict |
|---|---|---|---|---|---|
| $p = 2$ | `19.74` (`0.9868`) | `22.77` (`1.1383`, `+3.03`) | **`24.97`** (`1.2484`, **`+5.23`**) | `+5.23` digits | `no_match_within_bounds` |
| $p = 3$ | `23.42` (`1.1709`) | `26.42` (`1.3209`, `+3.00`) | **`28.59`** (`1.4295`, **`+5.17`**) | `+5.17` digits | `no_match_within_bounds` |
| $p = 5$ | `28.06` (`1.4032`) | `31.04` (`1.5519`, `+2.97`) | **`33.19`** (`1.6594`, **`+5.12`**) | `+5.12` digits | `no_match_within_bounds` |
| $p = 10$ | `34.37` (`1.7187`) | `37.33` (`1.8665`, `+2.96`) | **`39.46`** (`1.9731`, **`+5.09`**) | `+5.09` digits | `no_match_within_bounds` |

*Observed open pattern:* the $k$-th iterate follows $a^{(k)}(n, p) = 2 p n (n - 1)(n - k)(2n - 2k - 1)$ and $b^{(k)}(n, p) = (4p - 1)n^2 + (2p + 2k)n$ for $k = 0, 1, 2$ (proved for $k \in \{0, 1, 2\}$; $k \ge 3$ requires higher override depth beyond `a2`/`b2` in `ParametricPcf`).

**Subfamily 4B — $r$-Indexed Beta-Logarithm Bauer–Muir Family (verified certificates for $r \in \{1, 2, 3, 4, 5\}$):**
For $S_r(p) = \sum_{k=0}^{\infty} \frac{(-1)^k}{\binom{k+r}{r} p^k}$ ($u = -n$, $v = (n + r)p$, $p \ge 2$), the modifier $w(n, p) = n$ yields constant residual $\phi(n, p) = r p$ and the exact parametric PCF certified by `BauerMuirContraction { n0: 2, eps: 1/2 }` for each verified $r \in \{1, 2, 3, 4, 5\}$:

$$b_0 = 1, \quad a_1 = -1, \quad a(n, p) = (n - 1)(n + r - 2) p, \quad b(n, p) = (p - 1)n + (r p + 2).$$

*Function reduction note:* for every $r \ge 2$, the underlying series satisfies the linear recurrence

$$S_r(p) = \frac{r(p + 1)}{r - 1} S_{r-1}(p) - \frac{r p}{r - 1},$$

which reduces every $S_r(p)$ to an affine combination of the classical logarithm $S_1(p) = p \ln(1 + 1/p)$ and materially limits the novelty of the underlying functions.

- $r = 1$ ($p \ln(1 + 1/p)$): `+2.97` to `+2.72` digits gain at $N=20$ across $p \in \{2,3,5,10\}$ (**`known`** classical baseline, also in `verify::pcf::parametric` unit tests).
- $r = 2$: $a = n(n-1)p$, $b = (p-1)n + 2p + 2$, `+2.68` to `+2.44` digits gain.
- $r = 3$: $a = (n^2-1)p$, $b = (p-1)n + 3p + 2$, `+2.51` to `+2.28` digits gain.
- $r = 4$: $a = (n-1)(n+2)p$, $b = (p-1)n + 4p + 2$, `+2.39` to `+2.17` digits gain.
- $r = 5$: $a = (n-1)(n+3)p$, $b = (p-1)n + 5p + 2$, `+2.29` to `+2.08` digits gain.

**Subfamily 4C — Classical Shifted $\exp(1/p)$ PCF (`known`):**
Modifier $w(n, p) = -1$ on $\exp(1/p)$ certified by `WorpitzkyPringsheim { n0: 2, delta: 1/2 }` yields `+1.28` to `+1.30` digits gain at $N=20$. Labeled **`known`** (zero novelty credit).

### 5.2 Literature Audit (Date: `2027-01-01`)

**Search scope:** 6 initial `search_web` queries below plus deep prior-art queries from the 48-query `Gemini Helium (High)` audit on `2027-01-01` (scope caveat: indexed web pages and abstracts, not full PDF bodies).

**Initial `search_web` queries executed:**
1. `"1812.08251" "Bowman" "Mc Laughlin" Bauer-Muir continued fraction`
2. `"2607.06581" continued fraction OR polynomial continued fraction`
3. `"1907.00205" "Ramanujan Machine" polynomial continued fraction Bauer-Muir`
4. `"Lorentzen" "Waadeland" OR "Jacobsen" "Bauer-Muir transformation" convergence acceleration continued fraction`
5. `Bauer-Muir "n^2" OR "n^2 - 2n" continued fraction "arsinh" OR "arcsinh" OR "central binomial" "(2k+1)!"`
6. `"4p - 1" OR "4*p - 1" "n^2" continued fraction "2n - 3" OR "2n - 5" Bauer-Muir OR Ramanujan Machine`

**Closest prior art and exact differences:**
- **M. E. Bauer** (1872), **T. Muir** (1877), and **L. Lorentzen (Jacobsen) & H. Waadeland** (*Continued Fractions with Applications*, North-Holland, 1992): foundational theory of Bauer–Muir transforms and convergence acceleration by modifying sequences.
- **D. Bowman & J. Mc Laughlin** (`arXiv:1812.08251`, *Acta Arith.* 103(4):329–342) and **G. Raayoni et al.** (Ramanujan Machine, `arXiv:1907.00205`, *Nature* 2021): polynomial continued fraction theory and automated discovery.
- **Henri Cohen** (July 2026), *"Continued Fractions of Polynomial Type: Theory and Encyclopedic Dictionary"*, `arXiv:2607.06581`: encyclopedic catalog of polynomial continued fractions and Bauer–Muir–Apéry accelerations (full PDF body must be checked before any public novelty claim).
- **Tomasz Stachowiak** (2024), *"Irrational Acceleration of a Continued Fraction of $\pi$"*, `arXiv:2406.01295`: studies iterated Bauer–Muir acceleration with irrational coefficients, distinct from our exact rational polynomial modifiers $w_1(n, p) = n^2$ and $w_2(n, p) = n^2 - 2n$.
- **Kwang-Wu Chen & Chia-Hsin Liu** (July 2025), *"Continued Fractions with Quadratic Numerators via the Bauer–Muir Transform"*, *Mathematics* 13(15), 2332, DOI: `10.3390/math13152332`: studies Bauer–Muir transforms yielding quadratic partial numerators and linear partial denominators, whereas Subfamily 4A produces quartic partial numerators $a^{(k)}(n, p) = 2pn(n-1)(n-k)(2n-2k-1)$ and quadratic partial denominators $b^{(k)}(n, p) = (4p - 1)n^2 + (2p + 2k)n$.
- **Hypergeometric identification and convergence context:** the Subfamily 4A Euler series equals ${}_2F_1(1, 1; 3/2; -1/(4p)) = \frac{4p}{\sqrt{4p+1}}\operatorname{arsinh}(1/(2\sqrt{p}))$. For $p = m(m + 1)$, this reduces to $\frac{2m(m + 1)}{2m + 1} \ln(1 + 1/m)$ (e.g., $p = 2 \Rightarrow \frac{4}{3} \ln 2$). At $p = 2$, the classical Gauss continued fraction for ${}_2F_1(1, 1; 3/2; -1/8)$ achieves $\approx 1.53$ digits/step, exceeding Depth-2 Bauer–Muir's `1.2484` digits/term at $N = 20$ (so Depth-2 accelerates its source Euler PCF by `+5.23` digits at $N = 20$ without outperforming Gauss's CF).
- **Priority verdict:** Subfamily 4A is **`open explicit formula of known method`** (pending full-PDF verification of Henri Cohen `arXiv:2607.06581` before any public novelty claim; evidence level: **`proved`** for Euler-series equivalence over all real $p \ge 2$). Subfamily 4B ($r \in \{2, 3, 4, 5\}$) yields explicit verified Bauer–Muir PCFs not indexed in the 32 registry classes, but the underlying functions reduce linearly to $p \ln(1 + 1/p)$ via $S_r(p) = \frac{r(p+1)}{r-1} S_{r-1}(p) - \frac{rp}{r-1}$ (materially limiting novelty). Subfamily 4B ($r=1$) and Subfamily 4C ($\exp(1/p)$) are labeled **`known`** (zero novelty credit).

---

## 6. Reproducibility Commands

Run with thread cap $\le 32$ and offline mode:

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo clippy --offline -p discover --bin track_b_frontier -- -D warnings
cargo run --release --offline -p discover --bin track_b_frontier
```
