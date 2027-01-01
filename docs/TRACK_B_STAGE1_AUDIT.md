# Track B Stage 1 Literature and Proof Audit

Audit date: `2027-01-01`.
Scope: four Track B infinite-series candidate groups in GenesisDiscovery (`crates/verify/`, `tools/v7/auto_series/`, and `tools/v9/`).
Method: code-level inspection of every pure-Rust checker, Python harness, and written proof, paired with fresh web and arXiv literature checks.

This document separates verified facts, external analytic hypotheses, open questions, and Stage 2 engineering proposals.
No evidence levels are merged.
Every `proved` verdict below is qualified by its exact `crates/verify` analytic domain profile, distinct from the minimal L0 ordered-field kernel.

---

## Executive Summary Table

| Candidate Group | Formula / Scope | Pure-Rust Checked | Remaining External Analytic Hypotheses | Evidence Level | Closest Prior Art | Priority Status |
|---|---|---|---|---|---|---|
| **1. Studies 542–543 (`odd_square` / `series_lift`)** | $\sum_{n \ge 1} \binom{jn}{n} \frac{z^n}{(mn+d)^2} = \frac{r^a V(r^m) + C L(r)}{x^d} - \frac{1}{d^2}$ ($b=(j-1)d/m \in \mathbb{Z}_{>0}$, $z = r^m(1-r^m)^{j-1}$, $0 < r < j^{-1/m}$), plus 1st-power parents (973 laws; 138 rational points at $m=2$) | [binomial_log.rs](../crates/verify/src/binomial_log.rs), [odd.rs](../crates/verify/src/binomial_log/odd.rs), [odd_square.rs](../crates/verify/examples/odd_square.rs), [series_lift.rs](../crates/verify/examples/series_lift.rs): exact derivative identities, formal polynomial division, incomplete beta recurrence on $2 \times 2 \times 6$ grid, rational/log point evaluation, domain bounds | Lagrange inversion generating function $D(z) = \sum_{n \ge 0} \binom{jn}{n} z^n = \frac{1}{1-jt}$ on $0 < t < 1/j$; termwise integration on compact subsets $[0,r]$; zero integration constants; $L(r) = \operatorname{atanh}(r)$ for $m=2$, odd $d$ | 973 parameter laws: **`checked`**; 138 rational points ($m=2$): **`proved`** (under `binomial_log` generating-function profile; plus Python $10^{-32}$ rational intervals) | Graham–Knuth–Patashnik §5.4 eqs. (5.59)–(5.60) (Fuss–Catalan / Lagrange inversion); NIST DLMF 8.17.21 (incomplete beta recurrence); Lehmer (1985); Borwein–Broadhurst–Kamnitzer (2001); Davydychev–Kalmykov (2001, 2004); Boyadzhiev / Prodinger / Chu / Sun / Chen | **Classical mechanism**; no standalone novelty claim without higher-power or non-divisible ($(j-1)d/m \notin \mathbb{Z}$) extensions |
| **2. Catalog Row 135 (`ln 2` alternating `(6n,3n,2n)` series)** | $\sum_{n \ge 1} \left(-\frac{27}{4}\right)^n \frac{\binom{3n}{n}}{\binom{2n}{n}\binom{6n}{2n}} \frac{1-20n}{6n(4n-3)(4n-1)} = \ln 2$ (single catalog row; V9 `Moment` supersedes V7 prose [PROOF_135.md](../tools/v7/auto_series/PROOF_135.md)) | [series.rs](../crates/verify/src/series.rs) (`Moment::check`) on [proofs.json](../tools/v9/proofs.json) `["135"]`: first term $57/80$, degree-4 recurrence (12 points), Beta params $(2,1,2)$, uniform radius $\rho = 1/4 < 1$, Möbius positivity of $F, G$ on $[0,1]$, derivative identity (11 points), endpoint ratio $4/1$ | Beta integral $J_m = B(am+1/d, bm+1)/d$; uniform convergence justifying term-by-term integration of $\sum q(t)^m = 1/(1-q(t))$ for $\rho < 1$; Fundamental Theorem of Calculus for $\frac{1}{2}\ln(F/G)$ | **`proved`** (under `verify::series::Moment` profile; supersedes V7 `numeric`) | Zuniga (2025, `arXiv:2506.08245` Eqs. 16–17, 59, 61–62 & `arXiv:2506.10321`); Hou–Sun (`arXiv:2310.03699` Eq. 1.41 citing Chu–Zhang 2014 Ex. 47 for $2\pi$); Bala (`OEIS A002117`); MathOverflow `463436`, `466853` | **Open specialization of known 2025 mechanism** (Zuniga complex-parameter Beta-log at $(m,\nu,N)=(2,1,3)$, omitted from his printed table) |
| **3. Study 176 (`CENTRAL.md` Trial 15, golden-ratio `ln 2`)** | $\sum_{j \ge 1} \frac{\binom{2j}{j}}{(-16)^j} \left(\frac{1}{4j} - \frac{6j}{(2j-1)^2}\right) = \ln 2$ ($t = 1/2$, $s = \sqrt{5}/2$, $V = \phi = \frac{1+\sqrt{5}}{2}$, $U = \frac{2+\sqrt{5}}{4}$, $V^3 = 4U$) | [central.rs](../crates/verify/src/series_product/central.rs): first term $23/32$, denominator nonzero on $j \ge 1$, 23-point ratio check, exact $\mathbb{Q}(\sqrt{1+t^2})$ power check $U^i V^k = Y^d$ (also independent proof in [walk.rs](../crates/verify/src/dougall/walk.rs)) | Three assumed generating identities inside $|z| < 1$: $A = -2\ln U$, $B = 1-s$, $C = s - 1 - t\ln V$. Study 177 uniqueness meta-theorem is prose only (not kernel-certified) | Instance: **`proved`** (under `series_product::central` profile). Study 177 uniqueness: **`unknown`** (prose / unformalized) | Lehmer (1985); Zucker (1985); Borwein–Chamberland (2007); Almkvist–Granville (1999); Borwein–Broadhurst–Kamnitzer (2001); Sun; OEIS `A002162` | **Open explicit combined form** of classical $\operatorname{arsinh}(1/2) = \ln\phi$ and central-binomial generating functions (low novelty weight; see Section 3.3 independence check) |
| **4. Modular `1/pi`, Shifted-WZ, and Dougall Families** | Modular `1/pi` Rows 65, 67, 68, 72; Shifted-WZ Rows 129, 131, 132, 140 & Diagonal Row 136; Dougall Rows 115, 130, 132, 134, 137 | [modular_series.rs](../crates/verify/src/modular_series.rs), [inverse_pi.rs](../crates/verify/src/inverse_pi.rs), [shifted_wz.rs](../crates/verify/src/shifted_wz.rs), [diagonal.rs](../crates/verify/src/shifted_wz/diagonal.rs), [dougall.rs](../crates/verify/src/dougall.rs), [walk.rs](../crates/verify/src/dougall/walk.rs): Schwarzian polynomial divisibility, exact trace factorizations, WZ bivariate grid identities, binomial-basis monotonicity, boundary weight matches | Modular: Clausen ${}_3F_2 = ({}_2F_1)^2$ + DLMF 15.8 Wronskian/expansion + analytic continuation. Inverse-$\pi$: dominated convergence + Euler sine product + Carlson periodicity. Shifted-WZ / Dougall: $O(1/x^2)$, $O(1/k)$, $O(N^{-1})$, geometric tail limits + baseline $\zeta(2), \zeta(3), G, \ln 2$ | **`proved`** (under respective `crates/verify` domain profiles) | Ramanujan (1914); Guillera (`arXiv:0904.0406`, 2018 level-2/3/4 tables, `arXiv:1611.04385` Ex. 50); Chu–Zhang (2014, Exs. 11, 24, 50); Hou–Sun (`arXiv:2604.15172` Rems. 1.4–1.5; `arXiv:2307.03086v4` Rem. 4.15); Campbell–Cooper–Ye (`arXiv:2602.09352`); Hessami Pilehrood (2010) | **`known`** (zero novelty credit; Row 136 exact series priority remains unconfirmed, method is known) |

---

## 1. Candidate Group 1 — Studies 542–543 (`odd_square` / `series_lift`)

### 1.1 Mathematical Statement and Scope

Let $j \ge 2$, $m \ge 1$, and $d \ge 1$ be integers such that $b = (j-1)d/m$ is a positive integer.
Take real $r > 0$ with $j r^m < 1$.
Set $t = r^m$, $x = r(1-t)^{(j-1)/m}$, and $z = x^m = t(1-t)^{j-1}$.
Let $a = 1 + ((d-1) \bmod m) \in \{1, \dots, m\}$, and define $L(r) = \int_0^r \frac{v^{a-1}}{1-v^m}\,dv$.
Studies 542–543 evaluate the squared-denominator generalized binomial series:

$$S = \sum_{n=1}^{\infty} \binom{jn}{n} \frac{z^n}{(mn+d)^2} = \frac{r^a V(r^m) + C L(r)}{x^d} - \frac{1}{d^2},$$

where $V$ is a polynomial with rational coefficients and

$$C = -\frac{(j-1)\, m^{b-1}\, (b-1)!}{\prod_{i=0}^{b-1} (d + mi)}.$$

For $j=3, m=2, d=1, r=1/3$ ($z = 64/729$, $L(1/3) = \frac{1}{2}\ln 2$), the formula gives:

$$\sum_{n=1}^{\infty} \binom{3n}{n} \frac{(64/729)^n}{(2n+1)^2} = \frac{19 - 27 \ln 2}{8}.$$

The first-power parent family in [ODD.md](../tools/v9/ODD.md) and [BINOMIAL_LOG.md](../tools/v9/BINOMIAL_LOG.md) evaluates $\sum_{n \ge 1} \binom{(2h+1)n}{n} \frac{z^n}{2n+d}$ for $1 \le h \le 12$, odd $|d| \le 15$, $h|d| \le 72$, and $0 < r < (2h+1)^{-1/2}$.

### 1.2 Proof Obligation Audit (Pure Rust vs. Python vs. Written Prose)

**Facts verified in pure Rust:**

1. **Base primitives ([binomial_log.rs](../crates/verify/src/binomial_log.rs)):**
   - `Proof::primitives(h)` enforces $1 \le h \le 12$, vector lengths equal to $h$, and 256-bit rational bounds.
   - It checks $I'(r) = r^{-2}(1-r^2)^{-(h+1)}$ and $J'(r) = (1-r^2)^{h-1}$ after clearing denominators by evaluating at $h+2$ distinct negative integers $t = -1, \dots, -(h+2)$.
   - `Proof::check(g)` validates `argument > 1`, computes $r = (\text{arg}-1)/(\text{arg}+1)$, checks $1-(2h+1)r^2 > 0$ and $x^2 = z$, and verifies exact equality of `offset` and `multiple` (log coefficient).
2. **Odd-shift first-power parents ([odd.rs](../crates/verify/src/binomial_log/odd.rs)):**
   - `Rule::identity()` verifies the cleared differential recurrence $(a+2b+3)F(a,b+1) - 2(b+1)F(a,b) = r^{a+1}(1-r^2)^{b+1}$ on the $2 \times 2 \times 6$ integer grid $a \in \{0,1\}$, $b \in \{0,1\}$, $t \in \{2,\dots,7\}$ using integer arithmetic only.
   - `Rule::check(g)` enforces $1 \le h \le 12$, odd $|d| \le 15$, $h|d| \le 72$, $r > 0$ ($\le 16$ bits), $(2h+1)r^2 < 1$, and rational output bounds ($\le 8192$ bits).
   - It independently recomputes `rational` and `log` without using the search trace: binomial expansion of $(1-r^2)^{hd-1}$ for $d > 0$; partial fractions at $t=0$ and $t=1$ plus the $K_j$ recurrence $(2j-2)K_j = r/u^{j-1} + (2j-3)K_{j-1}$ for $d < 0$.
3. **Second-primitive rational points ([odd_square.rs](../crates/verify/examples/odd_square.rs)):**
   - Requires $d = \text{shift} > 0$, replays `rule.check(&g)`, parses canonical `BigRational` strings ($\le 2048$ chars), and rejects $c = 0$.
   - Differentiates $K(r) = r \cdot \text{poly}(r^2) + c \operatorname{atanh}(r)$, formally divides $(1-t)K'(r)$ by $1-(2h+1)t$ to recover $U(t)$, and requires an exact zero final remainder.
   - Independently expands $J'(r) = r^{d-1}(1-r^2)^{hd-1}$ by repeated multiplication and checks $U_i(2i+1) = \text{target}_i$ coefficient by coefficient.
   - Evaluates $J(r)$ and $K(r)$ at $g.r$ and checks $J(r) = (\text{rational} + 1/d)x^d$, $g.\text{log} = 0$, $K(r) = (\text{offset} + 1/d^2)x^d$, and $c = 2 \cdot \text{log} \cdot x^d$.
   - Measured result ([squares.py](../tools/v9/formulas/squares.py)): all 138 points pass; all 690 mutated certificates fail.
4. **General parameter laws ([series_lift.rs](../crates/verify/examples/series_lift.rs)):**
   - Enforces $2 \le j \le 25$, $1 \le m \le 6$, $1 \le d \le 15$, $1 \le b \le 72$, $mb = (j-1)d$, polynomial length $b + \lfloor(d-1)/m\rfloor$, 256-char rational caps, and $c \neq 0$.
   - Independently expands $r^{d-1}(1-r^m)^{b-1}$, integrates termwise to obtain $U$, and verifies the cleared differential identity $(1-t)(r^a V(t))' + c r^{a-1} = r^{a-1}(1-jt)U(t)$ coefficient by coefficient.
   - Measured result ([lift.py](../tools/v9/formulas/lift.py)): all 973 triples pass (429 canonical + 544 scaled copies); all 1,951 mutations and invalid inputs fail.

**Facts now also verified in pure Rust ([series_lift.rs](../crates/verify/src/series_lift.rs) and [track_b_replay.rs](../crates/verify/examples/track_b_replay.rs)):**

- `verify::series_lift::check_odd_square_interval_consistency` runs exact `BigRational` interval enclosures (matching Python [squares.py](../tools/v9/formulas/squares.py)) on all 138 rational points, bounding both the series tail (via $\binom{jn}{n} \le (j^j/(j-1)^{j-1})^n$) and the $\operatorname{atanh}(r)$ tail below $10^{-32}$ (consistency/disproof guard only; interval overlap never proves equality).
- `verify::series_lift::expected_lift_coefficient` verifies the closed-form integration-by-parts product formula for $C$ in exact `BigRational` arithmetic on all 973 triples (matching Python [lift.py](../tools/v9/formulas/lift.py)), and `track_b_replay` verifies that the 138 rational points bind to 69 distinct parameter laws.

**Remaining external analytic hypotheses (written prose only in [BINOMIAL_LOG.md](../tools/v9/BINOMIAL_LOG.md), [ODD.md](../tools/v9/ODD.md), and [tools/v9/formulas/README.md](../tools/v9/formulas/README.md)):**

- **Lagrange inversion generating function:** the identity $D(z) = \sum_{n \ge 0} \binom{jn}{n} z^n = \frac{1}{1 - jt}$ on the small branch $0 < t < 1/j$ where $z = t(1-t)^{j-1}$ is not checked by Rust. (Precision note: the exact generating function for $\binom{jn}{n} z^n$ is $\frac{1}{1-jt}$, whereas $\frac{1-t}{1-jt} = 1 + \frac{j-1}{j} \sum_{n \ge 1} \binom{jn}{n} z^n = \sum_{n \ge 0} \binom{jn-1}{n} z^n$.)
- **Termwise integration and domain continuity:** absolute convergence on compact subsets $[0, r] \subset [0, j^{-1/m})$, validity of termwise integration of $x^{d-1} D$ and $J/x$ in $x$, vanishing constants $J(0) = K(0) = 0$, and the evaluation $L(r) = \frac{1}{2}\ln\frac{1+r}{1-r}$ for $m=2$ and odd $d$.

**Evidence verdict:**

- 973 parameter laws (`series_lift`): **`checked`** (algebraic derivative identity and closed-form $C$ verified in pure Rust; no generating-function proof in Rust).
- 138 odd-shift rational-point specializations at $m=2$ (`odd_square`): **`proved`** conditionally under the `binomial_log` generating-function profile (backed by pure-Rust replay plus independent $10^{-32}$ rational interval consistency checks; interval overlap never proves equality).

### 1.3 Literature Check (Date: `2027-01-01`)

**Exact `search_web` queries executed on `2027-01-01`:**

1. `Lehmer 1985 "Interesting series involving the central binomial coefficient" American Mathematical Monthly`
2. `Borwein Broadhurst Kamnitzer "hep-th/0004153" central binomial sums polylogarithms`
3. `Kalmykov Davydychev "hep-th/0005011" OR "hep-th/0303162" binomial sums inverse binomial`
4. `Davydychev Kalmykov 2000 "hep-th/0012189" OR "hep-th/0009096" binomial sums`
5. `"Concrete Mathematics" Graham Knuth Patashnik 5.59 5.60 generalized binomial series Fuss-Catalan`
6. `"binom(3n,n)" OR "C(3n,n)" "(2n+1)^2" OR "(mn+d)^2" Fuss-Catalan Boyadzhiev Prodinger Chu Sun Chen`
7. `"dlmf.nist.gov/8.17" "8.17.21" incomplete beta recurrence`
8. `"64/729" "2n+1" "log 2" OR "ln 2" binomial series "19" "27"`

**Closest published references and exact parameter mappings:**

- **Graham, Knuth, and Patashnik**, *Concrete Mathematics*, §5.4 eqs. (5.59)–(5.60): defines the generalized binomial series $B_j(z) = \sum_{n \ge 0} \frac{1}{(j-1)n+1}\binom{jn}{n} z^n$ satisfying $B_j(z) = 1 + z B_j(z)^j$ and $[z^n] B_j(z)^r = \frac{r}{jn+r}\binom{jn+r}{n}$.
  - *Exact mapping:* set $t = 1 - B_j(z)^{-1}$, so $B_j(z) = (1-t)^{-1}$ and $z = t(1-t)^{j-1}$. Differentiating $B_j(z)$ gives $D(z) = B_j(z) + (j-1)z B_j'(z) = \frac{1}{1-jt} = \sum_{n \ge 0} \binom{jn}{n} z^n$. This is the exact generating function used in [BINOMIAL_LOG.md](../tools/v9/BINOMIAL_LOG.md).
- **NIST DLMF 8.17.21** ([https://dlmf.nist.gov/8.17.E21](https://dlmf.nist.gov/8.17.E21)): $I_x(\alpha,\beta+1) = I_x(\alpha,\beta) + \frac{x^\alpha(1-x)^\beta}{\beta B(\alpha,\beta)}$.
  - *Exact mapping:* set $\alpha = (a+1)/2$, $\beta = b+1$, and $x = t = r^2$, with $F(a,b) = \frac{1}{2} B_{r^2}(\alpha, \beta)$. Removing the $B(\alpha,\beta)$ normalization yields $(a+2b+3)F(a,b+1) - 2(b+1)F(a,b) = r^{a+1}(1-r^2)^{b+1}$, which is the exact rule checked in [odd.rs](../crates/verify/src/binomial_log/odd.rs).
- **D. H. Lehmer** (1985), "Interesting Series Involving the Central Binomial Coefficient", *Amer. Math. Monthly* 92(7):449–457 (corrigenda: `arXiv:0905.0215`): classical generating-function and repeated-integration machinery for $j=2$ central binomial series with polynomial denominators.
- **J. M. Borwein, D. J. Broadhurst, and J. Kamnitzer** (2001), "Central Binomial Sums, Multiple Clausen Values and Zeta Values", `arXiv:hep-th/0004153`, *Exp. Math.* 10(1):25–41: iterated integration of central binomial generating functions producing polylogarithms and zeta/Clausen values.
- **A. I. Davydychev and M. Yu. Kalmykov** (`arXiv:hep-th/0012189`, *Nucl. Phys. B* 605 (2001) 266–318; `arXiv:hep-th/0303162`, *Nucl. Phys. B* 699 (2004) 3–64) and **M. Yu. Kalmykov and O. Veretin** (`arXiv:hep-th/0004010`, *Phys. Lett. B* 483 (2000) 315–323; `arXiv:hep-th/0006095`): generating-function and differential-equation evaluations of binomial and inverse-binomial sums. (Verification note: `arXiv:hep-th/0005011` was checked and confirmed unrelated; it is O. Piguet on ghost equations.)
- **Fuss–Catalan and generalized binomial literature** (K. Boyadzhiev, H. Prodinger, W. Chu, Z.-W. Sun, H. Chen): extensive evaluations of $\binom{jn}{n} z^n / (mn+d)$ and $\binom{3n}{n}$ sums using Lagrange inversion and beta integrals.

**Honest priority verdict:**

- **Classical mechanism.** Both the generating function (Lagrange inversion / Fuss–Catalan) and the reduction (incomplete beta recurrence plus two-step termwise integration) are classical.
- No standalone novelty claim is justified for the 973 parameter laws or 138 rational points. Novelty work in this family would require higher denominator powers $(mn+d)^k$ ($k \ge 3$) yielding non-elementary polylogarithms, or non-divisible parameters where $(j-1)d/m \notin \mathbb{Z}$.

---

## 2. Candidate 2 — Catalog Row 135 (`ln 2` Alternating `(6n, 3n, 2n)` Binomial Series)

### 2.1 Mathematical Statement and V7-to-V9 Upgrade

Row 135 states:

$$\sum_{n=1}^{\infty} \left(-\frac{27}{4}\right)^n \frac{\binom{3n}{n}}{\binom{2n}{n}\binom{6n}{2n}} \frac{1-20n}{6n(4n-3)(4n-1)} = \ln 2.$$

An equivalent binomial ratio is $K_n = \frac{\binom{3n}{n}}{\binom{2n}{n}\binom{6n}{2n}} = \frac{\binom{4n}{2n}}{\binom{3n}{n}\binom{6n}{3n}}$.
The first three terms are $57/80 - 1053/49280 + 14337/6223360$.

In V7, [PROOF_135.md](../tools/v7/auto_series/PROOF_135.md) provided a prose-only beta-integral proof and retained evidence level `numeric` because the Rust verifier had no integral-moment rule.
In V9, [proofs.json](../tools/v9/proofs.json) `["135"]` superseded the prose proof with a complete pure-Rust `verify::series::Moment` certificate at evidence level `proved`.

### 2.2 Proof Obligation Audit (`Moment::check` in [series.rs](../crates/verify/src/series.rs))

The certificate in [proofs.json](../tools/v9/proofs.json) `["135"]` specifies:

- `goal`: `kind = TargetKind::Log` (default), `target = 2`, `first = 57/80`, and degree-4 recurrence polynomials:
  - $u(m) = -1053 - 7209m - 14652m^2 - 11376m^3 - 2880m^4$,
  - $v(m) = 35112 + 109616m + 125728m^2 + 62784m^3 + 11520m^4$.
  (At $m=0$, $u(0)/v(0) = -1053/35112 = -351/11704 = T_2 / T_1$.)
- `witness` (`Moment`): `half_power = false`, $(a, b, d) = (2, 1, 2)$, `scale = -27/16`, `radius = 1/4`, `power = 2`, weight $W(y) = -\frac{3}{16} + \frac{27}{16} y^2$ (with $y = 1 - t^2$), and primitive pair:
  - $F(t) = 1 + \frac{3}{2} t + \frac{3}{2} t^2 = \frac{1}{2}(3t^2 + 3t + 2)$,
  - $G(t) = 1 - \frac{3}{2} t + \frac{3}{2} t^2 = \frac{1}{2}(3t^2 - 3t + 2)$.

**Obligations checked in pure Rust (`Moment::check`, lines 169–291 of [series.rs](../crates/verify/src/series.rs)):**

1. **Structural and size caps:** `TargetKind::Log`, `target > 0`, `first != 0`, 256-bit rational bounds, $\deg u, \deg v \le 16$, `regular(v)` (proves $v(m) \neq 0$ for all integers $m \ge 0$), $\deg F, \deg G, \deg W \le 5$, $1 \le \text{power} \le 12$, $(a+b)d = 6 \le 12$, $(\deg W)d = 4 \le 12$, and `scale != 0`.
2. **Uniform convergence bound:** computes $\rho = |\text{scale}| \cdot a^a b^b / (a+b)^{a+b} = \frac{27}{16} \cdot \frac{2^2 \cdot 1^1}{3^3} = \frac{1}{4}$, and verifies $\rho = \text{radius}$ and $\rho < 1$.
3. **First-term match:** evaluates $h(0) = \sum_j W_j \prod_{i=0}^{j-1} \frac{d(1+i)}{d(1+i)+1} = -\frac{3}{16} + \frac{27}{16} \cdot \frac{2}{3} \cdot \frac{4}{5} = \frac{57}{80} = \text{first}$.
4. **Degree-4 recurrence identity:** computes degree bound $\max(\deg u, \deg v) + 2\deg W + (a+b) = 4 + 4 + 3 = 11$, and checks $v(m)\,r(m)\,h(m+1) = u(m)\,h(m)$ at all 12 integer points $m = 0, \dots, 11$ without dividing by $h(m)$.
5. **Strict positivity of $F$ and $G$ on $[0, 1]$:** `positive(f)` and `positive(g)` verify $p(0) > 0$, $p(1) > 0$, and nonnegativity of all coefficients after the Möbius substitution $t = y/(1+y)$ multiplied by $(1+y)^{\deg p}$.
6. **Endpoint ratio:** checks $F(1) G(0) = \text{target}^{\text{power}} G(1) F(0)$, i.e., $4 \cdot 1 = 2^2 \cdot 1 \cdot 1$ (giving $F(1)/G(1) = 4/1$ and $F(0)/G(0) = 1/1$).
7. **Logarithmic-derivative polynomial identity:** computes degree bound $2\max(\deg F, \deg G) + \max((a+b)d, d\deg W) = 4 + 6 = 10$, and checks $\text{power} \cdot W(1-t^d) F(t) G(t) = (1-q(t))(F'(t)G(t) - G'(t)F(t))$ at all 11 points $t = 0, \dots, 10$, where $q(t) = \text{scale} \cdot t^{da}(1-t^d)^b = -\frac{27}{16}t^4(1-t^2)$.

**Remaining external analytic hypotheses:**

- Beta-integral identity $\int_0^1 t^{dam}(1-t^d)^{bm}\,dt = \frac{1}{d} B(am + 1/d, bm + 1)$.
- Uniform convergence of $\sum_{m \ge 0} q(t)^m = \frac{1}{1-q(t)}$ on $[0,1]$ from $\max_{[0,1]} |q(t)| = \rho < 1$, permitting term-by-term integration.
- Fundamental Theorem of Calculus for $\int_0^1 \frac{1}{\text{power}} \left(\frac{F'}{F} - \frac{G'}{G}\right) dt = \frac{1}{\text{power}} \ln\frac{F(1)G(0)}{G(1)F(0)}$.

**Evidence verdict:** **`proved`** under the `verify::series::Moment` profile.

### 2.3 Literature Check (Date: `2027-01-01`)

**Exact `search_web` queries executed on `2027-01-01`:**

1. `"2506.08245" OR "2506.10321" Zuniga binomial logarithm series`
2. `"2310.03699" Hou Sun "Chu" "Zhang" Example 47 binomial series`
3. `"A002117" Bala logarithm series OR "mathoverflow.net/questions/463436" OR "mathoverflow.net/questions/466853"`
4. `"57/80" "1053/49280" OR "20n-1" "4n-3" "4n-1" "ln 2" OR "log 2" binomial`

**Closest published references and exact parameter mappings:**

- **J. Zuniga (2025)**, "Fast Ramanujan-type Series for Logarithms. Part I" (`arXiv:2506.08245`, Eqs. 16–17, 59, 61–62) and "Part II" (`arXiv:2506.10321`): develops Beta-integral and complex-logarithm hypergeometric series for $\log(p)$.
  - *Exact complex-parameter mapping (verified algebraically in [REVIEW.md](../tools/v7/auto_series/REVIEW.md)):* set
    $$p = \frac{-1 + i\sqrt{15}}{2}, \qquad |p| = 2, \qquad r = \frac{p-1}{p+1} = \frac{3 + i\sqrt{15}}{4}, \qquad z = r^2 = \frac{(3 + i\sqrt{15})^2}{16}.$$
    Then $|z| = 3/2$ and $\frac{z^3}{1-z} = \frac{27}{16}$.
    Writing $t = x^2$, the denominator factors as:
    $$(1 - zt)\left(1 + zt + \frac{z^2 t^2}{1-z}\right) = 1 + \frac{27}{16} t^2(1-t) = 1 - q(x).$$
    Taking the real part of $2r \cdot \left(1 + zt + \frac{z^2 t^2}{1-z}\right)$ gives $\frac{24 - 54t + 27t^2}{16} = P(x)$, and $\operatorname{Re} \int_0^1 \frac{2r}{1-zx^2}\,dx = \ln|p| = \ln 2$.
    In Zuniga's Part I Eq. (59), setting $(m, \nu, N) = (2, 1, 3)$ and $\lambda = 27/4$ maps $M(n)$ to $27^n K_n$, so $(-1/4)^n M(n) = (-27/4)^n K_n$.
    Zuniga's printed table below Eq. (59) lists $(m, \nu) = (1, 2)$ and omits $(2, 1)$.
    Note also that $|z| = 3/2 > 1$, so the direct power series in Zuniga Eq. (16) diverges; the factored polynomial denominator is required for convergence on $[0, 1]$.
- **Q.-H. Hou and Z.-W. Sun** (`arXiv:2310.03699`, Eq. 1.41, citing **W. Chu and W. Zhang (2014)**, *Math. Comp.* 83(285), Example 47): gives $\sum_{k \ge 1} \frac{(22k^2 - 17k + 3) 16^k \binom{4k}{2k}}{k(4k-1)(4k-3)\binom{3k}{k}\binom{6k}{3k}} = 2\pi$. This shares the exact binomial factor $K_k$ and denominator $k(4k-1)(4k-3)$, but uses exponential rate $16^k$ (not $(-27/4)^k$) and evaluates to $2\pi$ (not $\ln 2$).
- **P. Bala** (`OEIS A002117`, [a002117.pdf](https://oeis.org/A002117/a002117.pdf)) and **MathOverflow `463436` / `466853`**: discuss fast hypergeometric and ${}_3F_2$-integral series for $\ln 2$, $\ln 3$, and $\ln 5$. No exact match for the `57/80`, `-1053/49280`, or `(20n-1)/(6n(4n-3)(4n-1))` series appeared in the search.

**Honest priority verdict:**

- **Open specialization of a known 2025 mechanism.** Row 135 is an exact $(m, \nu, N) = (2, 1, 3)$ instance of Zuniga's 2025 complex-parameter Beta-logarithm mechanism (`arXiv:2506.08245`), omitted from his printed table. No exact prior publication of the explicit formula was found in the checked sources.

---

## 3. Candidate 3 — Study 176 (`CENTRAL.md` Trial 15, Golden-Ratio Central Binomial Series for `ln 2`)

### 3.1 Mathematical Statement

Study 176 ([CENTRAL.md](../tools/v9/CENTRAL.md), lines 37–47) evaluates the alternating central binomial series:

$$\sum_{j=1}^{\infty} \frac{\binom{2j}{j}}{(-16)^j} \left(\frac{1}{4j} - \frac{6j}{(2j-1)^2}\right) = \ln 2.$$

Here $t = 1/2$, $z = -t^2 = -1/4$, $s = \sqrt{1+t^2} = \sqrt{5}/2$, $U = (1+s)/2 = (2+\sqrt{5})/4$, and $V = t+s = (1+\sqrt{5})/2 = \phi$.
Because $V^3 = 4U$, the combination $\frac{1}{2}(3\ln V - \ln U)$ cancels the irrational base $\phi$ and equals $\ln 2$.
The first three terms are $23/32 - 29/1024 + 191/61440$.

### 3.2 Proof Obligation Audit ([central.rs](../crates/verify/src/series_product/central.rs))

**Obligations checked in pure Rust (`series_product::central::Proof::check`, lines 21–77):**

1. **Domain and size caps:** requires $1 \le \text{degree} \le 64$, $|i|, |k| \le 64$, `target > 0`, `initial != 0`, $0 < t < 1$, 256-bit rational limits, and valid ratio polynomials $u, v$ of degree $\le 16$.
2. **Denominator sign check:** `v.is_nonzero_from(1)` guarantees that the recurrence denominator $v(j)$ never vanishes for any integer $j \ge 1$.
3. **First-term match:** sets $a = -i/(2d)$, $b = -k/(td)$, $z = -t^2$, and checks $z(a + 2b) = 2 \cdot \text{initial}$ (matching $j=1$ where $\binom{2}{1}/4 = 1/2$).
4. **23-point ratio check:** writes the weight as $a/j + 2bj/(2j-1)^2 = N(j)/D(j)$ with $N(j) = a(2j-1)^2 + 2bj^2$ and $D(j) = j(2j-1)^2$. Checks the cleared identity
   $$v(j)\, z\, (2j+1)\, N(j+1)\, D(j) = u(j)\, (2j+2)\, N(j)\, D(j+1)$$
   at $j = 1, \dots, 23$ (degree bound $\le 16 + 1 + 2 + 3 = 22$, so 23 points prove polynomial identity).
5. **Exact $\mathbb{Q}(\sqrt{1+t^2})$ power identity:** computes $U^i V^k = x + y s$ in exact rational pair arithmetic with norm inversion $(x, y)^{-1} = (x, -y)/(x^2 - (1+t^2)y^2)$ for negative exponents, then verifies that $\text{target}^d - x$ has the same sign as $y$ and satisfies $(\text{target}^d - x)^2 = (1+t^2) y^2$. This proves $U^i V^k = Y^d$ exactly without floating-point arithmetic.

*(Cross-check note: Trial 15 also has an independent pure-Rust proof via [walk.rs](../crates/verify/src/dougall/walk.rs) at direction `(3,2,1,1)` in [DOUGALL.md](../tools/v9/DOUGALL.md) Study 166.)*

**Remaining external analytic hypotheses (written prose only in [CENTRAL.md](../tools/v9/CENTRAL.md)):**

- Three generating-function identities inside $|z| < 1$ (with $c(j) = \binom{2j}{j}/4^j$):
  - $A = \sum_{j \ge 1} c(j) z^j / j = -2 \ln U$,
  - $B = \sum_{j \ge 1} c(j) z^j / (2j-1) = 1 - s$,
  - $C = \sum_{j \ge 1} c(j) z^j / (2j-1)^2 = s - 1 - t \ln V$.
- **Separation of Study 177 uniqueness meta-theorem:** Study 177 ([CENTRAL.md](../tools/v9/CENTRAL.md), lines 73–103) argues in written prose that $t = 1/2$ is the sole rational $0 < t < 1$ with irrational $s = \sqrt{1+t^2}$ admitting a rational product $U^i V^k$, using conjugate trace polynomials $P_j(u)$ and coprime denominators of $2/t$ and $2t$. That universal meta-theorem is **not formalized** in `crates/verify`. Study 179 ([trace.rs](../crates/verify/src/series_product/trace.rs)) only checks finite per-instance exclusions for specific rational $t$.

**Evidence verdict:**

- Trial 15 series identity: **`proved`** under the `series_product::central` profile.
- Study 177 uniqueness meta-theorem: **`unknown`** (prose / unformalized; not kernel-certified).

### 3.3 Linear Independence Against the 155 V7 Catalog Rows

- `TrackBRegistry` measured linear-independence verdict against the 155 V7 rows: **`Independent`** within the implemented rational partial-fraction basis (`{"verdict": "independent"}`, exact 14-field row `[[1, 0, 0, 0], -1, 4, 0, 2, 20, 1, -12, false, "ln2", 4, 1, 32, -12]`, first term `23/32`; matches `tools/v9/formulas/registry.py --classify` `{"relation":"unmatched"}`). This does not rule out equivalence under arbitrary analytic transformations.

### 3.4 Literature Check (Date: `2027-01-01`)

**Exact `search_web` queries executed on `2027-01-01`:**

1. `"(-16)^n" OR "(-1/16)^n" "binom(2n,n)" "ln 2" OR "log 2" "golden ratio" OR "arsinh" OR "(2n-1)^2"`
2. `Zucker 1985 "On the series" central binomial OR Borwein Chamberland 2007 "Integer powers of arcsin" OR Almkvist Granville 1999`
3. `"OEIS A002162" "ln(2)" OR "log(2)" central binomial series "(-16)" OR "23/32"`
4. `"arsinh(1/2)" OR "arcsinh(1/2)" "ln 2" OR "log 2" "central binomial" OR "binom(2n,n)" "golden ratio"`
5. `"20n^2+4n-1" OR "20k^2+4k-1" OR "20k^2+44k+23" OR "1/(4n)-6n/(2n-1)^2" binomial "ln 2" OR "log 2"`

**Closest published references and exact parameter mappings:**

- **Classical $\operatorname{arsinh}(1/2) = \ln \phi$ and central binomial identities:** $\operatorname{arsinh}(1/2) = \ln((1+\sqrt{5})/2) = \ln \phi$ is standard; $\sum_{n \ge 1} (-1)^{n-1}/(n \binom{2n}{n}) = \frac{2}{\sqrt{5}} \ln\phi$ and $\sum_{n \ge 1} (-1)^{n-1}/(n^2 \binom{2n}{n}) = 2(\ln\phi)^2$ appear widely in **Lehmer (1985)** (*Amer. Math. Monthly* 92(7):449–457), **I. J. Zucker (1985)** (*J. Number Theory* 20(1):92–102), **G. Almkvist and A. Granville (1999)** (*Exp. Math.* 8(2):197–203), **Borwein, Broadhurst, and Kamnitzer (2001)** (`arXiv:hep-th/0004153`, golden-ratio polylogarithm ladder), **J. M. Borwein and M. Chamberland (2007)** (*Int. J. Math. Math. Sci.* Art. 19381), and **Z.-W. Sun**.
- **Exact algebraic mapping:** for $\phi = \frac{1+\sqrt{5}}{2}$, $\phi^2 = \phi + 1$ gives $\phi^3 = 2\phi + 1 = 2 + \sqrt{5} = 4U$. Combining $A = -2\ln U$ and $B + C = -t\ln V$ at $t = 1/2$ with weights $a = 1/4$ and $b = -3$ yields $\frac{1}{4}A - 3(B+C) = -\frac{1}{2}\ln U + \frac{3}{2}\ln V = \frac{1}{2}\ln(V^3/U) = \frac{1}{2}\ln 4 = \ln 2$.
- **OEIS `A002162` ($\ln 2$):** contains Peter Bala's accelerated series $\ln 2 = \frac{23}{32} + \frac{1}{2}\sum_{n \ge 1} \frac{(-1)^n (n+1)}{[n(n+1)(n+2)]^2}$. That series shares the leading constant $23/32$ but has rational polynomial denominators and no central binomial coefficient; it is a distinct series.

**Honest priority verdict:**

- **Open explicit combined form, low novelty weight.** No exact published match for $\sum_{j \ge 1} \binom{2j}{j}(-16)^{-j}(1/(4j) - 6j/(2j-1)^2) = \ln 2$ appeared in our searches. However, the formula is a two-term linear combination of the classical central-binomial generating functions $A, B, C$ at $t = 1/2$ via the elementary golden-ratio identity $\phi^3 = 2 + \sqrt{5}$.

---

## 4. Candidate Group 4 — Modular `1/pi`, Shifted-WZ, and Dougall Families

### 4.1 Catalog Scope and Verifier Mapping

Inspection of [proofs.json](../tools/v9/proofs.json) confirms the exact pure-Rust verifier routing for all audited rows:

| Family | Catalog Rows | Pure-Rust Verifier Modules | Evidence Level |
|---|---|---|---|
| Modular `1/pi` | 65, 67, 68, 72 | [modular_series.rs](../crates/verify/src/modular_series.rs) (all four); [inverse_pi.rs](../crates/verify/src/inverse_pi.rs) (65, 67, 68) | **`proved`** |
| Shifted-WZ (fixed start) | 129, 131, 132, 140 | [shifted_wz.rs](../crates/verify/src/shifted_wz.rs) (`HalfOrdinary`, `Triple`, `HalfAlternating`, `Square`) | **`proved`** |
| Shifted-WZ (moving limit) | 136 | [diagonal.rs](../crates/verify/src/shifted_wz/diagonal.rs) (`diagonal` key in `proofs.json`) | **`proved`** |
| Dougall ${}_5F_4$ two-path | 115, 130, 132, 134, 137 | [dougall.rs](../crates/verify/src/dougall.rs) (130, 137); [walk.rs](../crates/verify/src/dougall/walk.rs) (115, 130, 132, 134, 137) | **`proved`** |

### 4.2 Proof Obligation Audit (Pure-Rust Algebraic Certificates vs. Analytic Kernel Anchors)

1. **Modular `1/pi` ([modular_series.rs](../crates/verify/src/modular_series.rs)):**
   - *Pure-Rust checked:* exact bivariate polynomial divisibility (`Poly::schwarzian`) checking the Schwarzian ODE residual modulo the monic curve $P(X,Y)$; exact $XY$ coefficient $-K^{d-1}$ ($K \in \{16, 27, 64\}$ for signatures $h \in \{2, 3, 4\}$); exact trace factorization of $X^m P(X, 1/X)$ modulo $X^2 - TX + 1$ with nonnegative remaining coefficients (or translated positivity and mod-$p$ irreducibility for quadratic/cubic/quartic traces); integer logarithm lower-bound cutoffs using $\pi > 3$ (or $3.14$) and $\ln 2 < 0.7$ (or $0.694$); curve symmetry $P(X,Y) = P(Y,X)$; nonvanishing slope $D_y P \neq 0$, first-derivative condition $(D_x + D_y)P = 0$, second-derivative weight identity $b(X+1)(D_x+D_y)^2 P = 2a(X-1)D_y P$; and exact scale identity $4\sin^2(\pi/h)\,b^2(T+2) = 4d(T-2)M^2 H$.
   - *Trusted analytic kernel anchors ([MODULAR.md](../tools/v9/MODULAR.md)):* Clausen's identity ${}_3F_2(1/2, 1/h, 1-1/h; 1, 1; 4Y/(1+Y)^2) = ({}_2F_1(1/h, 1-1/h; 1; Y/(1+Y)))^2$ (NIST DLMF 16.12.2 + quadratic transform DLMF 15.8.18); hypergeometric ODE Wronskian and expansion at 1 (DLMF 15.8.10 giving $\ln K = 2\psi(1)-\psi(1/h)-\psi(1-1/h)$ and $C = \sin(\pi/h)/\pi$); implicit function theorem and real-analytic continuation extending the local branch to $\tau(v) = d\,\tau(u)$.

2. **WZ Inverse-$\pi$ ([inverse_pi.rs](../crates/verify/src/inverse_pi.rs)):**
   - *Pure-Rust checked:* exact rational bivariate grid interpolation ($11 \times 11$ for `Third`/`Quarter` Rows 65, 68; $15 \times 15$ for `PositiveCube`/`AlternatingCube` Row 67; $18 \times 18$ for `ShiftedThird`) verifying the cleared WZ-pair difference $T(n,k+1)R(n,k+1) - T(n,k)R(n,k) = T(n+1,k)S(n+1,k) - T(n,k)S(n,k)$, plus exact linear multiplier checks ($c = 2M$, $c = 3M$, or $2a+c = 2\cdot\text{factor}\cdot M$).
   - *Trusted analytic kernel anchors ([INVERSE_PI.md](../tools/v9/INVERSE_PI.md)):* geometric dominance bounds justifying telescoping ($T S \to 0$) and dominated convergence; Euler's sine product $k D(s,k) \to \sin(\pi s)/\pi$; binomial evaluation for `Quarter`; analytic continuation/periodicity to $k = 1/2$ for `PositiveCube` and `AlternatingCube`.

3. **Shifted-WZ and Moving-Limit Diagonal ([shifted_wz.rs](../crates/verify/src/shifted_wz.rs), [diagonal.rs](../crates/verify/src/shifted_wz/diagonal.rs)):**
   - *Pure-Rust checked:* denominator positivity $D(1) > 0$ with nonnegative slope; bivariate polynomial interpolation grids ($7 \times 7$ for `Square` Row 140, $8 \times 8$ for `Triple` Row 131, $5 \times 5$ for `HalfAlternating` Row 132 and `HalfOrdinary` Row 129, $5 \times 5$ for `diagonal` Row 136); and 5-point (or 3-point for `diagonal`) univariate boundary weight checks.
   - *Trusted analytic kernel anchors ([SHIFTED_WZ.md](../tools/v9/SHIFTED_WZ.md), [DIAGONAL.md](../tools/v9/DIAGONAL.md)):* horizontal boundary decay $G(n,x) = O(1/x^2)$ (or $H(n,x) = O(1/k)$ / $O(y^{-n})$); vertical remainder bounds $O(\binom{2N}{N}^{-2})$, $O((2/9)^N)$, $O(\binom{2N}{N}^{-1})$, and $O(N^{-1})$ (integral comparison for `diagonal`); and baseline evaluations $\zeta(3,1) = \zeta(3)$, $\zeta(2) = \pi^2/6$, $\sum_{k \ge 0} (k+1/2)^{-2} = \pi^2/2$, and $\sum_{k \ge 0} (-1)^k (k+1/2)^{-2} = 4G$.

4. **Dougall Two-Path ([dougall.rs](../crates/verify/src/dougall.rs), [walk.rs](../crates/verify/src/dougall/walk.rs)):**
   - *Pure-Rust checked:* $5 \times 5 \times 5$ grid for `slow_identity`; $7 \times 7$ or $6 \times 6$ grid for `fast` path in `dougall.rs`; $8 \times 7$ grid for `walk.rs` (allowing optional linear denominator $1 + \lambda n$ with $\lambda > 0$ or $\lambda < -1$); $5 \times 5$ mixed forward-difference binomial-basis positivity check (`decreasing`) proving monotone decrease of $|T(n,k)|$ in $k$; leading-ratio bound $< 1$ or Raabe exponent $c > 1$ (`decay`); denominator nonvanishing on $j \ge 1$; first-term match and 29-point boundary ratio identity.
   - *Trusted analytic kernel anchors ([DOUGALL.md](../tools/v9/DOUGALL.md)):* alternating-series bound $0 < S(z,m) \le a$; horizontal limit $H(n,k) \to 0$; vertical remainder limits $O(1/m)$ on the first path and geometric or $O(N^{-b})$ ($1 < b < c$) on the second path; and baseline sums $G$ and $2\ln 2$.

**Evidence verdict:** **`proved`** under their respective domain profiles in `crates/verify`.

### 4.3 Literature Check (Date: `2027-01-01`)

**Exact `search_web` queries executed on `2027-01-01`:**

1. `Ramanujan 1914 "Modular equations and approximations to pi" Quarterly Journal of Mathematics Guillera "0904.0406"`
2. `Guillera "1611.04385" Dougall Example 50 OR "Sem-RF-rama-method-2018" Ramanujan level 2 table`
3. `"Chu" "Zhang" 2014 "Accelerating Dougall's 5F4-sum" Mathematics of Computation Example 11 Example 50`
4. `"2604.15172" OR "2307.03086" Hou Sun Remark 1.5 Remark 4.15 Catalan zeta(3)`

**Published prior art and exact row mappings:**

- **Modular `1/pi` Rows 65, 67, 68, 72:**
  - **S. Ramanujan (1914)**, "Modular Equations and Approximations to $\pi$", *Quart. J. Math.* 45:350–372 (foundational modular $1/\pi$ series; higher-degree $h=4, d=11$ trace $T=39202$ matches Ramanujan eq. 43).
  - **J. Guillera (2010)**, "On WZ-pairs which prove Ramanujan series", `arXiv:0904.0406`, *Ramanujan J.* 22:249–259: Eqs. 33, 36, and 37 match Rows 67, 68, and 65 respectively.
  - **J. Guillera (2018)**, seminar tables (`Sem-RF-rama-method-2018.pdf`, pages 14, 15, 17): level 4 (Row 67: $d=3, T=14, z=1/4, 1+6n, 4/\pi$), level 3 (Row 65: $d=2, T=6, z=1/2, 1+6n, 3\sqrt{3}/\pi$), and level 2 (Row 68: $d=3, T=34, z=1/9, 1+8n, 2\sqrt{3}/\pi$; Row 72: $d=5, T=322, z=1/81, 1+10n, 9\sqrt{2}/(4\pi)$).
  - **J. M. Campbell, S. Cooper, and D. Ye (2026)**, `arXiv:2602.09352` (Tables 7, 9, 11): records higher-degree algebraic-trace extensions citing Chan–Liaw (2000), Chan–Chan–Liu (2004), Baruah–Berndt (2010), and Aldawoud (2012).
- **Shifted-WZ Rows 129, 131, 132, 140 (and Diagonal Row 136):**
  - **Row 140 ($\zeta(3)$):** **Q.-H. Hou and Z.-W. Sun (2026)**, "Evaluations of some series via the WZ method", `arXiv:2604.15172`, Remark 1.5 (p. 7) and Theorem 1.7 seed (p. 19), crediting **W. Chu and W. Zhang (2014)**, *Math. Comp.* 83(285):475–512, Example 11.
  - **Row 131 ($\pi^2$):** **Hou and Sun** (`arXiv:2604.15172`), Remark 1.4 (p. 7) and Theorem 1.6 seed (p. 19), crediting **Chu and Zhang (2014)**, Example 24.
  - **Rows 129, 132 ($\pi^2$, $G$):** signed reciprocal-square WZ cancellation (`shifted_wz.rs` Study 155); classical WZ-pair method; Row 132 also proved by Dougall acceleration.
  - **Row 136 ($2\pi^2/3$):** moving lower-limit two-index cancellation ([DIAGONAL.md](../tools/v9/DIAGONAL.md) Study 268); uses the same two-index WZ cancellation principle (exact series publication history unconfirmed, method known).
- **Dougall Rows 115, 130, 132, 134, 137 (and Trial 5):**
  - **Row 137 ($G$, rate $16/27$):** **W. Chu and W. Zhang (2014)**, *Math. Comp.* 83(285), Example 50; WZ proof in **J. Guillera (2018)**, "Dougall's ${}_5F_4$ sum and the WZ-algorithm", `arXiv:1611.04385`, *Ramanujan J.* 46:667–675, Section 4 / Example 50; also cited in **Z.-W. Sun**, "New series involving binomial coefficients (II)", `arXiv:2307.03086v4`, Remark 4.15 (p. 35).
  - **Rows 115, 130, 132, 134:** generated by the same Chu–Zhang / Guillera alternating Dougall ${}_5F_4$ acceleration method from the two standard starts $G$ and $2\ln 2$. (Dougall Study 166 Trial 5 also matches **Kh. Hessami Pilehrood and T. Hessami Pilehrood (2010)**, *DMTCS* Theorem 3 Eq. 23.)

**Honest priority verdict:**

- **Method priority: `known` (zero novelty credit).** Every proof method and the published Modular, Shifted-WZ, and Dougall rows (65, 67, 68, 72, 115, 130, 131, 132, 134, 137, 140) are prior art. For **Row 136**, the two-index WZ cancellation method is known, while exact-formula publication priority remains unconfirmed (`unknown`). These modules serve as verified replay benchmarks, not novelty claims.

---

## 5. Stage 2 Recommendations (Upgrading `checked` to `proved` and Shrinking Analytic Trust)

Proposals below target concrete missing pure-Rust verifier rules in `crates/verify/` without touching the minimal L0 ordered-field kernel:

1. **Certify Lagrange inversion and compact-interval integration for `series_lift` (upgrades 973 laws from `checked` to `proved` under a generating-function profile):**
   - Add a pure-Rust module (e.g., `crates/verify/src/binomial_log/lift.rs`) that checks:
     1. The formal power-series identity for the small branch $t = z(1-t)^{1-j}$ and $D(z) = \frac{1}{1-jt}$ up to verified degree / formal differential relation $(1-jt)z D'(z) = \dots$ on $0 < r < j^{-1/m}$ with explicit radius certificate $z_{\max} = (j-1)^{j-1}/j^j$.
     2. Note: the closed-form constant identity $C = -(j-1) m^{b-1}(b-1)! / \prod_{i=0}^{b-1}(d+mi)$ and exact rational-interval consistency checks are now already promoted into pure Rust in [series_lift.rs](../crates/verify/src/series_lift.rs) and [track_b_replay.rs](../crates/verify/examples/track_b_replay.rs).
2. **Derive `A, B, C` formally inside [central.rs](../crates/verify/src/series_product/central.rs):**
   - Replace the prose-only assumption of $A = -2\ln U$, $B = 1-s$, and $C = s - 1 - t\ln V$ with pure-Rust formal differential checks:
     - verify $z A'(z) = s^{-1} - 1$ against $A'(z) = -2 U'(z)/U(z)$,
     - verify $(2z\frac{d}{dz} - 1) B(z) = (1-z)^{-1/2} - 1$ (for $B = 1 - \sqrt{1-z}$),
     - verify $(t\frac{d}{dt} - 1) C(t) = B(t)$ with $C(t) = O(t^2)$ at $t = 0$,
     - enforce $|z| = t^2 < 1$ explicitly as the convergence gate.
3. **Scope or formalize the Study 177 uniqueness meta-theorem separately:**
   - Keep Study 177 out of instance proof claims unless a dedicated pure-Rust checker certifies the monic Chebyshev trace recurrence $P_{j+1}(u) = (u^2+2)P_j(u) - P_{j-1}(u)$ and the coprime-denominator divisibility lemma for reduced $t = a/b$.
4. **Explicit analytic-profile tags in `crates/verify`:**
   - Tag every non-L0 certificate with its exact analytic profile (`series::Moment`, `binomial_log`, `series_product::central`, `modular_series`, `inverse_pi`, `shifted_wz`, `dougall`) in exported proof metadata so reports never conflate domain-profile proofs with pure L0 ordered-field proofs.
